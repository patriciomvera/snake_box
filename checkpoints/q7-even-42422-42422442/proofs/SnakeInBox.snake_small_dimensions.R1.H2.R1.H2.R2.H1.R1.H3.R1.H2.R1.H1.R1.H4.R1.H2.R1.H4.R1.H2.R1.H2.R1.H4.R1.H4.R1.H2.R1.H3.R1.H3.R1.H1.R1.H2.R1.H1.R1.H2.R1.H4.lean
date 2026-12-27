import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s18194 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371657641756916432920) (lf 90117) (lf 90117)) (node (lf 103915460010125) (lf 918833286473154612) (lf 103915460010125) (lf 103915460010125)) (lf 1826967) (lf 3195149)) (node (node (lf 13624500363) (lf 954849988058529820) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286629) (lf 1004393985898496014) (lf 33538930286629) (lf 33538930286629)) (lf 942181) (lf 3473761)) (node (node (lf 83418980840616371656237060) (lf 1144030862041055260) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126004372394033306) (lf 1153044112770859068) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 15906480301) (lf 13087014940)) (node (node (lf 319523) (lf 1116979577060327454) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 936839987327270950) (lf 59928551661581) (lf 59928551661581)) (lf 13872528070710259286072) (lf 918813493921284112))) (node (node (node (lf 2483101701) (lf 783709904489005080) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994319) (lf 1144014369366736950) (lf 34637904994319) (lf 34637904994319)) (lf 14564368537) (lf 3326245)) (node (node (lf 1171471) (lf 1144006672784883740) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1099000914557960212) (lf 134702322573461) (lf 134702322573461)) (lf 7852630117) (lf 3252619)) (node (node (lf 10671562903) (lf 9297915704756752678942) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672815) (lf 74770549178376) (lf 69823216672815) (lf 69823216672815)) (lf 2105583) (lf 1144021518340046878)) (node (node (lf 1026915284316102788) (lf 900812290893873192) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 100949364644900102929465358) (lf 1099009158747635760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 70926889558125) (lf 9150296708473952649232))) (node (node (node (lf 13221798021) (lf 9297978751853001097240) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971407) (lf 1135043453861691488) (lf 131403384971407) (lf 131403384971407)) (lf 1826971) (lf 3424567)) (node (node (lf 7600842271574581174406) (lf 1116988373152940060) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104703966975552176150) (lf 1004406082137194534) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1958119) (lf 3441023)) (node (node (lf 10671579283) (lf 9297942726354516951070) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 666609714423037964) (lf 17114325175) (lf 17114325175)) (lf 112434676543674628493180980) (lf 927851487487967304)) (node (node (lf 1384489) (lf 918844286689706056) (lf 1384489) (lf 1384489)) (lf 14027448521) (lf 2089087) (lf 819734303461523472))) (node (node (node (lf 92918464454789) (lf 9150539907251877609496) (lf 92918464454789) (lf 92918464454789)) (node (lf 92487031301390908245950482) (lf 1099000913752653832) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 14832804045) (lf 3391821)) (node (node (lf 936828446616682632) (lf 1135007169977434140) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279021593) (lf 116011630624816) (lf 66524279021593) (lf 66524279021593)) (lf 7315742763) (lf 927848735823216664)) (node (node (lf 999886538786652302) (lf 900806793335734302) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 7010609506107596963860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523800631) (lf 774702708455309328)) (node (node (lf 1342097980609806346) (lf 7527082325669036064814) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 134705007206549) (lf 17249067261) (lf 954846689523630104)))) (node (node (node (node (lf 1138821) (lf 756688306724732952) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 1116991671688233012) (lf 846771849111306380) (lf 846771849111306380)) (lf 9076798002143725928598) (lf 3227925)) (node (node (lf 9887797112474236461066) (lf 1144001175226662940) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325255864357) (lf 1004406080526581774) (lf 64325255864357) (lf 64325255864357)) (lf 942187) (lf 3195245)) (node (node (lf 117108257235077) (lf 1135043453861691420) (lf 117108257235077) (lf 117108257235077)) (node (lf 173731159187508) (lf 1099008066416705644) (lf 173731159187508) (lf 173731159187508)) (lf 13503584176538450182190) (lf 878294296917508126)) (node (node (lf 10773132748219717271556) (lf 9372062969021915398174) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130306960629957) (lf 855775192826708006) (lf 130306960629957) (lf 130306960629957)) (lf 1153058410315284696) (lf 1134986279256293392))) (node (node (node (lf 4630618117) (lf 7379508360984463310872) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 1135017065582428232) (lf 61026049810471) (lf 61026049810471)) (lf 1007709) (lf 3162411)) (node (node (lf 43433863667727) (lf 109962706092060) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 122606552809508) (lf 134702322458773) (lf 134702322458773)) (lf 7852564517) (lf 3449251)) (node (node (lf 10671546503) (lf 819749700785061918) (lf 10671546503) (lf 10671546503)) (node (lf 1564855) (lf 846751500763332616) (lf 1564855) (lf 1564855)) (lf 17248919761) (lf 878300895061114926)) (node (node (lf 30239724216359) (lf 9371873823335123632168) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297862) (lf 1098981670956531768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68726792364093) (lf 7527028265980833103888))) (node (node (node (lf 9597689991) (lf 9298059816646293913624) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 1004379691844468744) (lf 131404458745999) (lf 131404458745999)) (lf 9224371956932425629850) (lf 3227961)) (node (node (lf 1140973581) (lf 900818886352863260) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974220161190) (lf 1099000915765919782) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15503777959) (lf 878285499884830736)) (node (node (lf 1269899) (lf 7527082316872943042590) (lf 1269899) (lf 1269899)) (node (lf 17181425852) (lf 8781397854696597929998) (lf 17181425852) (lf 17181425852)) (lf 139104664576213) (lf 927853686511222860)) (node (node (lf 31339370061863) (lf 927853684967718988) (lf 31339370061863) (lf 31339370061863)) (lf 14027399313) (lf 115457138711704186097745982) (lf 1116971880478933008))) (node (node (node (lf 110511187435657) (lf 1134990677303361560) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282388627) (lf 1004392886252634124) (lf 12282388627) (lf 12282388627)) (lf 1826911) (lf 3375445)) (node (node (lf 1204243) (lf 1117002666804314140) (lf 1204243) (lf 1204243)) (node (lf 12819341467) (lf 130856849883184) (lf 12819341467) (lf 12819341467)) (lf 15906726091) (lf 1135014318682636312)) (node (node (lf 8191210140077751713934) (lf 7822338308443889827870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 9445588731040941719572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712130743) (lf 7822104113566684741648)) (node (node (lf 10994736874783047434250) (lf 9297978763947629002798) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 9003002018649834406036) (lf 17249050873) (lf 1143997876691763224)))) (node (node (node (node (lf 1204359) (lf 819749700382408728) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9372062981116543303732) (lf 1433647) (lf 1433647)) (lf 5973385241) (lf 3440927)) (node (node (lf 95117487743109) (lf 819747494782369820) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 1071979316391034894) (lf 64324987297813) (lf 64324987297813)) (lf 1876163) (lf 3342701)) (node (node (lf 954862087250813074) (lf 6420223629252828135454) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2072765) (lf 7674485120582419595272) (lf 2072765) (lf 2072765)) (lf 17114718439) (lf 878301993499017246)) (node (node (lf 99517413531813) (lf 6715398561528040243240) (lf 99517413531813) (lf 99517413531813)) (node (lf 8117504253868195217548) (lf 9445588740936546369574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2072827) (lf 6420178585559972954128))) (node (node (node (lf 10000343173) (lf 810731502253277208) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585063) (lf 1135019264605683788) (lf 61027123585063) (lf 61027123585063)) (lf 1007691) (lf 3211569)) (node (node (lf 113809185431687) (lf 136350985551900) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675319459988) (lf 1004417077119418404) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1876133) (lf 3375485)) (node (node (lf 3825410069) (lf 1116987276192055326) (lf 3825410069) (lf 3825410069)) (node (lf 12819292335) (lf 7674701293364533772296) (lf 12819292335) (lf 12819292335)) (lf 16443662515) (lf 107214061436974)) (node (node (lf 100617059377319) (lf 1144006672785342504) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 1153025966801928248) (lf 1712209) (lf 1712209)) (lf 114852565098911132447113276) (lf 819749699845537808))) (node (node (node (lf 11208351879) (lf 9298077831044803428376) (lf 11208351879) (lf 11208351879)) (node (lf 1369121227842846736) (lf 1004396184519131144) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 8389402717) (lf 3244349)) (node (node (lf 44533509398543) (lf 1116991671687872540) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772813353) (lf 1004410480452206634) (lf 31339772813353) (lf 31339772813353)) (lf 1876137) (lf 107212048171024)) (node (node (lf 4093878285) (lf 9297969747952281223198) (lf 4093878285) (lf 4093878285)) (node (lf 2097340) (lf 6567779561946705330196) (lf 2097340) (lf 2097340)) (lf 136905641074869) (lf 116561319559252)) (node (node (lf 26940786647049) (lf 116559776055380) (lf 26940786647049) (lf 26940786647049)) (lf 1990867) (lf 9445881521099733975230) (lf 756688302966538264))) (node (node (node (lf 1006739467) (lf 9372080980121890029592) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286643) (lf 122604942196748) (lf 33538930286643) (lf 33538930286643)) (lf 778271) (lf 3539285)) (node (node (lf 7748434236364146507923) (lf 1117004865827602460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259563) (lf 122608297689144) (lf 12819259563) (lf 12819259563)) (lf 16040943787) (lf 13087637532)) (node (node (lf 2080579601) (lf 927828391100006430) (lf 2080579601) (lf 2080579601)) (node (lf 5302231115) (lf 936838887815643172) (lf 5302231115) (lf 5302231115)) (lf 17114783927) (lf 9371630615761105649680)) (node (node (lf 15772000427) (lf 927837187193028654) (lf 15772000427) (lf 15772000427)) (lf 974919) (lf 3187075) (lf 6715326495137909162008)))) (node (node (node (node (lf 1597587) (lf 1144008873553674264) (lf 1597587) (lf 1597587)) (node (lf 61026184060971) (lf 927841585239539766) (lf 61026184060971) (lf 61026184060971)) (lf 8120901705) (lf 3195173)) (node (node (lf 918813498284261508) (lf 954855485616750620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995733) (lf 1004396185324437524) (lf 103915996995733) (lf 103915996995733)) (lf 1925315) (lf 3482023)) (node (node (lf 1237015) (lf 7527028273677414498334) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 9445471630853560107016) (lf 16980091061) (lf 16980091061)) (lf 140203773255855) (lf 954870333990141982)) (node (node (lf 99517413499013) (lf 9297942731852075089960) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028331806735) (lf 103358120001584) (lf 61028331806735) (lf 61028331806735)) (lf 2056435) (lf 7526983229984559317008))) (node (node (node (lf 11074117765) (lf 7600878297068635340824) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 1144027563506270286) (lf 96218744414351) (lf 96218744414351)) (lf 1810635) (lf 3227955)) (node (node (lf 6420178585566483398790) (lf 819750793317302300) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508531) (lf 1153044111160246308) (lf 65424767508531) (lf 65424767508531)) (lf 16443547845) (lf 3506557)) (node (node (lf 118757524684948) (lf 7600842271570151194654) (lf 118757524684948) (lf 118757524684948)) (node (lf 17114325167) (lf 9002947931467330224136) (lf 17114325167) (lf 17114325167)) (lf 68727597867061) (lf 1135014320561684532)) (node (node (lf 1035927981531660455) (lf 1135002775152721966) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 53331750412305) (lf 9445872513900345131228) (lf 7600842263873569800208))) (node (node (node (lf 79790579942186610048679940) (lf 9150512885654113337368) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 167129056083984) (lf 950373879711924232) (lf 167129056083984) (lf 167129056083984)) (lf 6241820701) (lf 3547567)) (node (node (lf 79724190736521) (lf 918834384642424860) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136297) (lf 14160429104) (lf 66524279136297) (lf 66524279136297)) (lf 16711753897) (lf 878300893584719896)) (node (node (lf 2080563215) (lf 9150404802561591132190) (lf 2080563215) (lf 2080563215)) (node (lf 1663171) (lf 81367618945044) (lf 1663171) (lf 1663171)) (lf 9298262528114529304756) (lf 139651063988320)) (node (node (lf 11342766217) (lf 1135043457082949752) (lf 11342766217) (lf 11342766217)) (lf 102762974726248130400632900) (lf 70927023841401) (lf 819738698689249304))) (node (node (node (lf 11476770955) (lf 810734797835190300) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299827) (lf 1071979316256817164) (lf 64325524299827) (lf 64325524299827)) (lf 8657838161) (lf 3318163)) (node (node (lf 46732801187861) (lf 1135020364117164060) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065187498) (lf 140752454680632) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1639370194860933196) (lf 109964249595932)) (node (node (lf 6509797401) (lf 954849988864278558) (lf 6509797401) (lf 6509797401)) (node (lf 8634004080183119200394) (lf 936838887815708708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13872528070710259515480) (lf 783705503086903312)) (node (node (lf 95119232770189) (lf 1144009971320225838) (lf 95119232770189) (lf 95119232770189)) (lf 1777815) (lf 3318163) (lf 7822131139562495524888))))) (node (node (node (node (node (lf 90119) (lf 774711505085333528) (lf 90119) (lf 90119)) (node (lf 130304812884133) (lf 9298077846437966217268) (lf 130304812884133) (lf 130304812884133)) (lf 2023623) (lf 3260685)) (node (node (lf 1155085) (lf 86867861291036) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 1004396184921784334) (lf 33538930286613) (lf 33538930286613)) (lf 827427) (lf 3490145)) (node (node (lf 99516071190675) (lf 136347495694364) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548349) (lf 1071979319612260414) (lf 1548349) (lf 1548349)) (lf 9298226494919463764140) (lf 136352529055772)) (node (node (lf 352291) (lf 1134993975838244894) (lf 352291) (lf 352291)) (node (lf 100344237589254090412032012) (lf 1153012772662280230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13872528070710125068344) (lf 954842291477118992))) (node (node (node (lf 4630585349) (lf 9150368770466037219352) (lf 4630585349) (lf 4630585349)) (node (lf 61027123601455) (lf 9372080996614564446262) (lf 61027123601455) (lf 61027123601455)) (lf 16711885001) (lf 3162407)) (node (node (lf 25840603766799) (lf 95669054717980) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996881045) (lf 1004393987374891044) (lf 103915996881045) (lf 103915996881045)) (lf 7315693637) (lf 3375481)) (node (node (lf 10268893319) (lf 9371702681051725103134) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 936823494652854280) (lf 69823216672799) (lf 69823216672799)) (lf 17248936145) (lf 107213658783784)) (node (node (lf 1026919682362613892) (lf 918826689403387944) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 100949364644900102929432590) (lf 1098976173398360114) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 70926889558077) (lf 9297870661063897497616))) (node (node (node (lf 1105927) (lf 9371765728147973521432) (lf 1105927) (lf 1105927)) (node (lf 105015105872015) (lf 1144050653250650208) (lf 105015105872015) (lf 105015105872015)) (lf 2056395) (lf 3522871)) (node (node (lf 7600842271574514024582) (lf 1135002771930857500) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104730989123407757334) (lf 1004407181648838694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892519) (lf 3473791)) (node (node (lf 10671579275) (lf 9371729702649489375262) (lf 10671579275) (lf 10671579275)) (node (lf 12819226783) (lf 7231790286609372577804) (lf 12819226783) (lf 12819226783)) (lf 112434676557187076642734132) (lf 954873085252239432)) (node (node (lf 26940786663461) (lf 927851485944463432) (lf 26940786663461) (lf 26940786663461)) (lf 14027448465) (lf 70927023726655) (lf 9371765723749927010320))) (node (node (node (lf 110510650499205) (lf 9298113859841822457880) (lf 110510650499205) (lf 110510650499205)) (node (lf 11289920812058490978322) (lf 1153044109281198088) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 16980353237) (lf 3359055)) (node (node (lf 114358941237388) (lf 1144014369366392860) (lf 114358941237388) (lf 114358941237388)) (node (lf 11511025036863824265240) (lf 122608700391472) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449960491) (lf 954870333587488792)) (node (node (lf 999903581552459926) (lf 9150485867354883948574) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 9002857866071852417044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16712130803) (lf 6420151563962208682000)) (node (node (lf 1342130966160039970) (lf 810743596881182766) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 134704470204565) (lf 17249067257) (lf 83569326391320)))) (node (node (node (node (lf 1204357) (lf 9150341748868272947224) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 1135006070466150452) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510288981) (lf 3277077)) (node (node (lf 9887797112474035109892) (lf 94569274605596) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 1004407180038225934) (lf 64325255864341) (lf 64325255864341)) (lf 1892581) (lf 3244397)) (node (node (lf 117110136316053) (lf 1144050653250650140) (lf 117110136316053) (lf 117110136316053)) (node (lf 1423205656064065564) (lf 1153051261945249900) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 13503516619794991923246) (lf 107213927727134)) (node (node (lf 10773348927599102173218) (lf 9372080983420424912926) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 130305886822541) (lf 936839987327336486) (lf 130305886822541) (lf 130305886822541)) (lf 8523849851) (lf 1143993478645252112))) (node (node (node (lf 2483200005) (lf 7527082313574408159256) (lf 2483200005) (lf 2483200005)) (node (lf 61027123585067) (lf 1144024264971386952) (lf 61027123585067) (lf 61027123585067)) (lf 680011) (lf 3195179)) (node (node (lf 87420906365067) (lf 112161729380380) (lf 87420906365067) (lf 87420906365067)) (node (lf 846776247694688404) (lf 1004406082002976804) (lf 846776247694688404) (lf 846776247694688404)) (lf 6778560549) (lf 3506553)) (node (node (lf 12282224791) (lf 900814494077878302) (lf 12282224791) (lf 12282224791)) (node (lf 1564847) (lf 936823494652919816) (lf 1564847) (lf 1564847)) (lf 2105553) (lf 878301994572759086)) (node (node (lf 88858040197222780681601030) (lf 954855486422417448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8191291231262545068174) (lf 1153024867290284088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 114852675792889672658419804) (lf 7600815242275805528080))) (node (node (node (lf 11208302727) (lf 9371846792941266337816) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 1004380791356112904) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810525) (lf 3277113)) (node (node (lf 26939175854093) (lf 918833285130780700) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974220161174) (lf 1153044111294464038) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 2040039) (lf 107212047613968)) (node (node (lf 4093878299) (lf 7822230222052832739358) (lf 4093878299) (lf 4093878299)) (node (lf 17181425852) (lf 8781451897892126474254) (lf 17181425852) (lf 17181425852)) (lf 134706483601589) (lf 1135019269370642508)) (node (node (lf 26940786663433) (lf 112161729544268) (lf 26940786663433) (lf 26940786663433)) (lf 696403) (lf 115457138711701987074490430) (lf 1134986279256850448))) (node (node (node (lf 110512261177481) (lf 1143997876692320280) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308953267) (lf 1004393985764278284) (lf 16308953267) (lf 16308953267)) (lf 794719) (lf 3391829)) (node (node (lf 3422724115) (lf 1135017065582231580) (lf 3422724115) (lf 3422724115)) (node (lf 12685041835) (lf 134155384815664) (lf 12685041835) (lf 12685041835)) (lf 15906726059) (lf 1144021517937393688)) (node (node (lf 2080612377) (lf 9150503881753393463326) (lf 2080612377) (lf 2080612377)) (node (lf 13490495625) (lf 747687701855387684) (lf 13490495625) (lf 13490495625)) (lf 17114783987) (lf 684626314640162832)) (node (node (lf 11745468587) (lf 7600959373956556062766) (lf 11745468587) (lf 11745468587)) (lf 9002984002601856041108) (lf 17249050873) (lf 6198817661073102192664)))) (node (node (node (node (lf 1597575) (lf 94568201322520) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 9372080995515052818484) (lf 26941189349415) (lf 26941189349415)) (lf 6510288969) (lf 3473695)) (node (node (lf 112709673787525) (lf 900812289282998300) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 1099000914155307022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1925351) (lf 3162479)) (node (node (lf 7822230218758660702340) (lf 6641584558137745408030) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 7674512142180183867400) (lf 12685058221) (lf 12685058221)) (lf 17114718415) (lf 900827138461597726)) (node (node (lf 95119098552453) (lf 7527055300772736909352) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707800064226900869260) (lf 1098971775351783466) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114816755) (lf 6641539514444890226704))) (node (node (node (lf 11074084997) (lf 9371756720948718764056) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 954876377143345230) (lf 61026049777679) (lf 61026049777679)) (lf 1007643) (lf 3244337)) (node (node (lf 96217938927759) (lf 138550008840220) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 1062972118612672548) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 3391869)) (node (node (lf 84122774184073) (lf 1135001674701570078) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 7674728314962298044424) (lf 12819292319) (lf 12819292319)) (lf 9224480056519836713138) (lf 1135014320159031342)) (node (node (lf 100616656707719) (lf 810743601981456430) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523156041) (lf 9445588753031174275132) (lf 44535523156041) (lf 44535523156041)) (lf 114852675792886373586534460) (lf 918828891647868944))) (node (node (node (lf 11208417415) (lf 9371864807339775852568) (lf 11208417415) (lf 11208417415)) (node (lf 167129056133160) (lf 122604673695752) (lf 167129056133160) (lf 167129056133160)) (lf 6510321693) (lf 3277117)) (node (node (lf 3288473613) (lf 1135006070465789980) (lf 3288473613) (lf 3288473613)) (node (lf 31339772813337) (lf 1071979318270083114) (lf 31339772813337) (lf 31339772813337)) (lf 2040009) (lf 107212584484888)) (node (node (lf 33537050976269) (lf 9371756724247253647390) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 738671706507608084) (lf 565315) (lf 565315)) (lf 9298276040563618513108) (lf 1135023667417153620)) (node (node (lf 31338833158153) (lf 136350985551968) (lf 31338833158153) (lf 31338833158153)) (lf 1728659) (lf 9445881521099197104318) (lf 94568200765464))) (node (node (node (lf 2885787659) (lf 756691601501437980) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579237) (lf 1004406080392364044) (lf 31339638579237) (lf 31339638579237)) (lf 1827023) (lf 3359063)) (node (node (lf 1220629) (lf 1135019264605519900) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 129757338239032) (lf 12013887643) (lf 12013887643)) (lf 15772246187) (lf 107214061027356)) (node (node (lf 6509813785) (lf 9150512888952648220702) (lf 6509813785) (lf 6509813785)) (node (lf 13893214411) (lf 1153011673150652452) (lf 13893214411) (lf 13893214411)) (lf 16577781943) (lf 711647907975233552)) (node (node (lf 11745452171) (lf 954858784957300782) (lf 11745452171) (lf 11745452171)) (lf 103367511432038938879508502) (lf 3219847) (lf 7379409281792660979736)))) (node (node (node (node (lf 873778601320824964) (lf 6641611576436974796824) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 34637904994343) (lf 954863183003811894) (lf 34637904994343) (lf 34637904994343)) (lf 8120901657) (lf 3227941)) (node (node (lf 918828891648401546) (lf 92365419511836) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702859460787) (lf 122605479002132) (lf 134702859460787) (lf 134702859460787)) (lf 1990851) (lf 3178869)) (node (node (lf 3691192343) (lf 7600815249972386922526) (lf 3691192343) (lf 3691192343)) (node (lf 16980091053) (lf 747672308692598792) (lf 16980091053) (lf 16980091053)) (lf 9372022478413690945710) (lf 107212987695134)) (node (node (lf 125906229502117) (lf 9371729708147047514152) (lf 125906229502117) (lf 125906229502117)) (node (lf 61028197556239) (lf 114354578456624) (lf 61028197556239) (lf 61028197556239)) (lf 2056427) (lf 7600770206279531741200))) (node (node (node (lf 13221601413) (lf 7822239225953552613400) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 1117009263874277460) (lf 131403384971431) (lf 131403384971431)) (lf 2056413) (lf 3391797)) (node (node (lf 7600770206283894702214) (lf 900815587817930780) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638441930791) (lf 1004396186532397094) (lf 34638441930791) (lf 34638441930791)) (lf 16443547813) (lf 3359103)) (node (node (lf 118757524684936) (lf 7822203200455068467230) (lf 118757524684936) (lf 118757524684936)) (node (lf 17114325151) (lf 9445669789237164769288) (lf 17114325151) (lf 17114325151)) (lf 66528305913909) (lf 918841538581725238)) (node (node (lf 1035923583082487942) (lf 918833291573428276) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 53331750395977) (lf 9445872513900345000124) (lf 783705506442493968))) (node (node (node (lf 84122371432583) (lf 9298086838244058185752) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466419) (lf 1004417075240370184) (lf 1466419) (lf 1466419)) (lf 8389369933) (lf 3178821)) (node (node (lf 114908697059465) (lf 954863182198259740) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136281) (lf 14965735472) (lf 66524279136281) (lf 66524279136281)) (lf 1117019166727536808) (lf 878301993096364056)) (node (node (lf 4228112399) (lf 9297978755151535980574) (lf 4228112399) (lf 4228112399)) (node (lf 46734412161093) (lf 801722101290909716) (lf 46734412161093) (lf 46734412161093)) (lf 9298276040562678857908) (lf 1144052856904466556)) (node (node (lf 11342749833) (lf 1144050656337707128) (lf 11342749833) (lf 11342749833)) (lf 102762089264516544363790356) (lf 70927023841377) (lf 900803493189877784))) (node (node (node (lf 10403045515) (lf 819741997224149020) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 1099000914021089292) (lf 29140480991253) (lf 29140480991253)) (lf 106390194929471084095537232) (lf 3375457)) (node (node (lf 83417800140907063963435012) (lf 116554675683356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004373065187482) (lf 1062972120223285308) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1639378441399468108) (lf 112163272884252)) (node (node (lf 6509797393) (lf 9150539910550412492830) (lf 6509797393) (lf 6509797393)) (node (lf 1679437) (lf 1098968476816965668) (lf 1679437) (lf 1679437)) (lf 13872528070710259515448) (lf 810727101253779472)) (node (node (lf 130303739125925) (lf 819754094670823476) (lf 130303739125925) (lf 130303739125925)) (lf 2023635) (lf 3350935) (lf 711652310450946072))))) (node (node (node (node (node (lf 155655) (lf 6420223625954293252120) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 927840485727911988) (lf 130303739076749) (lf 130303739076749)) (lf 1630359) (lf 3293453)) (node (node (lf 42333143965709) (lf 1116979577059786780) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524332597) (lf 122605076348942) (lf 64325524332597) (lf 64325524332597)) (lf 876647) (lf 3514795)) (node (node (lf 117108257235091) (lf 138546787385372) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723570810909) (lf 1062972120760156228) (lf 68723570810909) (lf 68723570810909)) (lf 1957999) (lf 138551552344092)) (node (node (lf 417827) (lf 1144001175227203614) (lf 417827) (lf 417827)) (node (lf 130305886871749) (lf 801731996895559718) (lf 130305886871749) (lf 130305886871749)) (lf 16712130805) (lf 79171279880208))) (node (node (node (lf 1409392645) (lf 9297942723055982067736) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 954873078608461896) (lf 61026184060943) (lf 61026184060943)) (lf 14564270233) (lf 3211559)) (node (node (lf 43432789811215) (lf 98967589650460) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460773) (lf 1004396186398179364) (lf 134702859460773) (lf 134702859460773)) (lf 7315693605) (lf 3408249)) (node (node (lf 12282175639) (lf 783720903766032414) (lf 12282175639) (lf 12282175639)) (node (lf 69823216607263) (lf 1152996279987863560) (lf 69823216607263) (lf 69823216607263)) (lf 2105581) (lf 13087637600)) (node (node (lf 1026919682631049348) (lf 927833888658145320) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 100949364644899552838074382) (lf 855787287454646328) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 70926889492541) (lf 9371657637358869921808))) (node (node (node (lf 2617319431) (lf 7822320290746845429784) (lf 2617319431) (lf 2617319431)) (node (lf 131404458746023) (lf 1144052852273938528) (lf 131404458746023) (lf 131404458746023)) (lf 1663131) (lf 3178809)) (node (node (lf 1187857) (lf 1144009971319816220) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 1062972118746890278) (lf 105015642841255) (lf 105015642841255)) (lf 16040911015) (lf 3506559)) (node (node (lf 1302683) (lf 6715425577628246376478) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 747674507715854348) (lf 17114325151) (lf 17114325151)) (lf 139104933028083) (lf 109964249792584)) (node (node (lf 31338833174565) (lf 109962706288712) (lf 31338833174565) (lf 31338833174565)) (lf 114912724066449) (lf 115457138711704186634747998) (lf 927820694518611984))) (node (node (node (lf 92919001325701) (lf 9371900836136794882072) (lf 92919001325701) (lf 92919001325701)) (node (lf 12282405043) (lf 1004380791624548364) (lf 12282405043) (lf 12282405043)) (lf 16980353229) (lf 3408207)) (node (node (lf 114358941237384) (lf 954873077803057180) (lf 114358941237384) (lf 114358941237384)) (node (lf 11511308765289616048152) (lf 122609505796144) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 16040960235) (lf 107212585041944)) (node (node (lf 999903581552459918) (lf 9298059819944828796958) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302198343) (lf 9445579723841686962196) (lf 5302198343) (lf 5302198343)) (lf 17114800375) (lf 6641512492847125954576)) (node (node (lf 10994736874783047434250) (lf 9297969756748374245422) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 9003002018649834406084) (lf 17249067257) (lf 1116976278524887064)))) (node (node (node (node (lf 1597573) (lf 783720903363379224) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674252) (lf 1144013269855109172) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973385289) (lf 3391773)) (node (node (lf 95117487743115) (lf 783718697226534940) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299813) (lf 1004417075643023374) (lf 64325524299813) (lf 64325524299813)) (lf 1925349) (lf 3260781)) (node (node (lf 810731505810817156) (lf 1144052852273938460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548469) (lf 1153055659991761012) (lf 1548469) (lf 1548469)) (lf 17114718443) (lf 878297595452440606)) (node (node (lf 10773348921001831055364) (lf 783720904437121064) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306960629901) (lf 1098969576328593446) (lf 130306960629901) (lf 130306960629901)) (lf 16980599027) (lf 6198817656675055681552))) (node (node (node (lf 4630814725) (lf 7600869289869380583448) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810447) (lf 954875277631717452) (lf 61026049810447) (lf 61026049810447)) (lf 1007699) (lf 3244331)) (node (node (lf 113809185431691) (lf 116559775957020) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098981675319574692) (lf 1004407181514620964) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 2007269) (lf 3187075)) (node (node (lf 12282159239) (lf 954857689606422558) (lf 12282159239) (lf 12282159239)) (node (lf 1564831) (lf 1152996279987929096) (lf 1564831) (lf 1564831)) (lf 140753462198480) (lf 900827139535339566)) (node (node (lf 88859811120685952419553314) (lf 1116985074618466344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125297806) (lf 1071961172301299768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 114852675792889672658419772) (lf 756683908678221840))) (node (node (node (lf 13355786375) (lf 7822338305145354944536) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 1004392885984198664) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510321749) (lf 3178813)) (node (node (lf 26939175854089) (lf 954862082686615580) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986125593821334) (lf 122606955397162) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2040037) (lf 878288798419763216)) (node (node (lf 1946329101) (lf 810734800788160542) (lf 1946329101) (lf 1946329101)) (node (lf 17181425852) (lf 1071934784022183950) (lf 17181425852) (lf 17181425852)) (lf 139104933028069) (lf 1144026468625399884)) (node (node (lf 31338833174537) (lf 113261241172046) (lf 31338833174537) (lf 31338833174537)) (lf 1745107) (lf 115457101795695841518534718) (lf 1143993478645809168))) (node (node (node (lf 7379454313395251101828) (lf 9298275989428408090648) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1089971177462849682) (lf 1004396184787566604) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 778319) (lf 3424597)) (node (node (lf 10403094675) (lf 1144024264971190300) (lf 10403094675) (lf 10403094675)) (node (lf 12685041819) (lf 140752454680624) (lf 12685041819) (lf 12685041819)) (lf 16846282987) (lf 107212987154460)) (node (node (lf 2080612369) (lf 9298077834343338311710) (lf 2080612369) (lf 2080612369)) (node (lf 14027399305) (lf 7674593222366639472676) (lf 14027399305) (lf 14027399305)) (lf 16577880247) (lf 9150269686876188377104)) (node (node (lf 129204361732267) (lf 900815589428756526) (lf 129204361732267) (lf 129204361732267)) (lf 729159) (lf 2105597) (lf 774706007527112728)))) (node (node (node (node (lf 1204363) (lf 1116987275789402136) (lf 1204363) (lf 1204363)) (node (lf 34637904994347) (lf 900819987475267638) (lf 34637904994347) (lf 34637904994347)) (lf 8120967257) (lf 3490079)) (node (node (lf 112711552868493) (lf 918826688060915740) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 1153044109683851278) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1990887) (lf 3244399)) (node (node (lf 954862087049461892) (lf 6715371534432717832222) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091061) (lf 738665109437841416) (lf 16980091061) (lf 16980091061)) (lf 17114718383) (lf 918841536971112478)) (node (node (lf 125905692598437) (lf 7600842277067709333544) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854109071898132620) (lf 9002866885365735079978) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114816747) (lf 6715326490739862650896))) (node (node (node (lf 13221568645) (lf 7379517368183718068248) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585039) (lf 1117005965339394126) (lf 61027123585039) (lf 61027123585039)) (lf 104576584825608356753915930) (lf 3162419)) (node (node (lf 113810124972175) (lf 139649520484380) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638441930803) (lf 1071979317867429924) (lf 34638441930803) (lf 34638441930803)) (lf 15906676933) (lf 3416479)) (node (node (lf 84122707067016) (lf 1144008873956327454) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325175) (lf 8707800026287440527368) (lf 17114325175) (lf 17114325175)) (lf 2007157) (lf 954870335466537012)) (node (node (lf 127005875298439) (lf 819750801236213806) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750412365) (lf 9003083069142965534782) (lf 53331750412365) (lf 53331750412365)) (lf 141304224719069) (lf 94567664451600))) (node (node (node (lf 13356032135) (lf 7822347312344609701912) (lf 13356032135) (lf 13356032135)) (node (lf 1369121227842846736) (lf 122604673761288) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 6241820749) (lf 3309885)) (node (node (lf 3288473609) (lf 1144013269854748700) (lf 3288473609) (lf 3288473609)) (node (lf 66524279136309) (lf 1099000916034355242) (lf 66524279136309) (lf 66524279136309)) (lf 2039977) (lf 878288798956634136)) (node (node (lf 85837127663780156267462668) (lf 7822239229252087496734) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 9002749779680795328532) (lf 1614019) (lf 1614019)) (lf 9298276040563618513076) (lf 136352529055840)) (node (node (lf 31339370061833) (lf 138550008840288) (lf 31339370061833) (lf 31339370061833)) (lf 1744981) (lf 9408965512754617893054) (lf 783709901133414424))) (node (node (node (lf 2885804043) (lf 94568603435036) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579221) (lf 1004410478438940684) (lf 31339638579221) (lf 31339638579221)) (lf 2089183) (lf 3424599)) (node (node (lf 29139004497941) (lf 1144026463994478620) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845791403) (lf 130856849883192) (lf 16845791403) (lf 16845791403)) (lf 1941613) (lf 107214463729692)) (node (node (lf 6509813777) (lf 9298086841542593069086) (lf 6509813777) (lf 6509813777)) (node (lf 15772278987) (lf 801730897383931940) (lf 15772278987) (lf 15772278987)) (lf 2039929) (lf 756683904920027152)) (node (node (lf 1053937981860438154) (lf 1116988373153349678) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1827033) (lf 3252619) (lf 7526983234382605828120)))) (node (node (node (node (lf 1089541) (lf 6715398552731947221016) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 1116992771199860790) (lf 26941189316623) (lf 26941189316623)) (lf 14564368585) (lf 3260709)) (node (node (lf 918828891447050372) (lf 1116985074618007580) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 122605479067668) (lf 99517816152213) (lf 99517816152213)) (lf 1089999768121016514) (lf 3228021)) (node (node (lf 3691241495) (lf 756691605259616286) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 7674593206973476683784) (lf 1564735) (lf 1564735)) (lf 1958125) (lf 1116999920575774750)) (node (node (lf 810742502202318980) (lf 810740298346299432) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 100949364644900102929465414) (lf 140746078748720) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2072701) (lf 7822131135164449013776))) (node (node (node (lf 11074183301) (lf 819738701508034584) (lf 11074183301) (lf 11074183301)) (node (lf 105015105904783) (lf 1135023662652194900) (lf 105015105904783) (lf 105015105904783)) (lf 1810587) (lf 3522869)) (node (node (lf 7600842263877932630150) (lf 954858784151683100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638307680295) (lf 122606686961702) (lf 34638307680295) (lf 34638307680295)) (lf 15369543845) (lf 3383707)) (node (node (lf 118757524668552) (lf 783713203023888414) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819292335) (lf 6124985642184786214924) (lf 12819292335) (lf 12819292335)) (lf 68727329169461) (lf 107214598307894)) (node (node (lf 1035927981128999046) (lf 98967590010932) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 53331750363153) (lf 9445872513899808129212) (lf 9150368766067990708240))) (node (node (node (lf 110511187370119) (lf 9371873814539030609944) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289650596080848748562) (lf 1062972116733624328) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 6241755165) (lf 3227973)) (node (node (lf 114908697043081) (lf 100062001020956) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279119913) (lf 122608163455024) (lf 66524279119913) (lf 66524279119913)) (lf 1925227) (lf 900827138058944536)) (node (node (lf 86441664369572064459407374) (lf 9371765731446508404766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 9002812830075578630164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8523817079) (lf 684626310076760080)) (node (node (lf 92919873962120) (lf 1144052855360962684) (lf 92919873962120) (lf 92919873962120)) (lf 102762974726248130400632852) (lf 70927023808609) (lf 918817891967795224))) (node (node (node (lf 11476787339) (lf 900806791724777500) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 1004384090293698574) (lf 64324987412517) (lf 64324987412517)) (lf 843877) (lf 3408225)) (node (node (lf 83418980840614172431630340) (lf 1117009263874179100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126004373065121946) (lf 1071979319478042684) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 16980484301) (lf 113262784528412)) (node (node (lf 6509764625) (lf 9298113863140357341214) (lf 6509764625) (lf 6509764625)) (node (lf 59928820162629) (lf 1153011673150717988) (lf 59928820162629) (lf 59928820162629)) (lf 113643749955258445950812216) (lf 819734300642738192)) (node (node (lf 103915460059277) (lf 9371765743541136310324) (lf 103915460059277) (lf 103915460059277)) (lf 1827015) (lf 3227913) (lf 9150296712871999160344))))) (node (node (node (node (node (lf 1106053) (lf 6715371531134182948888) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 954862083492184116) (lf 130304812884109) (lf 130304812884109)) (lf 2023575) (lf 3178773)) (node (node (lf 9887580933094851559428) (lf 1134993975837704220) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638464533) (lf 122605076414478) (lf 31339638464533) (lf 31339638464533)) (lf 942183) (lf 3178861)) (node (node (lf 99516071190661) (lf 139646433230876) (lf 99516071190661) (lf 99516071190661)) (node (lf 173726931255324) (lf 1071979320820219984) (lf 173726931255324) (lf 173726931255324)) (lf 69826438094895) (lf 139651063988252)) (node (node (lf 1351717) (lf 9298275992726942973982) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 846767993437749286) (lf 130305886871693) (lf 130305886871693)) (lf 17249018101) (lf 1116971880478375952))) (node (node (node (lf 2483134469) (lf 6715425574329711493144) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 1117002666804510792) (lf 25841409253391) (lf 25841409253391)) (lf 16711884953) (lf 3227943)) (node (node (lf 43433863553039) (lf 100067101294620) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859460757) (lf 122606552743972) (lf 134702859460757) (lf 134702859460757)) (lf 7852564549) (lf 3424633)) (node (node (lf 10671546515) (lf 810742501530304542) (lf 10671546515) (lf 10671546515)) (node (lf 1432179319744348190) (lf 7674647250169005228040) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1941713) (lf 138551552737404)) (node (node (lf 1368103) (lf 9298086847040151207976) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 882808885621522488) (lf 131405532717199) (lf 131405532717199)) (lf 68727329366077) (lf 6420223621556246741008))) (node (node (node (lf 2617368583) (lf 900803494800850968) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 14965956656) (lf 131403384938639) (lf 131403384938639)) (lf 2056347) (lf 3211577)) (node (node (lf 9346855575561) (lf 819754091852234780) (lf 9346855575561) (lf 9346855575561)) (node (lf 855784546461073558) (lf 1071979318001647654) (lf 855784546461073558) (lf 855784546461073558)) (lf 16577781927) (lf 3539327)) (node (node (lf 1269907) (lf 7379508364282998194206) (lf 1269907) (lf 1269907)) (node (lf 1556668) (lf 1098955282677432332) (lf 1556668) (lf 1556668)) (lf 136905641320661) (lf 1135017070347386952)) (node (node (lf 22542605918217) (lf 1135017068803883080) (lf 22542605918217) (lf 22542605918217)) (lf 14027432081) (lf 115457138711704186634616894) (lf 954842292282884112))) (node (node (node (lf 92919001391241) (lf 1116976278525444120) (lf 92919001391241) (lf 92919001391241)) (node (lf 12148170899) (lf 1004384090159480844) (lf 12148170899) (lf 12148170899)) (lf 138553297895628) (lf 3457359)) (node (node (lf 114358941221000) (lf 109957605818396) (lf 114358941221000) (lf 114358941221000)) (node (lf 12819341491) (lf 129757338239024) (lf 12819341491) (lf 12819341491)) (lf 16846266603) (lf 1116999920173121560)) (node (node (lf 999903581552427150) (lf 9371846796239801221150) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893181639) (lf 8781505944386189901844) (lf 13893181639) (lf 13893181639)) (lf 16712130791) (lf 6715299469142098378768)) (node (node (lf 1342130965958639626) (lf 819750796135940142) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 8117540287063797563540) (lf 2105599) (lf 1134990677302804504)))) (node (node (node (node (lf 1138823) (lf 810742501127651352) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 9298276004821570879540) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8120901717) (lf 3522845)) (node (node (lf 112709673787531) (lf 810740295393411100) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299797) (lf 1062972117136277518) (lf 64325524299797) (lf 64325524299797)) (lf 1990885) (lf 3309933)) (node (node (lf 954846693886673028) (lf 774711505487986718) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548461) (lf 7674476113383164837896) (lf 1548461) (lf 1548461)) (lf 16040943823) (lf 878300893987373086)) (node (node (lf 88255274414891845003001860) (lf 94569275064360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898132676) (lf 1153012772662345766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980599019) (lf 774706006990241808))) (node (node (node (lf 9463472261) (lf 7822230218754297856024) (lf 9463472261) (lf 9463472261)) (node (lf 34637770711055) (lf 1117004865827766348) (lf 34637770711055) (lf 34637770711055)) (lf 679963) (lf 3178801)) (node (node (lf 87420906365063) (lf 11543511068) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675319574676) (lf 1004410480049553444) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1876165) (lf 3219847)) (node (node (lf 1253401) (lf 94568603975710) (lf 1253401) (lf 1253401)) (node (lf 2089151) (lf 7674692286165279014920) (lf 2089151) (lf 2089151)) (lf 7852679219) (lf 918841538044854318)) (node (node (lf 88859811084653856798556166) (lf 1134999473396383784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 1098982770468175928) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 114852675792889672658288700) (lf 783720902826508304))) (node (node (node (lf 10134610055) (lf 9150503878454858579992) (lf 10134610055) (lf 10134610055)) (node (lf 26941189333009) (lf 1004393985495842824) (lf 26941189333009) (lf 26941189333009)) (lf 6510321741) (lf 3195197)) (node (node (lf 3288473615) (lf 98962489376796) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974220062870) (lf 122606955462698) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1876169) (lf 810727101253836816)) (node (node (lf 4093878293) (lf 9150395795362336374814) (lf 4093878293) (lf 4093878293)) (node (lf 2097342) (lf 8781587005880947834894) (lf 2097342) (lf 2097342)) (lf 139104933028053) (lf 113262784675918)) (node (node (lf 31339370061861) (lf 1135020367338766414) (lf 31339370061861) (lf 31339370061861)) (lf 1728707) (lf 9445881521099734106334) (lf 711652306021744664))) (node (node (node (lf 1138699) (lf 9372062965723380514840) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 122604942131212) (lf 1482805) (lf 1482805)) (lf 1040479) (lf 3490133)) (node (node (lf 12013707411) (lf 954875276826345500) (lf 12013707411) (lf 12013707411)) (node (lf 16845873331) (lf 122608163455032) (lf 16845873331) (lf 16845873331)) (lf 16040943819) (lf 107213658325020)) (node (node (lf 6509813789) (lf 9371864810638310735902) (lf 6509813789) (lf 6509813789)) (node (lf 7969930299079227113608) (lf 9445480653445977653284) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114783975) (lf 9297843639466133225488)) (node (node (lf 11611234443) (lf 7600977388355065577518) (lf 11611234443) (lf 11611234443)) (lf 974937) (lf 2105593) (lf 6641539518842936737816)))) (node (node (node (node (lf 1597579) (lf 1135001674298916888) (lf 1597579) (lf 1597579)) (node (lf 26941189349391) (lf 918834385984782390) (lf 26941189349391) (lf 26941189349391)) (lf 6510288921) (lf 3178789)) (node (node (lf 774698310208405636) (lf 927833887449874460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996995749) (lf 1004393986301149204) (lf 103915996995749) (lf 103915996995749)) (lf 1892547) (lf 3285391)) (node (node (lf 954862087250813060) (lf 7379454321087469649950) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091053) (lf 7674584199774221926408) (lf 16980091053) (lf 16980091053)) (lf 16040714415) (lf 927848736225869854)) (node (node (lf 99517145063557) (lf 783718700582027304) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898083468) (lf 9003083058147849257002) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2089211) (lf 7379409277394614468624))) (node (node (node (lf 10000375941) (lf 7527091320773662916632) (lf 10000375941) (lf 10000375941)) (node (lf 105015105904807) (lf 1135020364117311566) (lf 105015105904807) (lf 105015105904807)) (lf 1827037) (lf 3195187)) (node (node (lf 113811198713999) (lf 810743593928343580) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339772796967) (lf 1099000915631702052) (lf 31339772796967) (lf 31339772796967)) (lf 15906676901) (lf 3441021)) (node (node (lf 972861642219094152) (lf 6715398556030482104350) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819226783) (lf 8781587002582412951560) (lf 12819226783) (lf 12819226783)) (lf 68727597867093) (lf 107214464090164)) (node (node (lf 819750800968704134) (lf 95669055127598) (lf 819750800968704134) (lf 819750800968704134)) (lf 53331750412361) (lf 139104664527037) (lf 1135001673762045968))) (node (node (node (lf 40134926016521) (lf 927825092565123096) (lf 40134926016521) (lf 40134926016521)) (node (lf 167129056133136) (lf 1004406080123928584) (lf 167129056133136) (lf 167129056133136)) (lf 8389369941) (lf 3162431)) (node (node (lf 44533509398537) (lf 900819985864507420) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772715033) (lf 122607492284464) (lf 31339772715033) (lf 31339772715033)) (lf 1646761) (lf 878297595049787416)) (node (node (lf 1302559) (lf 819742000042917918) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 747678905762365460) (lf 1630403) (lf 1630403)) (lf 9298276040563618382004) (lf 138551552344160)) (node (node (lf 11342766245) (lf 139649520484448) (lf 11342766245) (lf 11342766245)) (lf 64327135043605) (lf 2105473) (lf 810731499300290584))) (node (node (node (lf 9597722763) (lf 783713199668314140) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 1062972117002059788) (lf 64325255864371) (lf 64325255864371)) (lf 1826975) (lf 3490139)) (node (node (lf 46731190542357) (lf 954876376337989660) (lf 46731190542357) (lf 46731190542357)) (node (lf 855787295240175770) (lf 134155384815672) (lf 855787295240175770) (lf 855787295240175770)) (lf 1639378441399517284) (lf 107214597963804)) (node (node (lf 1946361873) (lf 9371873817837565493278) (lf 1946361873) (lf 1946361873)) (node (lf 15772246155) (lf 9002812838871671652388) (lf 15772246155) (lf 15772246155)) (lf 70926621122617) (lf 94567663894544)) (node (node (lf 103915460059301) (lf 1135002771931267118) (lf 103915460059301) (lf 103915460059301)) (lf 2023641) (lf 3285391) (lf 7600770210677578252312)))) (node (node (node (node (lf 872488965) (lf 7822203197156533583896) (lf 872488965) (lf 872488965)) (node (lf 61026184060967) (lf 1135007169977778230) (lf 61026184060967) (lf 61026184060967)) (lf 16711885013) (lf 3309861)) (node (node (lf 918828891648401540) (lf 1134999473395925020) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573477) (lf 1062972117538930708) (lf 134702322573477) (lf 134702322573477)) (lf 1876069) (lf 3277173)) (node (node (lf 10268893331) (lf 9150341752166807830558) (lf 10268893331) (lf 10268893331)) (node (lf 34638307647519) (lf 7674611221371986198536) (lf 34638307647519) (lf 34638307647519)) (lf 17248936173) (lf 1135014319085289502)) (node (node (lf 1026919682631073957) (lf 9371765736944066543656) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 100948774286038799349235726) (lf 1098982770468175920) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727732019261) (lf 711647912404434960))) (node (node (node (lf 13221666949) (lf 9150404799263056248856) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746027) (lf 1144030862041153620) (lf 131404458746027) (lf 131404458746027)) (lf 2056415) (lf 3359031)) (node (node (lf 7600842271574581174410) (lf 95663954444316) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 93696104730989123407855638) (lf 122606687027238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449927719) (lf 3408255)) (node (node (lf 2080612379) (lf 9150368773764572102686) (lf 2080612379) (lf 2080612379)) (node (lf 12819292319) (lf 666609713886167052) (lf 12819292319) (lf 12819292319)) (lf 112434528969722038816768052) (lf 918844288233209928)) (node (node (lf 1035927981531652230) (lf 100067101638710) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 114912858316945) (lf 9335178535360133824700) (lf 810727104206766096))) (node (node (node (lf 84122371432581) (lf 954846690329395224) (lf 84122371432581) (lf 84122371432581)) (node (lf 11289920813158069854242) (lf 1071979315988381704) (lf 11289920813158069854242) (lf 11289920813158069854242)) (lf 8389369885) (lf 3260741)) (node (node (lf 79724123619464) (lf 1116992771199516700) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279119897) (lf 122608297689136) (lf 66524279119897) (lf 66524279119897)) (lf 7449976939) (lf 918841536568459288)) (node (node (lf 105014031999119) (lf 7822320294045380313118) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 1098959680723943444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121147447) (lf 5829855753602429288464)) (node (node (lf 1400875) (lf 6715425586424339398702) (lf 1400875) (lf 1400875)) (lf 134704738771093) (lf 70926889590881) (lf 927825091356753944))) (node (node (node (lf 13624270987) (lf 918821190502694940) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 1004392886386851854) (lf 64324987412501) (lf 64324987412501)) (lf 876645) (lf 3440993)) (node (node (lf 83418980840616371454885892) (lf 1135023662652096540) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003272882405530) (lf 1099000917242314812) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 16980484269) (lf 116561319460892)) (node (node (lf 303139) (lf 9371900839435329765406) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 91263223595046) (lf 59928820162573) (lf 59928820162573)) (lf 13872496543863466033208) (lf 900799095143366672)) (node (node (lf 130303739125901) (lf 900818887963639860) (lf 130303739125901) (lf 130303739125901)) (lf 2023647) (lf 3178765) (lf 9297870665461944008728))))))
set_option maxRecDepth 524288 in
private def p18194 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c1eb812d052e2c9c595819906ba03ac2978b23163e09c413085f10c0e18bc34d80fd01fe14fc04282e104a1098607d8297164e06143148bea833303ac29781850cb6197c2f885f70c6a182c34f819904c1080e07d82a316260a5c59380eb001e2ce42978185025a07dc1018b1f04e22cd4270807303ca18b42fa863904c5066629f82db01f903ee0078b39025a197459984a701f612dc59a8283161e0e4c1c089bb03ee2c7c1388198850700e4100819c833313840c1807307020a1207dc00f1672197459984a706a6067c0d181f70402080c00e803d163e09c45878b351626060c03984e107020f5c0f2835d0c521ab432d400f8976003c07d8b2f054a07dc0cf40fb801e0a0c0fd81f9161e066407d81eb05e903ee0968b2305520a7c5898b2b164e054c012818501d60c1c326864f0ca217c42f985f50c6a18c43048bdd04a60b5c07d42f5961e2cd4096865d16660e4c1c089e085e71abc31841998422003c14181f9161e12ec0fd812d0332068c154829f16262cac5938153030a0c1c32685f10c6a2f7415982b7163a0a3e26181b883332c3c59a812d0082066401e8b3307262c4c1c0815311950a0e00784bb025a067c0d082a9053e007401c8b1316562c9c5878153030a0c1c141864d042217c45ef8635163a0adc5ee4283830a03ac183864d0ca217c42fa86350c122f7407d82b505ae2cc4195898c801f12ec0968b1f030609c4007819f03420aa4152803916262cbc5ec8b0e801f09c458f8183097604b45918283166a1384147820d00722fc40d186290c5a0aa414f85f10bea2c4c5958b270c5e1a1c31c80eb04ae2f7413180c505660adc2408b1d09f20dec2618099001e06f2147cb1f05062cd4270827103060a94100865d161e2ccc039838109460a165e481e4850708145878203165e09c458f8183025a0a0c1548bd9162509c658f8b2315c6085c138805116210a0e1028b0f04062cbc58f8183097604b40d18007007a2c4c5ec8271963e2c8c1088ae3043206ec2628b36825b04b413841f18bf61a420dac6ad0c4504b61378183030a2c7c59381b516560a3c0ca81f7165e0a0c1428b13167214c40f781f105e20bd4179812c851f2cac0c28b2703062c7c1378bcd162600f40d284bb16720bac1428b2e836b060c58f826f036a12dc0fd819e836b123430281b5167109c61378271051e12dc0cf81a3040600f45978bf516250a3e13782710cba2ccc1a98b35091a2ce425085f90c0a06d458f828f0346007401c803d161e2c4c039838117960e5c0f3428f84e2123459c8605036a2c7c2fc8b35094209bc32e8b33091e1a2c5878201165e09e414785a7164e2c4c5e08bb70d0e2fe42f8862917e11a2e03983811792079a32ec041097a068a302c48d167209bc0ce803d17e62c4a2fcc48d16722cd41378b2309ba137c2708b37163e06d45e9819d1666002401c81f5161e0e4c12083810f6506d60fb81b4891b2cd413784bb033e068c00e8039008200f45878b33162617e4270848c8bf32cd4251838106a613e4345868f0bea17e432e860506ba03e40458073091b2fdc58f4271964607042468b2717ce2cac1388be9163e2f8c5f846278bea189a5f4c26f04ea09dc58984e916712f9e2468b2717ce075c5714be7965609c6137827104ea09dc5978b13167207dc274c03d09760692246c26f16462fa4589803d09d212340d2848f096e12ec5db8b3516722f9c1088bf903ea0bc403e8b3104422c425f3c1c104a618bc2f886290ae62c7c17581b5836a2cba2b9c4e103c513a65958573163e2fa458981c104de2c8c5ff8bb70a622ce41428b2f04022f9a273c4e709d211225ffc573163e2fe45f886290be218bc0e0825316452fe658f8b2315c608541628b308ae72fa458981f7165e065417882f505e607bc0f88bf90a6215ca5fec25317f7188c356862e97f32cbc137812d0ae72ce40dac285165504b65db80ef007a296452d812d06b211241f08114825b127400d81b5093a006c2b9812d059d2fa65f48bcd163d2fde0fb8b2f17eb0a0c5954bf385162caa5f7c5310aa92fa65f48bef16552fc65f581e3161e13841028b3497df077c1418b2f0402080c5878b3500e613840f386290be218bc0eb8bed83822c8c571825297d32cac141828b165e2fa459c4beb80e607825f4c1c104de2c8c25d81a500722f9e58782e700e62cc410a8be583c22f8e31485f10c5e094a5f0c6af0c552f7e00380090376124c0fa4bdd81d609725edc1f509e22cda5ecc15300e60c1c0f08bd7872e19325eac355008212f41af443986aa010425e8360872f1ab43144005800a09821c9c39708720e4a33cc6790c092f4e02084bd03412f4615b8b2a979f1a8430d4bcd96560a0c13a8b2f05d62c9a5e5c5ff0cb6022c07c835c979313e431486ad0d0d1ece5878b1101c2032c3d940c187e618443548674817f02fc00780c089cb1314272851a95c72c745918213163d2b865718ae10811166e17f85998b36166424e44ef8286006a25cc35507c612e41b144ed89de13b42244bc7884a04ea5e2c67d17871ad433544478d6a19f218bc59103d60c5c17e42f98b2e174a09ec427027504d609e83f902690bde17c844705ed2f0627084f6977f049c0a08168848f091c0df4bbd828a058a5ddc41b05b615f25dccb1302622caa246c48d007a06925dbc0ef04d9) (ReplayFast.packedGroup 6 0x5cc46740ef829e05445898b0f01de00dc0864199800a2c5c00e802d00562ccc58983e301de045207fc4b3000a2c5c00e802d0056009c5998b13161e0d541f180fe832f05fc254828d0315052603880cb010d04b6314862303c607842428003035d038659181cf1655025e0028b1700e709cc595400f807e12e2002c00f03ae001201cc149028e006a012c18317b100160708ae3163a2c7c0c1800f038204b45958005004a2c9c15b81ad0c4a17cc315863704be12240f14025800a2cac0708ae3163a2c7c0c1800f0382009459882bb035a18942f9862b17e2003c0e080e1163e060c58e8ae3000a2cac0128b31057606b431285f30c56188c2f8864d025a00e414b829f165e2ce42b9830904062cd201cc00f03822cac58e802516620aec0708b1f03062b8c00281ad0c4a17cc31584b1034a00e45f58b0e804b01cc00281f301c22b8c58e8b1f001e07040968b2305ce2cbc0d58197053a0a7c5898b39004a2cd427085a703ee17c4317864d04a2066418540258a3a2cdc59180e115c6003c03981c1163e2c7400284e303ee17c43178251018a17fc09682e703e606ac0cb829d1626025c01241f78306188c31481af000607920d5c32b136501ce0708ae3163e060c0398bf0832b1abc300400581c22b8c002826100e718a42f8862f001e03845f64005890a003c0708ae3163e060c0e08b23000a00e4587807303ed001624280e115c62c7c0c1800503c504060b882e2800b2cac080800f0962069458e80e115c62c7c0c181c1025a18a431585f10be6191431282e30356000c0028b27053a2ee2080c4b1034a2c74243848508fa2cac0708ae3056e06545938b13052e0a7c5978101167106660628153012e2c3a080c0e1163e060c0968bd903c62c3c31485f10c9a1a6c1848199025a04041018540800b03845718b1d163e060c00781c1025a121424381e50c5618b42f985f51656189431c82b7000a06aa142c6bd0d4509860708b1f03062fc20fbcbe303c907ce007806f01c22b8c58f818303822f9459141998b4e2cd20cac29d17a22c9a070c1f703322cc459580e1056e0bc459340e183322cc40ca8b2303e601e403e8b0f01c22c44065821d0f5e0cc43d841f3830206645988b2b001e070459181f3042208f45888bfd04c107ce0cc8b31032a2c8c0fa84f1166e087c19489b483330654591819900f201f458780e11622032c11081f30f5d066617085f10c460bd40078195165607040fa819905090bd6595800f03822c8c2788b370446075c58e8181057612fc0d642e1832a003c0e08b230c5e0b84129821104462f6a170c00f03822c8c03c807d161e2c4411082bd819609420cac19503ef2c740eb800e832b0af45918b2b03ee2cbc0fd8b35001e06440ca812d05c20bd410d8b3105e22c9c2908b3b0b4a0c2432686530be217dc31a868d04be120424484f685eb2cac007819503f606440fb8b2f057a069c17084f1098204b4394849d05ea2c9c15b89df065215b416442f585e209ac59882bb13bd097e0c082b704bd0b860c08b23166a003c0e0812d166e12fc10f82530c5e135429685f10bda188c4f281ad0b4e0adc59c8bef164d0af65918b2b001e070410882bd047208f458e8b3104a62fec0cc42bd84222c8c59581f9161e003c0c881c1025a2c4407080cb0d9e094431785f10c460984142c1d7163909861088199008e2cc413081ae850707e40734271830208440d681af057a011c598823d1621098625f823f166d06661088181057606b40d584bf008e2cdc1208b1082030f541eb8b3306aa03fe1c5836281d700f415181a481170e241c28448810b1ab431a400f96560214597800f167206645878101011611fc24184a716662f4c32e81fb163e09c403981e50c5217c42ff802516260a7410180fe804b2c3c0398b2f1646054c01280ea811704040428b2f001e2ce404582038b46080a0d1c151060d03ae06980868117040425b8199161e0214597800f167204b407f826101d6068c0fd829d163e09c4589818300e6054c012830b0c9a194432985f10bea17dc314869d0c060794045848906f615041ea83d71666098e1aa836284c304040cc8b0f010a2cbc0078b39025a010401e8b331626054c1eb830b0ca217d434e85430aee080e2928b3a81ff040425b8085001e2c9c07f80eb033e00f415740ff830a04040428b2f025a07ec58f827101fd04060cc8b0f010a2cbc0078b39025a2cd425085a70962080c1aa804102021972100c05508110406100837b06c62f541ea841d02020a74593852f0a821a742fa8651061104061ea8b390b4e128452c8b1307d2054c01284630616227c32885f50c121a7408082e10a8508060428b2f001e2ce459a85a703322c3c09682610d1a17dc1004261801e2ce40428b2f166a169c25084fa84070214597800f16722cd42d384a103322c3c5998381040617dc34684fa840706645878b35001e2ce40428b2f0b4e04b4100c65302a20c2a0ccc085165e003c59c812d007203ac0fc8205163e09c459a81830b4e03fe5f880fd97ae0c2204cc37b013103ee27b825305e61a22042c08500720804075c4b10341021607d8b2b052e2c9c1518b13001e2ce40968b0f004a080c5e98b3306a6129c1eb819906ba0dec0428381166a12dc27583150a050216587820317a62ccc0078b39094e03ec1518b13004a)) (q (ReplayFast.packedGroup 6 0x1ad431d45f78d2e192a2fac6ad0d2510d633b843487e719d41f945cb88de172a2f9c55f177507960c181e485f311d417c436186aa0d82299c3d10a6503c61e980f087cf0f341f343eb879a0faa1bcc35906f10d7e1aa835e875711cc1d5436986ae0da21d6c47307590ea623983a8875f11cc1d745d588ea17522e7c4750b9d174e23a85d2827b049409e416788ee059a0b0c47702c1058e23b81628ba311d42e8435d8ad60d721cac477177d04de08f813682d311dc0b4437386e60e522f8c0b3028a0d0c0b2c47702c91236246857c859311442c5855d0591179620381388b7704e409d8105094d050e23b814284c314f41e5845f060a09822bfc5430d7109862d780f904c10d0620d8537068202be259857e815702ac057801a8683106c22f8340859310542ef82c88b6f0b642af857c8b1f15742ec858b08be0c1429c82c9859216ba223c55d0bb2162c20785370afa1a9435a866b0d66111a2c6c58f0b1a12722cac6590c1d164e1d989ca8aef160435185738d7a11bc35d85c68adb0b642a6c55f0b01152e049801a87b70f2c1ed4387883e0e1a04fc475013d1016212806901ce039403b809d007600dc1b78405026d150e342866e8a831af4331453f864213aa1c3c3cd070d14be1e5840f01f214ec22c83dc8a1b0fe42038588870f153c1c3410188ee0402281c477177913ee08184a689d706a416144dd8a9612721f2c3cd07c90b262be82c90d651326259857c86830f2c07b8340898f17b41a442c98d6a1a92163c2c7080e0b2221ec421027110ee21d843d05f512e61e583418a6e0f7204fc341013d12de0348bc689672f0c35244a780be016c00d44a38bda0d4210dc477043512862c5828089271af431f4285850a18fa246c2b50d45122635e867307e5121e36184838d32199a240c32f06220d32223c45f079614dc2d7814f07b91076090838887d311dc1a28bbc87cb042c1f443d78ad216221bbc31106ed0e2623b8388871b0ffc2038389865a2ef21c3c46307d10e1615f83818d5219021bbc5910b750d8e2ca859309390d761e885930a650d4e23a8597068a175219fc3cd08c20fa2193c3cd07d10c561e683e485eb1a1434142f384ca0bea177c50d0a221272176c42702710bae23b83330256058a0f3c42703cd050e0a180ab02c10a3632c864284bf097c4454207840e19aa12fc98f051a097a170c67b056b1af435d429b88ca13f42de429984ca0b2a14bc14508ee2ef417d8127025609b2146c98f065a11dc080880302f2222a140c46f0ac20c8c2e341f383e616ba138c6b50d65098635b824707b9097e0b7890e848f1aa4336421b867e04ac5de42078d6a1afa0fbc5970aca11d42f2832f0ba107ce22386b283cf049409c41ad8a8a153424e41998d0a18520c7c6b50c19063634186850d5504b62c585ae820304845de40ff86ee1122077c41f0b1100b6016818c81c313242638408813f165c2b885d0812f124c039c04b0375002604b80e1164601cc598821100122c9c0028b1716560ad40e7809f0c2e186435686af0cae191c0808326812f002404b8b2681c32cac591821100122c9c0028b1704e6073c128809b013d01ce039800501c22c5a039c009164e001458b817f00e62c7411b824504862c7c59b8b1103ca18b4350861b01dd01ce0048b27000a2c5c03980ff163e001458b809f03c2185c58886ad049207cc59b40ff80122c9c11f8b37097e09c431186ad0c2e00245938005162e03be039809f800a2c5c0bf818903160074016802b004e12942548b3316262c3c59a8b39071612e204dc2f30c3100265958005162e2c8c0e7809b1662002458f82eb165e0a0404f86190c361abc35086470ca20c1c07f821b0446088458e8b3716221314028824704ca07dc09780ee81ff001458b8b2300122c7c1758b2f013e186435786311656073c129408b8986097a004cb2b1646026c5988005162e073c10a8009165e027c09686188013026c5988b23042a001458b8b2b039e05fc52c8a5b05de0bb404580ff0c2e186435686af0c5218c45f5857304a22c3c59a80c5035a081c004408b9646001458b8b2b039e05fc52c8a5b04de0a1c1448b1316720664045818d0c2e1ab43148beb0ae6078c5878b3509ba06b410385b70966140a045c005162e296452d808a825b1abc318825281ff027c5978b2b000a2c5c59181cf031e0a3204fcb2b000a2c5c59181cf050203fa04dcb2b000a2c5c59181cf02fe0bc41738b1f165e0a0407f86170d5a18a404d8b370432138c0f1409b9656001458b8b23039e2cbc1408b1f01fe185c356817f01360844122812d1639026e5958005162e2cbc1408b23163e073c07f86170d5a18a404d84e10a3a2cd204dc005162e2c7c0bf81e703c601d45718bf904c1002604d8009013d022e25584a516662cd401f808b09710a360028b1702fe062c0c484a903322ce20c7c005162e05fc14d829916722c4c254802b031d09862628b1104bf01440df41f389c607ca0f2c4e3045a01d40f241f79656001458b828105660b8a07fc005162e05fc07f41e1808e089c0bf825f035e11f4242818b03c207da12fc17f0c46189435686af0c2e18ac0c5847f03ed03fe0c581970312129459c80ff1669080e34b865283ef01d411381e483e708a425f81f683c30e5c30b41d782a2021a0d6c387071a11220d5c8790fae) (ReplayFast.packedGroup 6 0x2a9c55184c1156a137c10f8508898311cc23a84f10982146a1a6c0cf14d22a9c0ff8ab303fa01e41ff8475080211dc34a834d156a08fc11d8aad15460b3c55482bb12b90d3623a847708e625dc10884df0a122a8c11b823914fe0e64558852b06991a561088aa7156629a403c89b50d2a2ad2284c47308ee14224dac23f048226d234ac47308ee137c4dd8aa30a1312fc28486950bea189c317818104aa010c02380c5017629fa4ddc237047226d6556815b14fd1bbe28086ee8fa3110421f826505fd02962398477122202944ca47a9809202ea377c4730f5a1eac1da87a8819f06440ef80cf032210fc2008477086e0fd43e8830302720aa43778a6d14f607ec53b85bf0b4e227c4d7816f124126ce566880983f229ba3e8c40107ea1f4409c40cf832210041fa80cf0fa2201609c81df900a077c4d9889a900b11dc40288728fa30a8c53986ef8dde06443e8880503bf05ac0ef480588ee1fae48e81790fd51f460c8840108ee0fd409d81030fa21c2448e817b100a1e323e8c16f02da1c8c40287ac8ddf0644200847707ea226c43986ef02e605d43e887750276040c402c08d094d147e3e881df82de2022067c1df0322110421f840108ee0fd418180cf0a3e086417f829d0cbe04e4488888d02d620124d9c1730fa12636488898d132d033e0ef80cf0a3f0c0c0c88441087e10041fa82ff053a04e454d8adb029e04c43e840cf83be26d406280cf0a3e0814181819108e6110421f84770cbe0bfc05f829d053e26ca4dac1df04b218c4302851f040a0c0c1378441087e0bfc1838309053a0a7c0a78aa10b4e2a7a4d9c43f086e0c0c2df8a8f14fa2a4c0a785a7113d147e18181df041a29e428f8350931f110421f865e931b05bc446490f804e0622115c47308ee01f402880c2842b08545cf8b9304562e8210ac215176a08645ca4215842a088c5cb488b84aa15cc0f4483f848207d2408c25517f6060219bc47d090a13e2059c3370165203628385c8873f0d941db839e900f14c41364803916605e440b45bb883e118c2a7831486c317642dd403586d612bc01a83608fcb104c1db847a80f703b403d801a8f87104c228847a8f671b0c362848305ea0e741f6847a8f630b7416a82df100d1ebe444875d82f2200234dc5e113021a6c48145e18bc222140bc87fc8d9f229c4df81791021027600b800d0139067e25d819e8cdb19b42c046c782da25322f0c16f02e61f92148c9b7114605e440642898bc20d3a143c291050e2ddc1458b50850f0a241438b5c85232e8c5ad829116e91a1e0b78930815f14ec057466b8b8219ac34346bd82f61f5a35dca0f0bb6284235ac44f08f51ace19d80aa885710ac1f944ef929e157c4a2448782f21bd2193c451089e280a0b2c315064e00fc08641278a0e0d941b884870b9902ae09380ab0253049c0b38165025213ba357c311065a0d32356c14502c91aae19089e28d5305d43ae41638bda0a6a093c141024e058a353c51b0642141c5b346a18792039a34fc9050bb2241a34ec12707111a6e0b58866871b165c1c685d08d3305e43e344ff89fe16f234bc1eb05ed02ce05981648d27157c2ae88e28d230cec2e843418abe0d02057c40f015e0f2a347c55f0aba288a346c5390a6e281a345c4ff041d1a1620a86848d1300fc13146878ac220fa170c5cb05c211ea342c40f0836217a341c861082e28ea08bc11708f51a062ae855f0f8519de226861a8ceb2c2c2d38b0c87b70d6c1ed457f8afe04b2339c86302e625f2337c539091b162c246846e8afb15f4336c18d08f519ae2ae855f1085199e2ae855f1441198e51d85d9147d198606782588cbf0cac0f582fc851b0a34363465b881e14dc22b861a8caf14ec29c8862870b15841c286c08ae72f843184515872e07a227ec3110cad10ee194830d04ca10ea1c7c5150ba5045e2b9867a8223119427e838e8017045c00581108cb3130c0df426b84d609942ac465786520d22329c58b04c119461ac84488c4714e4311464f8bb6276a325c32f0a2a0be2324c32b06910ea628983a88c8f101c0b446458b2e0bea25ac1d117390d7e25a835e8c870da4204464181f22d92259c4b30af1125624a85548c7f0b542be436786ce0ea231ec14304b918ee1b2853e8b8f113420583bb06b6171a31cc0e701ca023c31bc0b1003518d603381348c5b019c09d462b8ac2156a314c4070275189624186808c470b7c2be461b89920f2a30cc3450c2b165c2e8460f806a00bc1c9460d88621712276c3750a1e0ea21d3c41b05be163a1bcc4ed074e0de22a6c2db0a99182e5e283d8890f121c1ce45c787b62f0c33e847a8b7715742adc58b08dd155e0a28160891f156c24785568137026c12c44bd8ae21742020c041097a069229fc37107390b1e13282c6890300fc1af404d809a10221eec03d07d5097621085ba83c7158429f41af8bc21202016c4ab005906160c2825c830306040d741838306078a0f4c18303d1062e0bf818a873f11b41cf43cb87960f721ecc3cb07b111ee235847a88df11bc2e3415d88e205722e4c46f0b91171623785c48b9b11bc2e643a588da0e921d1c46d07450e76236839c874311b41d0418982fe0622304c6590c7910d634284348bfb1a842fe46078d421922302c6af0c9d180e35786188c031abc34443f38d520fca2ffc6a90d4d17ee35a86608bf3))) (q (q (ReplayFast.packedGroup 6 0x243c301863100ea2a14042c0d304b101d600e890f0c3e19e40138075010a0524112808982a22bf2042c01d00f3243c30e820303462b7203ac071003a243c30186310c3e19e401382bd15ba05440648086803b2a9c55a8a7f044a0072035c02f00fa00b40ee401d954e0af4318819501962aac0a8801d0ef1011e0238923063e267a023c32506422452015c47308ee029c051891a80530c4c4c7401d80e2032c0a48089003a007c014837b149a2abc035835e8043011c0108223005500860108ade808f2a44581822115d100ee20083f5100900de0dd8013093900be11c822a8057084411a8231150a08ac55e40218422089410f8a8b04562b0a001c04b098a06ea000c313019e00040018037041d000e067803b00060004015826f004206243018631005e1874101847308ee07fc0428211008e031406680d5017e2a3c5488a890a460c242d28a94808f000c015826f0076008404d8188805f082c104825308e611dc108804700ee030c028802f04261474569402f8a3a2b1a015c001000600ec067826f08e611dc015820b041200bc108804700ee010c0618a5100a2084c5274047842211cc23a804709ca012454182131501012610b821d1575011e5698217152100be28e8ad314be010c5488075005e0314128888b0c6611fc07d402f80862a440f08ac7005e012c0ec806d06da2c1c06886ee808711cc23b8077008d00ae000802b03fe00de28e8a7880570004001803b019e09bc10780790056180c3188253042200dc52f802d0cc22a4201bc211098100b623984770092030a015c18b0056129457d4001800600ec13780370002010c0ff80bb0132094a015c17f005a06240c58197005612940c1409980f209bc108821f044a035c5258a8f005e129426f82590316031431081f1013213e206bc47308ee02fc11580d9149d02ee0ff826f000211cc23b80bb0422089406b80bf018a096206bc021031218840f88a8f1512129426f814b04b22a5429580d588e611dc06280d7017e2a3205dc26f0002094a042c0d504a9010e137803b000600dc0008042808f03643d4404384a611cc23b82110432087c1128abb1506014403b80c2800305fc319862f179e0e5c016818903160004010802b093e11fc25484a5030607fc021821903d1010e5688a9915aa0e2c1f18688806f000c01d80cf04de082402182530c662f3c0c480370315010e108821f044a29ac1158a64806f12a453d84ab14ea00840158a490302299a007cabb03ca2a02001c23b0076033c137847308ee29bc56e8adf006e082c566800f0c2e06d41cb80030a3a2ba40f28a8500ee030c0288043157a08a405d400380062ba41228249157a078454240038422138c0f281e9150a000c12180bb157900de11d8adf14de00ec067826f03fe2b9c252818b0c2e06d401b8211047a08dc11f8a85157a2ba402380ba806f09bc57384a5031618741018adf010a03a456e826f060e0c242d285a715da2bac0a78a9b05422b5c194803715b601e4200847707ea061448a81df0e120adc09d8103157a012c00d418595b611d423b818503662af415b81fc836708ac2848a8515d20e642958ae4830b11cc200847707ea25c40bc817b0fee18b43cd40e9810a09bc57384a50316187410185f715be2b7407482f1060e2b5c137847308020fd40b5816d15b60b8c15b8abd04562a140548857134a18b43e2414b8b4a13da074cadd04de07b2042c26f15ce12940c5861d04062b7c5238add08d211d423b808505e20c1c1848ad70b52167c2d28adb02960adc15c8abd045614245428ae901d20e6c21a86c508de250c0b789f881d311cc23b893902de27c2042c26f15ce12940c58617010a2b7c23b8263126e1c34488807904de0ffc20082f115ae0b341558185036600dc074801a84c709bc57384a5031618742fb8adb05c605ac120c173117d08ee18e834683fb257428384c115d107b60b78306801f05fc1fe83ff08020fd40168189032e2b840158aeb0716003c54d418394ba2a7c5848b0503030f8c01a40fb979e062a01dc0cf14d200ec07d8183156a2a9c552851d156613841088180830703ec1088aa7154a138c0c0cbe3030503ee1898aa508e611dc553820b0a3a2ad4271821901f602fc53f8075111603442938ab081f70864271847308ee0314046888b04a2000c03a863314fe189c0618051154602ee25f81808077033c53481fd03fe2aac5598aa7069a1a540f6821101762a8c11d82370472130c55a8aad14fe137c2e18253157218bc2fa803b0a160e642958ab08077094c318860108fa0cdc07d837b0b4e2adc256852b15620df455783550076137413140bb842202ec53f8241156a14843dc8ab908fa12142d280fa848312fc3dc40bb842201e4239847704822ad425f82530c66189c0c08043008a02ec06c8a4c8d2b2a9c03c847308ee130455a86951546087c25f87b914fe02fc06180c5008620423dcc04717fa060234ac4c1156a2a9c23b822b14fe08944c684c1156a2a9c1158a7f044a11cc0ec8a4d019a1a543dc87bb0732135455887bd0a56177455c469589822ad4553822503fa11cc04a869515620e644f789f10776135c4f546958a560d42284c47308ea26d21a6c0cf14d207fc5598079069a1a5428449b589e2131428d4695845629fc553847508ee130455a8225128627e40b788c48a13) (ReplayFast.packedGroup 6 0x7c0078029049e00840018441087e0d4401380850552000421f8401086e0fd40fc81fb03de16fc0158151005a1e2438284fb0275009e20083f5004e04e40a785ed005900a60218021003e0004044800f00a20aa4013840107ea00a2028c47700060084220843f086e014417f81fb0b7e27dc4a0816f11850146000801f0042010c044800f08020fd414e8027005304e40a78028807707041128217007614242628acf037607540258a508077070457a81d50075010e1948346805311dc01487d4805b11dc3f3888702e62412013ca9d03922a5a010c0270001007e56e804315d200040138021150a00b400181c104de130c0dd804b14a601444d98071003e031c0a8830b010e19e432a405181fa0792021c02d0002070428484c50fa206e201dc09914bd00b60108a85157a00b4119822715d21304566402d805a2ba42908350805b00845428001004e000c137843f086e03f40f28acd136607ec0168a9b02a6230c2f685bc805b2af456d843f07fe100421b829d05522b5c16685bf056e27a2010c003000209bc0508add15b600bc55e81cd14a6010c0168a6f00de01f41a88151159a14841858ae90c9a138c11485148007000c0078000803b01440db400380060004017806b003a2a040e48a86803b01b40358001000600bc010801d0a4a14ac01d80970146169c0e58a5c80770004010847708e602fc14f8283088210fc17f401d8002000c0178441087e007403a85a30076025e57b81c9159101ae0008003005e2af40358003150a01b6021802d00fa08342928350805f0704036802f150901b60e0806d098606ec0258a8703aa292a036c1c1005f00bc02887d1036d01ae52981cd15b5008601081c303962932010ca4f03a22a8a001c003088210fc17e8003014201ac010850900da2b0c1108abc80db08bc10e8ade80d7000c03580010006009c0fd808900da025c220843f014a2bbc57985a701362bda052c441087e072456080a301370a7c17d40978002009c0fd8add15b6202455e8ae70576169c45c8aeb02a60aa454d408983820a3a036c1c115be2bc40e4828f158501ae220843f05e50126018806c80070004013800315de2b6c0448abf00d60124112821715ea1424567406b80d62bba044c00315b62bbc0008027043a0124035c29d055201ac57b85a715e50126200847707ea2a7409c814f012e00a612088768007000401481c90006026c5604003800200a40e48003004e070420083f500920aa409c808906520a3a04bc7d508e611dc3ef80a90f9d022654b85210262053c56382250fa90126000802903aa0724013819b038210041fa8089053a04e404b80a3152e07ec098814f00921f5204bc2c5051d022621f83ff0a6601ac0518089012e29742d38a6081472b142d38ac88113130c01b406b888210fc03540298002009c220843f15ba00a414e82a915d6169c573806b83f60bfa014c473080211dc1fa8139153604c40a787df0f9e02a43ea4027805201ac0138ada805307040448aa6800700040e08003005201ac044caa9039207545518099149901ae0e081c3039e074455f809914a900a60018adb154e0004013c1c503a6070455e809914a5009602581b680070004001800f95de2b7404d81c91581000e00e800304de01ac102800f00522b345748a6f055208b40128a9a801f0074137800f15ea29c40138acf044a0092007c01d014200040e081c903aa028c04c8ac714d6003c02480cb0111028e5248a5f14a2032c11281e5011315cc12b407583822bb457c81d50392298c04c8aca80d70074220843f00d600ee14f82fe803b00040fd8089003a026c01d80750382075404c8a5d0b4a298a04dc1c115ba2bbc0ea8a570133012c26181ba80d701ac57f8b010b422bea044c08915ba072457740898076072403acaf30b4a2be2035c6750b4a168c584403b95da1694573401d95822b2c2d28ac48007000400e80030b4a147401d400383822bb457c81d50392298c0018aca807707045738af303aa072452e8003158900ae53881c914d500a657685a315d5009e57c8a9d0b460aa457b401d83822b7457781c903aa2b040018a56800300041898029003a00ac035803b004e020c071852306a1009e000831300520074013803b00ea026404d8088813311cc23b80988137026c112815115b9026e23b891102de265a04cc873111a02a444b4085853a0bfa01dc313088200a400e8027087e10041fa81df007604ec14e802d00fa0bfa03cc31306a101d60158a8504b218cc31886070c0a2a241378a8703be054401d812f02160c2c15482e5113214dc549406b88e611dc05f87a70f1a1eac0548a8902a21dd2015c47308ee031401580bf01a62a12015c02b0149009e0148313000211cc23b8027017e0314035825904de18cc3188bcf0c0a243c0d18aaa80d709bc03c8aa6804f0c4c000808304120074014826f00d601d42608071156a2ba457e8027121e032c30f867903ad01d6041820f00d60214239868b0a0202644cb8995014a26644c983b50f4e176c04d807501c5026e572852915d9026623982250a0e26944d385db0a4a2bb2042c47308ea11dc49189a90152266a03ac083041e11d4112899713360af43198bcf0a521a2c4878ab90bb62662035ca7f150a243c30186310109007601483130002020c1378191041e082428e806b003a)) (q (ReplayFast.packedGroup 6 0x21e1c98086891b14dc2ae848c894b1f94283867b0a820ad4306818a893f19a42a08254867f154419f444988c6112224ac3bd022d10d622783b5086910ae29d823c874b184c241861108e20d94054842b0749012e3f6804b10e912162f5835088ff121423f448b890a253a23fc47f12a1121624289870a7a25ea242c5390a7625f223fc5371295026623a8098809b048c026447d8a6e14e44a543678a1e0d9a239c541056a14fc1f885c4859715a4165443f861a010a1a5c30d069510be21f8769083a10ba237c1e7027a00c408a426b8ad20ca409282cb084e0f5c256826a88d30b4415e44558636131a220c331069d10fe34c8782886b141c1b887b310190a660a28298818311c41b280a90182049a14cc343062d06ee2b4829880ab01540dd442f8f3a1f1c0b7878287270e3c33d405d824601745e3436b8a020e4a0b0c36b02c110163bd88cf02ea21e21fac5d910cd0a260bf840482c312bc26d4143935a050c40581791139050e1fa841d123d050619d828881b7048409d814301b605040b040118022005405e423986560e7a0bfc4d702fe12dc08f8123047110960b789868803177c2ee890c87fb26242ed898687ef076c0b781e484a3177c12843f587ea2272128c53904a10fd60b789ac87cf05bc4ac4169868a051430a82f9080e01c40b443e5867608921e9c3d3079a04521f1c5dd0bbe284a1edc07f0c8d0f4621083e486bb26dc1ae8924871f150415a838e877f159c2b184cd09390ece213858887532d4c13f8b7a8743038432142c38ac20b0a1cfc30f068d03b6076810c873b0f341e88558873704842ab43998abe0b6415e43978ae217521c7c3a307420fc4306438d818211bc36086c507e60664217815c818310cc21680c102b90e2e2cb85ce86f3118c2a7837686df13cc0fa435d82de228a0b1c31102c50ce619c835c83a310340e841278766049a1b6c40f0ced044e00c800d0225058e2c8816286c70b5c0f1435d8bce0e3a19fc41f067d0d364fe832513bd0d261928360867b0f3c3284337876e273a189c45102590c2e1df8638861312cc1e5430785ba160217fc4150cd908b6227822c85df0d741774197832e174217dc09101bd0bce1fb8628828f15742bb41038206051a12bc26504ad0b96079863485c7140410742cd85ba163a162c125096d02c60588090857b047418f84ea857714e410442b9823a0572154c06701cd078616e81e0840f0d8410382308543017c09a428f883215b20f8c3c701cd051e0a381f08507019c09d81dd02461962032c065020f041c09a427380b602440714267878e0e4a131c3c701c5095e19e83130d2d09561d9863a8463115c11842538842077a03bc07701cd094622884150af908e6048823883f707ec3468a0a849713d429641fb84de1a3429d8a3c836306c40fd42498a6e16ba122c48b09290906248849b0aa9022e04581dc847f0b644fd423d881e186a11cc0690d4108de0c882b080a706dc0dc805301c108d6192832313cd08ce178820a8463103c25c414b8b16052a117c3350979052e0a58360840714c4101422d86e20ed428387b30b9508ae1da86b48453179c3254227815a18da112c5e7069d071e0e382948447157433740b78a2e02dc1d641eb83d6092a110c32f05f1087e35882b50941087620a844f0a76081204fc5e7013d086618e8360842f179c19783488427162c08b42098abe18fa102c3bb06b6182c23d4203897615520ffc3bb022d02161fb83f9010907f629c85ae83f70cf416341f986ae0f3c2044091811a024400d41378842041409b41f184ce03c608f80f083db0fdc2f241e98dfe006a0f2c6f7003507862bd83ef0b05077e092862c83b71c4400d41d98e3e006a0cac41908aa0d6c29d819483af0d0c28141d188aa0f6a0e6c3450719072e3428682836b0c3c32f41b388361532043c44d010d068e15484e88337157423741978ade15ac1b182ef0ba5065626483d883170edc1b2839c80ff112403f837883130ac415585310aa506160a284770b2211942244143824204ec0a184a683070dc41cf41818bde0d420a9c1530e6a14dc39c417f892e124407484da82a714ec29c875282971afc13885aa82931afc138812c82730c741a740a7878a029a098c3550936124421083e7062a042c2aa4111850e2d7c1398b5481fb0c441a340d38bda034a07dc31b094503a61e480a681af0cac1a340d58bd6034e188835081a303440b7816d0da1034638081750d95033e0b786ca812f025c066c17302de1b4a065c31b06a102ee1e380ba819305dc38040998ae20262063c3b109a602ec05fc0bf076a0eec3a040bf8e920edc39f40bb86aa0d6408840a786aa0d5c034842506dd02961e1835906ae0ea2051c16f0e05026e21383cf06ae15a404cc1250811025e372816b0e01022618981910559021e205847a810b06c419e82ce80eb16b421485b280e301f4278883e80df05bc3c7406d8bae0d42035c92f00a3204c0b588ae809705e4497403b82de05ac409403382e61f4a017c733093900b63af817b0f9d00ae0b781730d5100a625881db00660682001c1d90005009e29580e4804305e43ff401f82d621a2000c43f08820c4c32f8000801f003c56d8aa7038a2af2007c00f1546073c55f400f8392070c55440038986012c0de40018626000400f8029000600ec01740038002) (q (ReplayFast.packedGroup 6 0x26c21b83c7072102ee0c280950e15029e0bc86d4805f07dc01781f9001a006400b801304d602ec06382770e0e079419185610272162c08b8413014d04e60698704818f05bc05dc26b03ee00bc0c281f9001a006400b80130e42076c2b080bb0b1617bc269871308260edc09c8116817702ec38f402f805e175c026402f830a07dc24c84970a3600bc39080bb02de0b5a017c5db0176005c00980c303f2126424d849709221c7c01780a90a0e0f1c0638b4e830b07e41ac83cf030a0bb40e3841d05ae05e437485db0dd50b5e38285db0e0d071e10d85f106b20f3c0c281c705ae10740bc86da85af0d641e781850be2086c0e38337083a0b5a19ec30d068d0cde19b841d02f21b5a19bc56104d612940bc841d0663134c36e41c784d6003400c801700261c1413b870703ca1bcc20e85610b160c840e386d2814f1be420b80a70da50bb62b285e30c31028e051871d0e061d540bc841d0dcd028e051875485d30e6c01880bc85af05e437542cb8eae1d2c21a875a854b0f1c04a836a837f06fc152428782f61b4a13ec1790e0d09de1db84d30df10446088828704ee09f41d442b781a61d5a159c1790dd90a9e36481790d950a965a58b4d056e2d2213dc0d10e361b340bd86ec83b30d540068019002e004c38c85bb03b109d60068019002e004c38981d9076e09ea135c26b0e02117c22c82748547003400c801700260fda148c3550e8616ec3a3426b88a209aa108c00d093612442ac82110a1a0bb213dc5db022d09ae229844d04d5031e0fc83b7018e134c3a3427586aa1d5c2dd875084d70d540068019002e004c0f485bb0e09092e2c8824a84d31544094424b88ee051419e41f98dfa1d3c0b781790e2e10743704129884204a2088c287022209d413d8b7a825715a423b812b03f1018e049806301cd00f601e82a30339088e2ec82228487042c21e421180320452100c5d90919007600e841d0be20a4200ec41d04be0acc10881a9065a00741258b89040209a419085e70485080612f841d065a0acc108801d049606a4100426984be107419682b3042200740d4800504d22e4419081cd103109a620e82690642179c40c4269865a107412f82b30422007412581a91711092e16b82d905a2203c40a85ef0695090e25f88b4840300145c741ed839e2e0a0f3c2d905fd077632c81dc83af0c842f888a2838f105c08b41b9864208b20d1c21b114d04f6361848304a903fe4ea80ff100504ce2f7826a8253042c1f5411f88de09a416540ff883a24cc09489d480e714ec2af82d506d900ee085833e806304840eb402984020e82007c17b085d001626e80048013036c497400587fe097c0048005098a00ec25d84270bae003c1d983d70ac607b417989bf005200c44de8bb705a201cc077cb8d16d609f45c240eb883a24ba06dc16d0f6901261868350801f003c018c30d00d9003e2628005097600ec00781e7137e0bb409a8029023e0ffc12f80090bae26f440382d100620124039c1a9136e0136195834e80932dac13d8b8480632d4c5ab81c316b1003e26284bb0b0a14d400289d513ae134c4e284cd07fe097c00485d70076109c265872501e6068c1a8834f001e0c0c153831d137a0e7419489bf0ac20b4402487b5006204ec0778119023e048c026805713a2151c1f08109093a006c2cc82e901fd015e22b84c6809b0b443348671092618240e382c2806313341ce80f30b0a14d426989c513aa162c3928427006204cc026840906d20f0c02b854713a2115c20683cb0cd2091c15a86b70b9a16c4282824a80af0f0c24e855906ea143c08282270759012600780c500ae01240774009898a12ec26a85d7098a12ec01d842709960024092813b088201ca004c4c5097600ec21384cb00110016262803b09760e1c1ff84b3000900260de8003024604ea002c00500121edc20e84c880131c9c21380db098500162eb84cb138e097c00287b708f20d441a7800901d606e425e40eb81d604f4198807283730a940cf40eb837206f4121805b01c900262eb83510e4e109c1d983d70996100c2b181ed05e6133424e80eb000613b419b84bc800b097c4e38057077a175c26580050972002425e8441000512f625e8b9b1716070c5bc44bd897a2dc40e48b6c897b07140e78b808973097c4dc824f16462e6c5b88073038a2e02002c029000912ce26284d309750ffe26284d509750e1e26285db070e24d40b788b4870f107401dc4c509ba00ec1c384b90076176c26e84c5097a0e1a1b1c11b06c50e1e40c85db102d03be5908b1b03862c5201dc8af0bae00ec49780ed865a0d3a01fc463079a16ec2a7838701de0d54257803f07fe159c2b180ed093a163425944dd862201b2028c17902fa1dda019c03300a1136e0ba8776899305d449944a382de24a218cc3190945012e019804a898f10341e544c5865e08921e4c3110c9100ce0b7803285130f2414444c3926604a60b788b2803b06e400e81b7092e001c09444c182da10ba057c0f9015d12fe0bc89d6815f116405744bd82f222ca25dc4bb097a275c2ec89d4897b177c2ee89dc8977274c32789d8897305e445a44b7896e0edc2c944b7938a0ed44e044b389ce16e202cc5fd00b112c65e983ea893f175c1a74049809a01220e8c49f03a112ae2f7834e895317b418d84fe872705dc41842cf8ae20b3a06fc06701bd) (ReplayFast.packedGroup 6 0xa520c1c1750ef905c631a80df020a0424046801882b70a141cc415982e622020a9c1710f09052e0b98886826305ec3d1412b895e12b418a411582de1ffa089c17b0edd04460d48b86821f002c32040b993360c8c4884017914e22d419188748027004c00b80b8821b05143224063878a018a07ec125059d03b61ba836681d317ac1bc408181020dba052c0a5001903460ef8282818f103c18440bd88320c1a05dc41b0c4502762ec814a8133025417140978bb60c4a044c16f141900de04487bf006e1d92044c0890726233a044c6bd006f05f40bc877a806305ec3b0402f865a02d43564019822a006c091825c801b006404c80d3005e025c04e80bb001a00c40b787570eb21cdc22f855d0b1614e418285af0d621ae435b80e9056a150c2ff8745094214bc20c83070e7a1d441298722801b0064068800d005e025c18680bb0032026409f81f9068e0c7419580e902de04742af87590e621d14054850708320e940ae400d805e15d40698097001a026400c816f0e790036186800d0932126c00b849709220ca4163843b04ca04c417b8553055a022401b82570341022613281b1011207d205dc099003205bc197839f0e490276069802f0bae0274197834e812f025c00c409d813a177c2ee875a813b1d5c2ec875881331c040698705017607e400c802f0aea034404b809902fe1bc204cc5df0df6116c04b80bd01a21054115867b056a15041e78357092e004c37c80c7040a095405080a902b61bfc28286f306c2108419582390e0e093404e809901be06f205ec3550a6a14e429b86f502521bfa05dc03106aa0a94378403181a2006605e80ed0dca1c0401880fd01761d4407b800d0032043c0fc8499092e0cb40a0875904361cf40bb86d10be21a9c39840fd817a1c0407686e5006200bc3ab80fd0ea2086c39e82db068103f601780ed006215d409540ed883a00c205ec031083a0cb4017857507120fe4086832d0d5a03b410d80fd002e004c05e802f067a126c2ba84910aa6003400c826d022608e40d28111090e1b62076c32d043605140178575001a126424d8019002e125c24880b3025605640b380cf04da054c08980ed0bce0d1c28d830f034a07d408882150e51059e2f686ae82b3126c2488553049616d4357412b87120fe4196810d81760cf41aa800d0032043412083ea819f0c34066c32d068d031e37c81830df502ee231824a81470d4c20383e8806300bc38d80bb0e4200c42ef80a2806302ec3908031014706bc38f403183f21c6c01880c701761c8400c800d0026005c05181db005e1054228847b0cfe17fc15d870f0193179c197834a818f0ee41db86cd01d21c4a05dc02f0032003400980170146076c2af80310e3610540fc85dd01761c7c228858b018e1c34190811704ea0ee407486cc818f07e438d80a3005e00640068013002e076c2af85dd01761c7c20a80bf0e1e0b542c786ec817f0cac19e40bb80320034009801703b617b40b1871503720f2438640a381361bb438d802f013e1c842ee8031082a1c7c2c58043061a1c3c2c7826105ba1c6413d82530e11026e2f684fc80631b54159871a805f00bc051803103ee1d62018c02f00621c6c04b80a30bde00bc051835501361d44134802f0b8200c438d80a303f2126400b84970026013439880c30a3602a428381390936006424b80130e7a09b40df409b8146026c2ce83d50092084204dc02f056d00c6018802f083a1b9406486d0806300bc05181f90932125c0a2841d065a07dc17580b30dca1d6439e87310a36141c1908bad068e0b4c1868736805f028c05d802f05da107413e86ea805f028c017809b017602fc0fc8031010f175c0764031819e15840668087076a113c2368031082e046c23d81170cf610b424483650be2031a018c0cd010e00c42098365076a113c236847b022e19ec33f842d0a82060c1f980a102320e6c0b383430dad00c60958031066104ae36b80e90e59033e043821b0be21caa066c31d010e0ed422785f10d5a040436b80a1082e11ec33d85410306031e269872c810f0ed42278507014e162c063822d094a0c7419086ad01420e3c043867b052208ac21184170256040436d40c7876a113c1f783f108f6189429f40bf83f202fc10d85f10e760bb4397874d0a0e0c842b080cd018e172c36186c509060bd423d83ed082e0e8c36f80a1073503362eb85db0d5e1d2a05fc4d3017d031e225842908a2092c16540bb805e028c0fc84d3017e031c06680cf01761c84283804d0e19033e0fc80a3005e134c05f80c7019e04e62f78329069d033e0b780bb0e0e134c0b786f90df6104c1b2816f08da034c16b80cf0cf615040c1815905460ad42b08281085a1222066c4d3017603340b787070df2034c0b782d7019e19ec2a082b5071e062c0ad84310b91033e20986b50f861d2a066c4d30e2a1c4c3908371089e095433285410bf619ec3f285db03b20d6c0e886ed029a0e0a063c499092e07dc026851a8137026c13d40bb8aca178c1c540a7889e0dc43d984730b8a19ec1f7847a8137107404d817d050d026e05d841d054d00be051809b005e029c05dc0cf0d99029e017801700260ba4153409b82ea05f40bd86d3083a1bb2026c5ef009900be01780a7013610dc092842706aa006419481bb08de0c542c3834e814f03340c2802f0dda02ec053835506b2))))) (q (q (q (ReplayFast.packedGroup 6 0xa444bd82c5087e0d1c4af847d06060eec0f987c2815305bc042c0d300ca10740598065010a0acc0c04085947a10744bc813f015228ec04284c5018102a620e8979061a10fc14a80d7098a286c51d89f304ea28fc08e83610d821b141c08199073205744d580a10152019c51983c301c901de03b80e48183198c51e40b7878602da02fc05f020d02ce217817b0541024e22184450369023e19280c080cb034c03288fb11fe023c2ed85df039a2402047c065006a119c3f088fb011e0534480821b11b615841968145006a04240be86ad085e02cc05a88bd037223da047c26500cb0194047885f01a6024c0fb81da811f05e413d832d093e0196032808f03da217c01a810902ce086c0b1883a82cf06f4047c06502ce023a0bbc5610371023e12b827a80cb00d4084846704ba0194047885f03aa20ea047c08f02f228f2047c08f0016019412e832d028a00d4233814d02ee10bc0598179140e286c4f98a3f01ea0e9c1908a3b0bde2da20eac14d10ca058e2b08163103e06e442a817b005e10ba0b1c1450166003a0a6c5e703a9023e18680cd04b9019610d825c806b0dec032808f029a23ec20e8979098200d40024133865a12aa047c37b00ca23ec0a6841d12f2058c51e808f140e021451d813303ee013450d8a3f13e6158425086c10702135423489aa810b28f4503830508be10744bc857503f6123c0428a1b05aa09344f9831f175e0cbc51f821f025909361958229175e0c8c51f4085860a117c20e8979013e28fc2ae812d0d621adc15a85ff069227cc0b6842f058a289405e8084811f058c51e841d12f204fc3a8830d020602fc10b843f04ea28fc50d862b023a1b140b68199085e05741e3808e810b26ac04281de829b0dec032885f11f6053410d832d14360a9c0058a0701ea0acc14181f7049a28fc51e830516c20c84151428386f601940b3828285670c3c4e842a7819e0532151c17713e617c4217414d86f601940a64283947a23ec503830505050a860b68978850728ec47d885f0016123c0fd8a0701ea2d8a0a6c85f04f623ea047c0a1011d00d604a803503e1023e07180e5011e129a01ac0350549024e43185db10c90196049814d0212019411c88ac80cb22f420e8163110223fc03283290266027c47e890106921afc138843f068e23341818539012d019645e88db00ca07a6262890080cb1074440831f023a058c47f86ff08d60a0c2b084a10d8217fc1c08175085e0f1c11688fd082a0aec1cc88cd1132040c154806700ca023c07281e90142089c02e838d11ee0d94472422d83020c3c45641eb854a197404c41bb8a0a07aa0a6c109012605340b7841d06520e7c496411f824a06ec08f413382c604ca0a6c41d052605340b784c512fd05360a6841d02de255420e897b082a058c4be81f9054224ec195833d04590a860bd842f083a058c4be897b082a0c8431586c10bfe0aec116830d125a05fc152843901310a561868180852710740b78181061e24b20a6c41d029a058c0b7829192fa177c4bd414d883a07dc0a6816f12fd053620e85db02c605bc4be40938126053410d8264850f17ac27e42838bb6058c47f414d8126086c12b4093829a024a0acc08f0a9505360ac814c84ab018c0554159861a05cc0bc80cd1101053618687e1019a095a049c109029a056437f826502fa0cb42178093015507360fb88fc8127024c1e381f10c1e0184280801c82b305e40a6c00b02b204240e687e1105e1b8c431883b04aa21940fb848f10c214e416a8b5f04ae05ec0a6842f168e024c35942558ac2114c371825702f60514196842f015602cc017881f00c62154252884482b3059c0ac424d86220cb42c884650bd609341bb415984aa095c0ac425584aa1f820b4c30f02d1076e43085df10c507360ed8283050e175c0e6886502f22402143c5db11fe05e4431428383b6175c357424d8a8a0a5a0edc1db098a09020f6c1af10c9076e2ed81630ce504264778a2d02de25a420e810883ab165c0a28477068a18640ed82f8821305e44264019821200620e9c3bb0fb5073e0b7894e838b05ac44d41c386b20932001c1d3039e000c0e28b9d03862e3a0e2c1c503d9074e5be8b7303aa072458c800316dd073e0e98b2d039e2c920e9c1d30969007600e804a84fb05e40b9887284f705ac4bc4277896e27344e483bb138509361ab824d001909d64f98325147d09ae1e6844884cb1f84440817311f5097612b897902d6217a12bc17904ab05bc3fc406b82de249a025c04b00d509063d7816f048109361e183aa835b132c0d683bf0765092e0b5886a848305cc3f4403d833a00f415040a582de0292116c94b02de281a044c08912a508564a4816f140108462f5834e81fb0cd407e4205821604d20a4c58b0292066a0f2c415041102e605c878d03ca247205cc0b902da05bc3d640b98eea05d444d4047808e02e44c841f985aa163a0fac0f9079507960ba817b10e5065e2cb819682c3179c296851102c1076e1fd83da821b0d1408641d988c20dca0e5c1cb0d0a102c2088866837b06f43fc41d18a720b7c14941bf85aa2ea20d8c1bf0ff5007600e86ce834b06c40d241c782d606fe0b7816d0ed506f60b7885e836305ac0b78830834b1fbc0bc894c834305dc3cf418b82f61e820c3c16d0f7d02960bd879280270d5c00680a50026144c1d74185830e) (ReplayFast.packedGroup 6 0x2162053c8250396208a031c81d108220e405584a50b1620d403180a6839710540fc40b788a6003c0e580b703e9083e29c8148841317c406788330db2114c40d821b104e1584196802f015620b40bb84a51056018c41441bd97aa06f2053c81d107220dc28380a6816f0f5405b407d861a002a027c04f00f9080e186823684030c3415741fd861a0ac20fdc30d055907ce18682aa835b17a40d6403d861a00f20c4c30d0311052e172825e826304c40a541ed9206037c4c04051877621f2018c05100621f4a0f3c98912ba07b42af81e683e307c40b781750f1507c6444817b0f49067e0cf887702ea1de20f6c967076e25da0bec1ed02f205f43c541ed8fd205ec3b841e984561f944298063109505664ab816b1079038e0ac80e28297221c0ba8788805b00b40be81790ee504560a581150fcd052e0bc814a82e30f0c0b841dd89b621d20dcc5350a6e06e2098c16f0261062e0b7818a837306e400741db82fa22ba0a6c55f029907664a8806112a505262ec814880c3176403041c391a6070c48441cd90f20b5443d41c385aa23820d8c32305aa088a0d0c325044502ce1ab83590165067e0bd816f0f21057e5ea81d9087104ae230812a81871dc43b785db0ed501f603e815f018506762ee898a831f063c481890b0bb624220c7c4010d3d061e1be889481ef03dc0d8418588b208c433882470b2a1adc0aa8433049105c61138192821f2624329898681ef05ac0d040a9833e02a40ce40d582da1f2a05ec591065a1a741c4829707f215240b240b78a7a195c43640198fde194c3ff400b801605ac00c8139003202f440989bd13ae002c4df816d0f6a035407f80b7009a26da05bc5610646047409f845f09421afc36086c5031e09c41c0819903b611a40ae80f7016e097a05ec019007f0c3c0c04019801600644eb881313a626f405e832901b60b144e28419007e077c2108347001e0c4432980fe807f106412f82cd007d02f64e989bd137e0c8c0e1803f81a603fa00cc00b0032003c0ea80bd007e219c5048a4302fe289c206865301a6290201fc30f068e0c7408780d3141a00fc505410f8cce053429d8a210292034c50f40bd817a037e0b687c8817b199c0c3814d012705b43e040198016043c0ea81ed012608e40b6813f046a00645058737141227ec3df8361023a05fc36086c513fe17fc0cc828f02ba26740508170803308d40b6813f0032290450e89f50f92117c08e856109421afc36086c5031e09c41c0819903b611a40ae80f7028602de05081550106037a00cc23503861f2c50f82d50031014e14280bc80331d5c210830f079a0d44029801903de023410685290551014e57789f7143e26bc0298110812707b41878043012502d60b687cc812728345218a450a72117c21084711442199c08e816d0f9a05fc515841904121a8c35284930bf209c42d7842d09120d9451c80b5012602da05aca2105aa27e40c280b4821f21ac4188867021e034c434410f861e08ec0e140f784fe0a2c15f40cb812a098a01fc537029208e4191834c8017032c07b810f129a26f450681e9063627ec0e6800b025e2eac01f82db141107364fd85eb14120b6c18d832d05321aac5d2410f819603dc0e6892f0636010c18d895705a6043a0e6c21b019603dc0e689bf05a60c44087c5ed1755002e097800a81ef03dc4a680cd061e26f207bc0f7019604cc087892e83771b041c081e2821f07544ab82d3061e17bc5d540f7819603dc4c18985074e260207bc0f701d603fa07bc0f7074e03ac4e940f781d6275a005c00f001603dc5b240eb861e0332065c1bb03ba043c07585eb0195043e41888130bd60c6c074810e83bb06ec0ee841d125e26140f8831b008507c64c0855d129a255c0a6800f03db164423184a883d30ccc22a41dd83761fec40981cd863603320ddc1bb01d6204a0ddc2390399069e0d381ba83b7117c09641cd839a07561878042839b0c3c0e6841d129a260c4c2893d12ae117c190862b0d7e09c40968539030226020e6c86b107a21a441887fb1042158422f832d0642156c5d986bf04e204b429c85ef10cd070e29c8148821f043c007414988be05220a6c2d5029900660338137003218d2058c3c3055202c40c941858c6a03440798184816b26c41cc8a20801b003405a81c2837b0d7c10741b988c20f420dac09503e1064e13980e480c3103c29b806082cf096c34b4101863a04020b1c92303be25720a6c45901f210aa053c3b5014d0426084848a827b103c10040358b2e00d209dc29f040503b61e080ec821315d423f410782f221b2078c1210c790046008839481c3141c09e880c8183006c08280f081670eac00640a980820f72042cad900a62dfa032c12300b604ea02ac40901c20152030c57f079500d61a281450601004e1ac8012800f001c0c9806103b9003e032800f006a1074440403581a6003c042800f045a003c03288fb11fe00d408488fd0bbe0a2447283bb0f8619ec33e82b504e202a446d84a103d102a600788fb0bbe00d4084845b0652027c21f834712022334181858b03f90216217817511f5003e069808500ca0a4c042800f00ca107405480b312aa02144bd8415052225f401a81090512257c1dd87c30cf619fc15a85ff0576252c18684c5068e08644bf40b380ca02a404280350212117404f800f083a25f44bf858b0652)) (q (ReplayFast.packedGroup 6 0xd442eb80b902fa060c00c80de83071e1c0ba890282fb05a400c816d02cb1f343e087bb02ca1f2a0b4c05d026205d43c5877d0ef2059616c810882c3260400c888482b7260c00c888682ab261400c888882a708cc0fd414582b60a3a09ac4170836240a099c17b130904b650485d9141904961fa886a8237223c44d889d112a08744494113865a00aa086c087131103de07b80fc818f046c2b080c681fb01b400540e784962612063c2c1034e1712053c11d06460e142504093930a17644c0408786c60c84146862a80a7002c049800b00a605fc0b680b680bb029c44d404782de021a016c18f008e00b4442888910ee221c43c887b082a0172023c04701cd00b607e810d121200b40bf81eb018d043608688c1117222dc087c41503610436192810911be03944634109823a06ec25040fd91c6235448688c5121614e420a8399050a16da07cc869060a20c207bca45060a283203bc7cf10ee21ec1b1832107021b041b0407582e601d403b8349051a0e62076c0c31339039e450889d113e223c072c4150445014e00580e51482287c4fb8a0b1452199c02940e5860a022450489e313fe162c1928419028d031e072888510f2221c43e887f0d26031a072c0e511a62384484868f118623ac029c05308d10396071858b01ca237c45c88c7082a0682072c2810ac21b042ff8381057a230414788ba81c7238c46a890b11da23d42af80c787760942053c0a71205030e182800a816f1efc18287ca814f220c45f8905014e241c1c086c1069102ce20a81f1026205ec0b7858f0f2500b6016841503e2067c098822306420c9443d40ab860a2822053c8dd11060e6445f402d90f205d43bd402b805600b2041c0830fd621ca049c94d060a260a048c305034900ae01581c702a61f8a041c51f04fa0712040c08101262372040c16f030500b601680f7110501de41e816f0fb101d6410816f0fa90176190822280b7017420a817300b5017648388dd0fc6241420d81b080b71fa43ec81b10fcd00c608584210aa200c426c804d83fa0134100405581660242026c29d096100ee1dd82fe80530cd42cb839701fa15c423a8125058a077c014851900a900be362802185ea00da00dc94712ce0b3448b401982f600bc00c801b001e05bc00887930f4200840a6879503aa1e3a017c16f03ee006400d800f00221e4c3d2802f0f46137400c8011001e006c3c981f70f4a00bc3d183110b2217bc14d879901f21b3401d85c7050e1e5c0d686490f2a03b43c881770f3500be20585db0ca500660b7802f01a6006400884c5010d00be00c8181061e001200cc16f0036003c205801108a600bc06981090032013402d805d01f2194c1828261079610cc3388bc3048e1654352867d0d6e055423d807501060ec427a837f0552039c03b814d03c2245203bc98912d60584133405d8022034c00c805b009a251402e84c512a50176008894f08a617040348447063a0b641a38913060618d407981d88033034c205801108a6027c194805d01f20f2c00c8bc30d4a19f41a3847b06060ec40878077131606140f080830552248a03bc45301f21574063405d80220754493405b814e261a026c01102f2020434d403d80220692017c01b001e102c00881f70bde034c09c801903020c3c26a803d0006244c491865312410066205801102f2006412040218f42177c2ee87a3035e1e9200dc30d042e05bc007829500360c3400887a10f4a02dc18c87a280370a54186806d02de0c3410b830d01ae034c186800f0022114c026802100be040c21f8347063a006c4c5895d0a6e157c017863501e6031a017c01112ba157c4a1892305b206a432d80f3026a0094017401b88160044229855d00d2250438f805b0036023403b806700b902361d883c305c2141c4ba405d8e3e25044ad892105b206a4046405b8e3e016c02e813512ca03cc25285c712ea0c2c4b6408d836e006c5c38151168a023407f4021809a003c008833d063a00840bc880100d314dc055404d861a003c205801108a6262438e8987127e162c026805f020610fc1a38959063a158408b83b100d2016c02e80e512c6089c252897280d30ec438e801b00ee01a44b184a5077625cc4b5822701c502de29b8347063a02ae103814f0291029e4a8814d12b5021e1fe85df033902063f7814d0fe100860088020809b00442f0403b802205e43af403787761f0a018c10b0aa209a401d8bd503f9004620e8010805f053c5c3401182f200441148036802300c42eb832d005e033c01b8597045e1a442e9856b0a260044136803502d2043201bc037065a00c422a8004806f00c4017808680630f940bd821b00620cb40a280370622164417e802f019e11dc3b2876d0ece0534007846304d6013418b8760809b12a40404037805e05f410d8037006200bc089802f02f61db40e5876680630cb41088031005e044a018c17b006e00bc3b8821b0ece0c1419685ef00620c84026876280632ecc1878030810f05ec0614037805e033c01b402f87ca021c017406387c61aea017c1790be2082401780d308a6003410d832d00c621c4421885d015604cc4378415057606340f4406387120fe434e832d019e00bc0698453026619ac03180a7064207d42838177094a172c35f8bc304e202dc096885104aa2122096c305025a14d429c816508c2213a0fac85b0396) (ReplayFast.packedGroup 6 0x5fc010816f129e254c2778949128e1054009402191a2232446a88cb082a1574009c58b03fd001e006800100ce0bcc26a81b50c6a034c23a83e50452179c009809f0b2e089410b85cf09a2001c17383d305de123c1f083df020a019417d807b00fd006e00080d3061e085c006806700da10740ea8239036a18d400d8021003204140b7871f1282262c4ad896d01620212010c00101a60c3c10b806709aa01b40ea8239036a18d4079890911862384382890d11e601cc0bb800f11f20414058401b8002034c1878217001a019c26a8347063a075411c800709a201b420e817f036a070400d80c100320c1421080d10046008410783e6804318ac0e586c512c600844b5402380ca058c3908989007214e40df401b82de1144000800d00ce13540bf8635036a07542688481061e085c1a3831d00da03cc09781c1018a006c2c5802b001e1084316811901020a0401786c100ae0e045cc8b29174e0b0c12c804500460164319408191be235c46c84150d2607fa017c58b05aa0a04474802f11e1015e2c58281014e1b0436282790bfe0bd40f2805391d200dc478401b9216238c16a80e2801b00fc11c800d0036014c02b80d310d205ac03ec30f019a260a02bc05302c2006c0068057065a01f202bc00b016e024a029c1610036003400080d300fa015c5208757141629144d782dd0aba02bc51e80f10652034c029830f00d9015e00d8161001a01f41948056802b00541e180ad0325015e00d8161001a01f4196801b02c20034069830f00da03b402b805280370754069800d0022006c08a801b001a0c3c10b801102de01b404083e70ffa24fc086891e810305bc18782170022069420a80110f62163c3ae401b8002034c006830f002200640bf8421068e01b403281b70036109400080d3061e07ac0088081011305bc4a840818002034c18782170d1e105418e8453002205bc4ad898b124225b44b2894105aa06a402dc3bb011a2e2a00dc001001a00642108065036e0c3c008801b07ce041c0e78011060a05bc0a180810221006e000800d061e085c1a3831d00da05fc0f580110036016c0b780811225016e20a80110112162c0a3401b882a0c742298011060a14e40b7814900362574491896f05a200ee2af803a801b08e400680d3120a226c4678903117e0b7402d809f120e02d4111832501d6220a05ac9030002106c20c87e302fe239a02dc00d119e034c46e805b02c2017202dc0d3120a0f94483818f018d00360ea8161001a0c3c06680d3068e0c7406081ab061e0334069802d80b61a6a006c30f008600b40008347063a085c06980b5001e0304090800d0c790306443887901ca222205ac043068e0cb405a40b98786064a016c157042e034c01681c3017222744478891021e228205cc0b9118e0b7446f40b5881600041a3831d06a2175c10b81eb02fe034c08d802d038602d405c88c701aa237a05cc2d105b2234205ac8d505a2238a048c13f0571015606e80d900a9002e048800a800303ec00040a5825a282a042c17712e9020604082dd05a22562040c94505b2253a02bc08514120b4450e40018002044c1cf40018002107409880b9120900e6122848f027600e42cd81ef018100ae01582070ac2237a015c02b0ab6081c35f88d111d22f0c29e80568057115c47188d512160b5429e823c800300fc05280cf0056037c18e80a502c200040c8830d0102134409e81550216080c0f9853505e2082c27a845f016a02740f640b5816a26120aac18901e6003c0aa820703d9055605a8154827b0004186831d03220064085820303e614d4178820b09ea117c0f8809d0315037e19e80a4816f05ac09240a583aa0c3c0b0808106a20d1c2eb832d014a02dc00540a5861e0d1c1968161010202940b7817b03e2062c0e5879481030204186818103aa04f4040830d01bd04f60b0818f0102000420e84d7027a220c483890311ba239c250855d08321b042ff85790a6a14dc101810b001d04f600084d7083a114419e831d03e2162c09e8175110a21f420a855d092904f62c584510ee61df43c386810efe128420a86c1022e17fc1dd8781026b06e42bc40c7920614e42c582d5061e107419687e3026a17cc11186a30642124c15a88bf02ce031a040c0eb007e07540b08001010204ce46e8883120e240c46781b10832135c4734081861e05840f88405068e0c74072808102ea04ca072c885039a0392099c773021e1e1a07cc0f901f902ae05580fc820f05bc49f407d80fa0d1a043c10702de262449f80870ff90006187800101bf044c1a340b7860a1b1c05b4001807e000206ac2dd044501f61a783030bae01f205cc0d5130502ce181807c810b0b7411f400183aa107405c830f047210740b080df02b60c3c11c841d027a10840b080df02ca00040b6879480030c3c11c841d02c2037c00081311305000611c841d02c20c3c1a3831d06a2175c09e842101be059409982d906c21b041c080b302f624f402981a9049e000404240b385b21e7c3c880b303c60464121413382661e920b2c8770ee621ec12782d903522b6c04240df81720d442eb80df02ca05a20b6c17b12ad05960b6816f02c90586187821682b722140c5898081bf060c0b780de827b075420e817d02c205f4007841d061e0d1c18e832f02aa056c05c813d05b221ec00c895682fb107411c830f042e))) (q (q (ReplayFast.packedGroup 6 0x24d4025832f0842179c0cb8221099e04ac2898276802f05bc0064015802a0032004c00d0012274c00ac0110d0d002606780090095004e00680110095002621f800d001226fc00884a28013002418c80fe8013004c007800d083a042c210830d000a002412f804d0a6a005420a816f0b6e1a8c15a833d042e0c741b08934802b002412f82d9061a085c20e892f000a275c05f810906b90026006810b0c6a10740058008802700341ea8019083a24bc00980c913ad004e1918068801b005443a81a3002e22d4006801510ea075c0094017802a0f9443a40158066004c00a81010036005a00ac01510ea004c00d88a704520c7c451401b800e22ba00ac1010027004c45885ef115e001c45380d301fe00142558351061a22940fb832b065a22d4451887509421584360838108d2135412f4013915e001c45380d301fe001400984c5116a0d8436085ff002a06cc3e94015800a22bc00388a7082a034c07f82bb114a157c09a4013915622bc00388a70abe105406980ff000a005426b88a9077600dc009867f116a17fc2f382bb0092229200ac8ab0aea22bc00388a7001a034c07f8451000a097c16c8015051200ec4544015801a22bc003801c80271144109400d8eee076c3e988af02ea107443a40078136000407f809f087e000410d804b065200040068019116a004c0078451023e0d1c458830300c2001c0a540138436003400c800103b9003621f80130436000400682530095003610d800103ba086c00640138436010c00980010272027c12f8303000e012c00082c502de24d449589271262104c1664013800204e404f825f0606002c003c8a51162001c45a400d8002002e0bd806e800f14e416e82c88003001c14a823903aa004c00580d3000e0c34075898300da002c0698013120a007c00080d30016004c50f89f71482001c03c817f001a28a40a289ae80270754003830d030208e4009812f01d6001c1868217002a002c1a3806d063a039c34d858b025e066c36085ff03660562009c0eb000e0c3410b80150016006c2c580130ff620f40928867104219ac14086c100f20d1c2ff83810732020c0c884d7108e149420c85790a6a054a009c58b01d6001c186800100f2017c0bf8103001a0d1c036831d0026008c010862b13021d544fa8a27145e1b1409f811d01c206640ae8a35014202e2010c19b0d821b142ff8381033200844d08997123a1c8c4d1809101c2028405c89a480471cf44f38a15142e03840b88a1880430a3c4b0839913d9006e0758007061a000410b8985144227e4521886b00f205fc006806d145605144d8401583aa03ac003830d0302002c481888311ba001c186800101a6085c483818f064618ac36085ff002a239c147889b03661f8c03c80bf00190056003830d042e002c069823909ae0172005c0eb000e0c340c08007061a034c10b8015000e0c3410b800b01a6075411c81150002034c003830d068e0c7403c800b02fe0034009801b0032114c102802502de24844c3898b12b625044b2896d05b206a420a868f00b5006e44f888712122384461814511d5002e0ea800a802b011c0c7400b800e002c11c830d0002085c228834700da0c74120858b002a05bc00d819109ae02640bc869b0fe61fd4335841503fd006e00580d3000e08e4186821700da0d1c18e8241002a05bc00d8959010e247a00dc41506c205e404186c10fe217fc2b640158b161144003830d00021a6c20a855d002a045c04181910132135c00d817300a221fa00dc1d30fb9005603a80768017001c1868001042e01e402f80bf02fe040c19e806d063a0034005858b0026006c00c816f0216090c1028123004a01540de81290a6a008438e896b127e129c21a801512e500862c58451082a15740a4809d022e05440a78b3d167e2d0c5a081c906fa246200dc58b000e000419e831d061a01b40bf805f08a202042b0862b0d821b142ff82f500a6105408b801b001e090c102812300aa06f409485350b6e225401b8892803718ac36085ff0d7e2f0c29b809d07b216dc0c34013861a025404c83c7054a1404065815f087208340278242801b0644033808b004d002e0008007061a01b40bf8451001600640b7820512461c84253801503cd002e450888911c6242c462814511d9001e07581d5007e001c009801b119e0c3c07e894d13f6283419185610002034c505858b0e6e003450480a50016053c033817f01ae081c0da89ff13c6281c10a8127026e02c450240078026006c46780070349006e00980d3003601f40ea80130036034c0108905143e00fc08e80130002034c52285610eae0034520816b05aa21a4033817f047206d4514830f13ee28c420c806d032a023c51e8a37026e02c2010c01301a6006c4828007003d006e075803f01a6004c18782170042006c01183a70155008e009830f042e00340ea8132804303dc483401b8036004c3f1801301a60c3c10b80f88037003426a800700260c3c0ea806d018604ca009c01b002600f400d80130fae05cc07588788037004c069830f019a045418781810026006c1878217019a090411d869b060a083a00dc30f019a085c009801b0f9e2224442841705be08ec111401b83aa0c3c10b80d3019a00b4009c0d300361074009808911a5004e00080d3000e003403384d5061e0d1c18e841d03aa006c03181b5064e) (ReplayFast.packedGroup 3 0x5626a8008801f03fc00e800c801300340028009002a034c07f801b0012003400a800513a626f400b800f029a027c4df4017802a005c006800902d6204c2cb83cd0842007c4df802901b5007e19c815706ba0c7c4de89d305aa179c19780051761005e00b8015125e005410d89be802f00544e9801701fe00340048015003e26f42af892f06760c14002841d0d5a028c409807101ea02ec01a86a504b617e40e8401f81fe0076002801b818626f200bc0150012003400289d3137a24bc0a68141001e02cc231841d01790056004800d0022005400b892701a60034003801112520b542af870b082a006407f81f904a2)) (q (ReplayFast.packedGroup 2 0xc020841f00160054032825f036e0b440d48b8705ce03ba00dc4ab0011005e00680090032004400b4003801207dc001400f801e12140044003801200340018019000a02cc0c04003801216ec001800f0062033c0254003801200340088003002f00c402540038012001c20f8005002a097c05485ef0005) (q (ReplayFast.packedGroup 1 0x1400680b304de003a001c00d02de0034004801901d203fc0fb8011002e006c195806b060a24d418e80071252001431586bf04e2025c29a89250026) (ReplayFast.packedGroup 0 0x2000c00289bd052a0022002c003098a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18194 : (runProg 6 (evenMask 217) (s18194,get4 s18194 0) p18194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h81 h88 h92 h93 h96 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s18194 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4936,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1138,(R Z5627 u112 112),Z1138,Z1138⟩,(R u107 Z2237 107),Z3373⟩,⟨⟨(R u65 Z239 65),(R Z5067 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1318,Z6116,Z1318,Z1318⟩,(R u49 Z2492 49),Z3761⟩,⟨⟨Z485,(R Z5182 u78 78),Z485,Z485⟩,⟨(R u93 Z1518 93),Z6600,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u120 Z2776 120),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5304 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,(R Z7506 u88 88),Z1962,Z1962⟩,(R Z3077 u52 52),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4974 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1156,(R Z5701 u112 112),Z1156,Z1156⟩,(R u107 Z2272 107),Z3496⟩,⟨⟨Z300,(R Z5087 u78 78),Z300,Z300⟩,⟨Z1343,Z6228,Z1343,Z1343⟩,(R u49 Z2527 49),Z3854⟩,⟨⟨(R u107 Z545 107),Z5206,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1590,(R (R Z6819 u88 88) u92 92),Z1590,Z1590⟩,(R u120 (R u116 Z2871 116) 120),Z4252⟩,⟨⟨(R Z932 u81 81),(R Z5385 u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z2020,(R Z7685 u88 88),Z2020,Z2020⟩,Z3169,Z4781⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5000,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1190,(R Z5866 u112 112),Z1190,Z1190⟩,(R u109 Z2321 109),Z3575⟩,⟨⟨Z351,(R Z5112 u78 78),Z351,Z351⟩,⟨Z1384,Z6368,Z1384,Z1384⟩,(R u116 (R u113 Z2602 113) 116),Z3883⟩,⟨⟨(R u109 Z657 109),Z5233,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1611 93),(R Z6907 u92 92),(R u93 Z1611 93),(R u93 Z1611 93)⟩,Z2971,Z4596⟩,⟨⟨Z989,(R Z5473 u22 22),Z989,Z989⟩,(R u120 Z2081 120),Z3211,(R Z4844 u112 112)⟩⟩,⟨⟨⟨Z179,Z5044,Z179,Z179⟩,⟨Z1278,Z6024,Z1278,Z1278⟩,(R u109 Z2360 109),Z3672⟩,⟨⟨(R Z402 u88 88),(R Z5136 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1433,(R Z6466 u88 88),Z1433,Z1433⟩,(R u49 Z2688 49),Z4096⟩,⟨⟨(R Z772 u80 80),(R Z5280 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1781,Z7257,Z1781,Z1781⟩,(R u43 Z3018 43),(R Z4736 u22 22)⟩,⟨⟨(R (R Z1063 u22 22) u29 29),Z5513,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,Z2200,(R u96 Z3294 96),(R Z4915 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4947 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),(R Z5644 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u107 Z2241 107),Z3415⟩,⟨⟨(R Z271 u22 22),(R Z5072 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1322,Z6136,Z1322,Z1322⟩,(R u49 Z2499 49),Z3811⟩,⟨⟨Z500,(R Z5190 u78 78),Z500,Z500⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),Z6696,(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,(R Z2809 u56 56),Z4192⟩,⟨⟨(R Z904 u22 22),Z5311,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1986,(R Z7523 u92 92),Z1986,Z1986⟩,(R Z3101 u92 92),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4982,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,(R Z5809 u112 112),Z1161,Z1161⟩,(R u45 Z2300 45),Z3517⟩,⟨⟨Z320,(R (R Z5093 u22 22) u78 78),Z320,Z320⟩,⟨Z1353,(R Z6312 u92 92),Z1353,Z1353⟩,(R u49 Z2531 49),Z3861⟩,⟨⟨(R u107 Z556 107),(R Z5210 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R Z6839 u92 92),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,(R u120 Z2880 120),Z4372⟩,⟨⟨Z941,Z5402,Z941,Z941⟩,⟨Z2043,(R Z7739 u92 92),Z2043,Z2043⟩,Z3178,Z4791⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5027,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,Z5956,Z1194,Z1194⟩,(R u109 Z2328 109),Z3583⟩,⟨⟨(R u16 Z355 16),(R Z5118 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1408 u92 92),Z6396,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2617 113),Z3976⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5239,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R (R Z1673 u88 88) u92 92) 96),Z7092,(R u96 (R (R Z1673 u88 88) u92 92) 96),(R u96 (R (R Z1673 u88 88) u92 92) 96)⟩,Z2978,Z4624⟩,⟨⟨Z994,(R Z5481 u22 22),Z994,Z994⟩,(R u120 Z2094 120),Z3235,(R Z4895 u112 112)⟩⟩,⟨⟨⟨Z185,(R Z5049 u112 112),Z185,Z185⟩,⟨(R u93 Z1292 93),Z6044,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2382,Z3707⟩,⟨⟨Z406,(R Z5162 u78 78),Z406,Z406⟩,⟨(R u93 Z1495 93),(R Z6484 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2713 113),Z4116⟩,⟨⟨Z776,Z5286,Z776,Z776⟩,⟨Z1833,Z7271,Z1833,Z1833⟩,(R u107 Z3035 107),Z4745⟩,⟨⟨(R Z1068 u29 29),Z5530,(R Z1068 u29 29),(R Z1068 u29 29)⟩,Z2204,(R u120 Z3301 120),(R Z4920 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4954 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5651,Z1148,Z1148⟩,(R u43 Z2246 43),Z3463⟩,⟨⟨Z285,(R Z5076 u78 78),Z285,Z285⟩,⟨Z1327,Z6160,Z1327,Z1327⟩,(R u113 Z2509 113),Z3817⟩,⟨⟨(R Z508 u78 78),Z5194,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 (R u93 Z1549 93) 96),Z6742,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,(R u120 Z2818 120),Z4208⟩,⟨⟨Z920,Z5328,Z920,Z920⟩,⟨Z1991,Z7545,Z1991,Z1991⟩,(R u109 (R u93 Z3141 93) 109),Z4770⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4986 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1166,(R Z5830 u112 112),Z1166,Z1166⟩,(R u45 Z2309 45),Z3546⟩,⟨⟨Z333,(R (R Z5099 u22 22) u78 78),Z333,Z333⟩,⟨(R Z1359 u92 92),Z6328,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u116 (R u113 Z2552 113) 116),Z3873⟩,⟨⟨(R u16 Z577 16),(R Z5219 u22 22),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u96 Z1603 96),Z6857,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2928 113),(R Z4404 u112 112)⟩,⟨⟨Z967,(R Z5411 u112 112),Z967,Z967⟩,⟨Z2049,(R Z7747 u92 92),Z2049,Z2049⟩,Z3183,(R Z4801 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5034,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1222 u22 22) u32 32),Z5980,(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,(R u45 Z2332 45),Z3601⟩,⟨⟨Z363,(R Z5124 u78 78),Z363,Z363⟩,⟨Z1415,Z6424,Z1415,Z1415⟩,(R u120 (R u116 Z2667 116) 120),(R Z4032 u112 112)⟩,⟨⟨(R u16 Z685 16),Z5245,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),Z7191,(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96)⟩,Z2988,(R Z4676 u112 112)⟩,⟨⟨Z1001,(R (R Z5494 u22 22) u112 112),Z1001,Z1001⟩,(R u109 (R u107 Z2140 107) 109),Z3260,(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5056,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1308,(R Z6064 u92 92),Z1308,Z1308⟩,(R u45 (R u43 Z2395 43) 45),Z3715⟩,⟨⟨Z455,(R Z5169 u78 78),Z455,Z455⟩,⟨(R u93 Z1503 93),(R Z6540 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2720 113),(R (R Z4132 u22 22) u78 78)⟩,⟨⟨(R u16 Z782 16),(R Z5293 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u45 Z1892 45),(R Z7428 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3044 107),Z4750⟩,⟨⟨(R u93 Z1077 93),(R Z5567 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u43 Z2222 43),Z3318,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4965 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,(R Z5688 u112 112),Z1152,Z1152⟩,(R u43 Z2250 43),Z3489⟩,⟨⟨(R Z295 u78 78),(R Z5082 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1339,Z6184,Z1339,Z1339⟩,(R u113 Z2516 113),Z3830⟩,⟨⟨Z512,Z5200,Z512,Z512⟩,⟨(R u96 Z1558 96),Z6792,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2833,Z4232⟩,⟨⟨Z926,Z5338,Z926,Z926⟩,⟨Z2006,(R (R Z7643 u88 88) u92 92),Z2006,Z2006⟩,(R u109 (R u93 Z3150 93) 109),Z4776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4995,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,(R Z5846 u112 112),Z1186,Z1186⟩,(R u109 Z2315 109),Z3557⟩,⟨⟨Z347,(R Z5103 u78 78),Z347,Z347⟩,⟨Z1364,Z6348,Z1364,Z1364⟩,(R u113 Z2556 113),Z3878⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5228,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u96 Z1607 96),Z6872,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2959,Z4464⟩,⟨⟨(R Z984 u81 81),(R Z5429 u22 22),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2058,Z3205,Z4819⟩⟩,⟨⟨⟨Z162,Z5039,Z162,Z162⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),Z6006,(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,(R u45 Z2336 45),Z3620⟩,⟨⟨Z380,(R Z5130 u78 78),Z380,Z380⟩,⟨Z1422,(R (R Z6454 u88 88) u92 92),Z1422,Z1422⟩,(R u116 Z2674 116),Z4072⟩,⟨⟨(R u16 Z729 16),Z5255,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7228 u88 88) u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2997,(R Z4708 u112 112)⟩,⟨⟨(R u116 Z1025 116),(R Z5506 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2176,Z3265,(R Z4909 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5060 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1314,Z6092,Z1314,Z1314⟩,(R u16 Z2455 16),Z3756⟩,⟨⟨Z478,(R Z5176 u78 78),Z478,Z478⟩,⟨(R u93 Z1514 93),(R Z6568 u92 92),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R (R Z2757 u22 22) u56 56),(R Z4156 u78 78)⟩,⟨⟨(R u16 Z790 16),(R Z5298 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1939,(R Z7447 u92 92),Z1939,Z1939⟩,(R Z3073 u52 52),(R Z4754 u78 78)⟩,⟨⟨Z1127,(R Z5580 u112 112),Z1127,Z1127⟩,(R u107 Z2230 107),Z3326,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4937 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1139,Z5630,Z1139,Z1139⟩,(R u107 Z2238 107),Z3376⟩,⟨⟨Z247,(R (R Z5068 u78 78) u112 112),Z247,Z247⟩,⟨Z1319,Z6120,Z1319,Z1319⟩,(R u49 Z2494 49),Z3762⟩,⟨⟨Z488,(R (R Z5184 u78 78) u112 112),Z488,Z488⟩,⟨Z1519,Z6620,Z1519,Z1519⟩,Z2785,(R Z4180 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5305 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1965,(R Z7511 u88 88),Z1965,Z1965⟩,(R Z3078 u52 52),(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4976,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1157,Z5707,Z1157,Z1157⟩,(R u107 Z2276 107),Z3498⟩,⟨⟨Z308,(R (R Z5088 u22 22) u78 78),Z308,Z308⟩,⟨Z1350,Z6296,Z1350,Z1350⟩,(R u49 Z2528 49),Z3858⟩,⟨⟨(R u107 Z547 107),Z5207,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,(R Z6823 u88 88),Z1591,Z1591⟩,(R u120 Z2874 120),(R Z4296 u112 112)⟩,⟨⟨(R Z933 u81 81),(R Z5392 u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z2021,(R Z7695 u92 92),Z2021,Z2021⟩,Z3171,Z4782⟩⟩,⟨⟨⟨Z88,Z5001,Z88,Z88⟩,⟨Z1191,(R Z5867 u112 112),Z1191,Z1191⟩,(R u109 Z2325 109),Z3579⟩,⟨⟨Z352,(R Z5113 u78 78),Z352,Z352⟩,⟨Z1385,Z6372,Z1385,Z1385⟩,(R u116 (R u113 Z2605 113) 116),Z3884⟩,⟨⟨(R u109 Z659 109),Z5234,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1612 93),Z6910,(R u93 Z1612 93),(R u93 Z1612 93)⟩,Z2972,Z4600⟩,⟨⟨Z990,(R Z5474 u22 22),Z990,Z990⟩,(R u120 Z2085 120),Z3220,Z4848⟩⟩,⟨⟨⟨Z180,Z5045,Z180,Z180⟩,⟨(R Z1279 u29 29),Z6028,(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u109 Z2361 109),Z3680⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5137 u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1434 u32 32),(R Z6468 u88 88),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R u49 Z2694 49),Z4100⟩,⟨⟨(R Z773 u80 80),Z5282,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1782,Z7263,Z1782,Z1782⟩,(R u107 Z3028 107),Z4737⟩,⟨⟨(R (R Z1064 u22 22) u29 29),(R Z5516 u112 112),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,Z2201,(R u120 Z3295 120),(R (R Z4916 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4949,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),(R Z5645 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u43 Z2243 43),Z3417⟩,⟨⟨(R Z272 u22 22),(R (R Z5073 u22 22) u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1323,Z6140,Z1323,Z1323⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨Z501,(R Z5191 u78 78),Z501,Z501⟩,⟨(R (R Z1545 u22 22) u32 32),Z6700,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,(R Z2810 u56 56),(R Z4196 u22 22)⟩,⟨⟨(R Z905 u22 22),Z5312,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1988,(R Z7525 u92 92),Z1988,Z1988⟩,(R u45 Z3108 45),(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4983,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1163,(R Z5810 u112 112),Z1163,Z1163⟩,(R u45 Z2306 45),Z3519⟩,⟨⟨Z328,(R (R Z5094 u22 22) u78 78),Z328,Z328⟩,⟨(R Z1354 u92 92),Z6316,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2532 49),Z3863⟩,⟨⟨(R u107 Z557 107),(R Z5213 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 (R u93 Z1600 93) 96),(R Z6842 u92 92),(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,(R u120 (R u116 Z2883 116) 120),Z4376⟩,⟨⟨Z957,(R Z5403 u112 112),Z957,Z957⟩,⟨Z2044,(R Z7740 u92 92),Z2044,Z2044⟩,Z3179,Z4792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5028,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z5960,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2329,Z3585⟩,⟨⟨Z356,(R Z5119 u78 78),Z356,Z356⟩,⟨(R Z1409 u92 92),Z6400,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u120 (R u116 Z2659 116) 120),(R Z3980 u78 78)⟩,⟨⟨(R u16 Z674 16),Z5241,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z7125,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,Z2982,Z4644⟩,⟨⟨Z995,(R (R Z5483 u22 22) u112 112),Z995,Z995⟩,(R u45 (R u43 Z2103 43) 45),Z3236,(R Z4896 u112 112)⟩⟩,⟨⟨⟨Z186,(R Z5050 u112 112),Z186,Z186⟩,⟨(R u93 Z1293 93),Z6048,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3708⟩,⟨⟨(R u1 Z414 1),(R Z5163 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1497 93),(R Z6488 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2714 113),Z4120⟩,⟨⟨(R u16 Z778 16),Z5289,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u116 Z1879 116),(R Z7401 u92 92),(R u116 Z1879 116),(R u116 Z1879 116)⟩,(R u107 Z3037 107),(R Z4746 u112 112)⟩,⟨⟨(R u93 Z1070 93),Z5552,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2205,(R u96 Z3303 96),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4961 u22 22) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,Z5652,Z1149,Z1149⟩,(R u43 Z2247 43),Z3464⟩,⟨⟨Z286,(R Z5079 u78 78),Z286,Z286⟩,⟨Z1330,Z6164,Z1330,Z1330⟩,(R u113 Z2511 113),Z3818⟩,⟨⟨Z509,Z5195,Z509,Z509⟩,⟨(R u93 Z1550 93),Z6758,(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u120 Z2821 120),Z4220⟩,⟨⟨Z921,Z5332,Z921,Z921⟩,⟨Z1992,(R Z7576 u88 88),Z1992,Z1992⟩,(R u109 Z3143 109),Z4771⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4990,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z5838 u112 112),Z1167,Z1167⟩,(R u45 Z2311 45),Z3547⟩,⟨⟨Z334,(R (R Z5100 u22 22) u78 78),Z334,Z334⟩,⟨Z1360,Z6336,Z1360,Z1360⟩,(R u113 Z2553 113),Z3874⟩,⟨⟨Z593,(R Z5220 u22 22),Z593,Z593⟩,⟨(R u96 Z1604 96),Z6863,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2942,Z4416⟩,⟨⟨Z970,(R Z5418 u22 22),Z970,Z970⟩,⟨Z2050,Z7775,Z2050,Z2050⟩,Z3184,(R Z4805 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5035,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(R Z5984 u88 88),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,(R u45 Z2333 45),Z3602⟩,⟨⟨(R u16 Z367 16),(R Z5125 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1416,Z6440,Z1416,Z1416⟩,(R u120 (R u116 Z2671 116) 120),(R Z4052 u78 78)⟩,⟨⟨Z688,Z5246,Z688,Z688⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7192 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2993,Z4688⟩,⟨⟨Z1003,(R (R Z5500 u22 22) u112 112),Z1003,Z1003⟩,(R u109 (R u107 Z2141 107) 109),Z3261,(R (R Z4906 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5057 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1309,Z6068,Z1309,Z1309⟩,(R u109 (R u107 Z2419 107) 109),Z3716⟩,⟨⟨Z459,(R Z5170 u78 78),Z459,Z459⟩,⟨(R u93 Z1509 93),(R Z6556 u92 92),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u113 Z2726 113),(R Z4136 u78 78)⟩,⟨⟨(R u16 Z784 16),Z5295,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u109 Z1918 109),(R Z7433 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u107 Z3045 107),(R Z4751 u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z5572 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u43 Z2225 43),Z3320,Z4928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4966,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1153,(R Z5693 u112 112),Z1153,Z1153⟩,(R u43 Z2252 43),Z3491⟩,⟨⟨(R Z297 u78 78),(R (R Z5083 u78 78) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1340,(R Z6188 u88 88),Z1340,Z1340⟩,(R u113 Z2518 113),Z3842⟩,⟨⟨(R u43 Z522 43),Z5201,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 Z1560 96),(R Z6796 u92 92),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2839,(R Z4236 u112 112)⟩,⟨⟨Z927,Z5339,Z927,Z927⟩,⟨Z2012,(R (R Z7646 u88 88) u92 92),Z2012,Z2012⟩,(R u109 (R u93 Z3151 93) 109),Z4777⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4996,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R Z5854 u112 112),Z1187,Z1187⟩,(R u109 Z2316 109),Z3564⟩,⟨⟨Z348,(R Z5106 u78 78),Z348,Z348⟩,⟨Z1365,Z6352,Z1365,Z1365⟩,(R u113 Z2557 113),Z3880⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5229,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u96 Z1608 96),Z6873,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2962,Z4484⟩,⟨⟨(R Z985 u81 81),(R Z5435 u22 22),(R Z985 u81 81),(R Z985 u81 81)⟩,Z2060,Z3207,(R Z4821 u112 112)⟩⟩,⟨⟨⟨Z172,Z5040,Z172,Z172⟩,⟨Z1254,Z6008,Z1254,Z1254⟩,(R u45 Z2337 45),Z3632⟩,⟨⟨Z386,(R Z5132 u78 78),Z386,Z386⟩,⟨Z1423,(R (R Z6456 u88 88) u92 92),Z1423,Z1423⟩,(R u116 Z2678 116),Z4076⟩,⟨⟨(R u16 Z732 16),Z5256,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1742,(R Z7238 u92 92),Z1742,Z1742⟩,Z2998,Z4732⟩,⟨⟨(R u116 Z1031 116),(R Z5507 u22 22),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2177,Z3267,(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5061 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1315,Z6096,Z1315,Z1315⟩,Z2456,Z3758⟩,⟨⟨Z480,(R (R Z5178 u78 78) u112 112),Z480,Z480⟩,⟨(R u93 Z1515 93),Z6588,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R (R Z2760 u22 22) u56 56),(R Z4160 u78 78)⟩,⟨⟨(R u16 Z792 16),Z5300,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1943,(R Z7451 u92 92),Z1943,Z1943⟩,(R Z3074 u52 52),(R Z4755 u78 78)⟩,⟨⟨Z1128,(R Z5593 u112 112),Z1128,Z1128⟩,(R u107 Z2233 107),Z3328,(R Z4932 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4938,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1140,(R Z5633 u112 112),Z1140,Z1140⟩,(R u107 Z2239 107),Z3378⟩,⟨⟨Z262,(R Z5070 u78 78),Z262,Z262⟩,⟨Z1320,(R Z6124 u88 88),Z1320,Z1320⟩,(R u49 Z2495 49),Z3763⟩,⟨⟨Z489,(R (R Z5185 u78 78) u112 112),Z489,Z489⟩,⟨Z1538,Z6640,Z1538,Z1538⟩,Z2787,(R Z4184 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5306 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1975,(R Z7512 u92 92),Z1975,Z1975⟩,(R u116 Z3080 116),(R (R Z4763 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4977,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,(R Z5802 u112 112),Z1158,Z1158⟩,(R u107 Z2277 107),Z3500⟩,⟨⟨Z309,(R (R Z5089 u22 22) u78 78),Z309,Z309⟩,⟨Z1351,Z6300,Z1351,Z1351⟩,(R u49 Z2529 49),Z3859⟩,⟨⟨(R u107 Z548 107),(R Z5208 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1592,(R Z6828 u88 88),Z1592,Z1592⟩,(R u120 (R u116 Z2877 116) 120),(R (R Z4352 u22 22) u112 112)⟩,⟨⟨(R Z934 u81 81),(R Z5398 u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z2022,(R Z7733 u92 92),Z2022,Z2022⟩,Z3173,Z4783⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5023,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,(R Z5868 u112 112),Z1192,Z1192⟩,(R u109 Z2326 109),Z3581⟩,⟨⟨Z353,(R Z5114 u78 78),Z353,Z353⟩,⟨Z1397,Z6388,Z1397,Z1397⟩,(R u113 Z2614 113),Z3885⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5235,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1614 93),(R Z6949 u92 92),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2973,(R Z4604 u112 112)⟩,⟨⟨Z991,(R (R Z5476 u22 22) u112 112),Z991,Z991⟩,Z2088,Z3232,(R Z4884 u112 112)⟩⟩,⟨⟨⟨Z181,Z5046,Z181,Z181⟩,⟨(R u93 Z1281 93),Z6032,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2363 109),Z3682⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z5159 u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1439 u32 32),(R Z6472 u88 88),(R Z1439 u32 32),(R Z1439 u32 32)⟩,(R u113 Z2708 113),(R Z4104 u112 112)⟩,⟨⟨(R Z774 u80 80),Z5283,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1789 43),Z7264,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u107 Z3031 107),Z4738⟩,⟨⟨(R Z1065 u22 22),Z5519,(R Z1065 u22 22),(R Z1065 u22 22)⟩,Z2202,(R u96 Z3297 96),(R Z4918 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4952 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),(R Z5646 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2244 43),Z3452⟩,⟨⟨Z276,(R Z5074 u78 78),Z276,Z276⟩,⟨Z1325,Z6148,Z1325,Z1325⟩,(R u113 Z2507 113),Z3814⟩,⟨⟨(R Z506 u78 78),(R Z5192 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 (R u93 Z1546 93) 96),Z6712,(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,(R u120 Z2815 120),Z4200⟩,⟨⟨(R Z906 u22 22),(R Z5313 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1989,(R Z7529 u92 92),Z1989,Z1989⟩,(R u109 Z3137 109),Z4768⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1164,(R Z5823 u112 112),Z1164,Z1164⟩,(R u45 Z2307 45),Z3521⟩,⟨⟨Z330,(R (R Z5096 u22 22) u78 78),Z330,Z330⟩,⟨(R Z1355 u92 92),Z6320,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u116 (R u113 Z2550 113) 116),Z3866⟩,⟨⟨(R u107 Z558 107),(R Z5216 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R Z6847 u92 92),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,(R u120 (R Z2890 u88 88) 120),Z4388⟩,⟨⟨Z958,(R Z5409 u112 112),Z958,Z958⟩,⟨Z2046,(R Z7745 u92 92),Z2046,Z2046⟩,Z3180,(R Z4794 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5030,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),Z5972,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2330 45),Z3598⟩,⟨⟨Z359,(R Z5121 u78 78),Z359,Z359⟩,⟨(R Z1410 u92 92),(R Z6404 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u120 (R u116 Z2665 116) 120),Z3984⟩,⟨⟨(R u16 Z682 16),(R Z5242 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u96 (R (R Z1675 u80 80) u88 88) 96),(R Z7134 u92 92),(R u96 (R (R Z1675 u80 80) u88 88) 96),(R u96 (R (R Z1675 u80 80) u88 88) 96)⟩,Z2983,Z4648⟩,⟨⟨Z997,(R (R Z5489 u22 22) u112 112),Z997,Z997⟩,(R u109 (R u107 Z2129 107) 109),Z3237,(R Z4897 u112 112)⟩⟩,⟨⟨⟨Z190,Z5054,Z190,Z190⟩,⟨(R Z1304 u81 81),Z6052,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u45 (R u43 Z2393 43) 45),Z3710⟩,⟨⟨(R u65 Z437 65),(R Z5164 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1498 93),(R Z6492 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2718 113),(R Z4124 u78 78)⟩,⟨⟨(R u16 Z779 16),Z5290,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u116 Z1882 116),Z7405,(R u116 Z1882 116),(R u116 Z1882 116)⟩,(R u107 Z3041 107),Z4748⟩,⟨⟨Z1072,(R Z5554 u112 112),Z1072,Z1072⟩,(R u43 Z2212 43),(R u120 (R u96 Z3305 96) 120),(R Z4922 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4963 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1150,(R Z5675 u112 112),Z1150,Z1150⟩,(R u43 Z2248 43),Z3465⟩,⟨⟨Z289,(R Z5080 u78 78),Z289,Z289⟩,⟨Z1333,Z6168,Z1333,Z1333⟩,(R u113 Z2512 113),Z3821⟩,⟨⟨(R Z510 u78 78),Z5196,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1552 93),(R Z6783 u92 92),(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R u120 Z2822 120),Z4224⟩,⟨⟨Z922,Z5333,Z922,Z922⟩,⟨Z1993,Z7610,Z1993,Z1993⟩,(R u109 Z3145 109),Z4772⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4993,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R Z5844 u112 112),Z1168,Z1168⟩,(R u45 Z2312 45),Z3553⟩,⟨⟨Z335,(R (R Z5101 u22 22) u78 78),Z335,Z335⟩,⟨Z1361,Z6340,Z1361,Z1361⟩,(R u113 Z2554 113),Z3875⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5221 u22 22),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u96 Z1605 96),Z6870,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2946,Z4448⟩,⟨⟨Z982,(R Z5419 u22 22),Z982,Z982⟩,⟨Z2051,Z7815,Z2051,Z2051⟩,Z3196,(R (R Z4808 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5036,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1224 u22 22) u56 56),(R Z5992 u92 92),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,(R u45 Z2334 45),Z3603⟩,⟨⟨(R u16 Z370 16),(R Z5126 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1417,Z6444,Z1417,Z1417⟩,(R u120 (R u116 Z2672 116) 120),Z4056⟩,⟨⟨Z696,Z5252,Z696,Z696⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7200,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2994,(R Z4700 u112 112)⟩,⟨⟨Z1006,(R (R Z5501 u22 22) u112 112),Z1006,Z1006⟩,Z2155,Z3263,(R Z4907 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5058 u22 22) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1310,Z6076,Z1310,Z1310⟩,(R u109 (R u107 Z2420 107) 109),Z3719⟩,⟨⟨Z471,(R Z5171 u78 78),Z471,Z471⟩,⟨(R u93 Z1510 93),(R Z6560 u92 92),(R u93 Z1510 93),(R u93 Z1510 93)⟩,Z2734,(R Z4140 u78 78)⟩,⟨⟨(R u16 Z786 16),Z5296,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u109 Z1930 109),(R Z7434 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z3052,(R Z4752 u78 78)⟩,⟨⟨(R Z1091 u81 81),(R Z5578 u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u107 Z2227 107),Z3322,Z4929⟩⟩⟩,⟨⟨⟨⟨Z35,Z4967,Z35,Z35⟩,⟨Z1154,(R Z5699 u112 112),Z1154,Z1154⟩,(R u107 Z2270 107),Z3493⟩,⟨⟨(R Z298 u78 78),(R Z5085 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1341,(R Z6196 u92 92),Z1341,Z1341⟩,(R u113 (R Z2521 u81 81) 113),Z3845⟩,⟨⟨(R u43 Z531 43),(R Z5203 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1572,Z6800,Z1572,Z1572⟩,(R u120 (R u116 Z2867 116) 120),Z4244⟩,⟨⟨(R Z930 u81 81),(R Z5347 u112 112),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z2017,(R (R Z7651 u88 88) u92 92),Z2017,Z2017⟩,Z3158,Z4778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4997 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1188,(R Z5855 u112 112),Z1188,Z1188⟩,(R u109 Z2317 109),Z3570⟩,⟨⟨Z349,(R Z5109 u78 78),Z349,Z349⟩,⟨Z1371,(R Z6356 u88 88),Z1371,Z1371⟩,(R u113 Z2558 113),Z3881⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5230 u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1609 93),Z6903,(R u93 Z1609 93),(R u93 Z1609 93)⟩,Z2965,(R Z4496 u112 112)⟩,⟨⟨(R Z986 u81 81),(R (R Z5438 u22 22) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2067,Z3208,Z4823⟩⟩,⟨⟨⟨Z176,Z5041,Z176,Z176⟩,⟨(R Z1275 u29 29),Z6016,(R Z1275 u29 29),(R Z1275 u29 29)⟩,(R u45 Z2338 45),Z3635⟩,⟨⟨Z392,(R (R Z5133 u78 78) u112 112),Z392,Z392⟩,⟨Z1428,(R Z6460 u88 88),Z1428,Z1428⟩,Z2681,Z4088⟩,⟨⟨Z750,Z5257,Z750,Z750⟩,⟨Z1756,Z7246,Z1756,Z1756⟩,(R u43 Z3005 43),(R Z4733 u78 78)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5508 u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z2178,Z3270,(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5064 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,Z6104,Z1316,Z1316⟩,(R u49 Z2490 49),Z3759⟩,⟨⟨Z483,(R Z5180 u78 78),Z483,Z483⟩,⟨(R u93 Z1516 93),Z6592,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u120 Z2774 120),(R Z4164 u78 78)⟩,⟨⟨(R u16 Z795 16),Z5301,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1955,(R Z7452 u92 92),Z1955,Z1955⟩,Z3075,(R Z4756 u78 78)⟩,⟨⟨Z1129,Z5597,Z1129,Z1129⟩,(R u107 Z2235 107),Z3353,Z4934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4940,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,(R Z5638 u112 112),Z1141,Z1141⟩,(R u107 Z2240 107),Z3412⟩,⟨⟨(R Z268 u22 22),(R Z5071 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1321,(R Z6132 u92 92),Z1321,Z1321⟩,(R u49 Z2496 49),Z3810⟩,⟨⟨Z499,(R (R Z5186 u78 78) u112 112),Z499,Z499⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),Z6664,(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,Z2807,(R Z4188 u78 78)⟩,⟨⟨Z883,Z5310,Z883,Z883⟩,⟨Z1979,(R Z7522 u92 92),Z1979,Z1979⟩,(R u116 Z3089 116),(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4979,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,(R Z5808 u112 112),Z1160,Z1160⟩,(R u107 Z2278 107),Z3501⟩,⟨⟨Z310,(R (R Z5090 u22 22) u78 78),Z310,Z310⟩,⟨Z1352,(R Z6304 u88 88),Z1352,Z1352⟩,(R u49 Z2530 49),Z3860⟩,⟨⟨(R u107 Z551 107),(R Z5209 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1593 u29 29) u32 32),Z6833,(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,(R u120 (R u116 Z2878 116) 120),(R Z4364 u22 22)⟩,⟨⟨Z936,Z5401,Z936,Z936⟩,⟨Z2038,(R Z7734 u92 92),Z2038,Z2038⟩,Z3176,Z4785⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5024 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,(R Z5906 u88 88),Z1193,Z1193⟩,(R u109 Z2327 109),Z3582⟩,⟨⟨Z354,(R Z5115 u78 78),Z354,Z354⟩,⟨(R Z1407 u92 92),Z6392,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2616 113),Z3886⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5238,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),(R Z6999 u92 92),(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96)⟩,Z2975,Z4616⟩,⟨⟨Z992,(R Z5479 u22 22),Z992,Z992⟩,(R u120 Z2091 120),Z3234,(R Z4889 u112 112)⟩⟩,⟨⟨⟨Z184,(R Z5048 u112 112),Z184,Z184⟩,⟨(R u93 Z1286 93),Z6036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2381 u78 78) u112 112),Z3684⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5160 u78 78) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1493 93),(R Z6480 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2712 113),Z4112⟩,⟨⟨(R Z775 u80 80),Z5284,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1815 107),Z7269,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u107 Z3033 107),Z4739⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z5527 u112 112),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,Z2203,(R u120 (R u96 Z3299 96) 120),(R Z4919 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4953 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),Z5650,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2245 43),Z3458⟩,⟨⟨Z277,(R Z5075 u78 78),Z277,Z277⟩,⟨Z1326,Z6156,Z1326,Z1326⟩,(R u113 Z2508 113),Z3816⟩,⟨⟨(R Z507 u78 78),(R Z5193 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 (R u93 Z1547 93) 96),Z6725,(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,(R u120 Z2816 120),Z4204⟩,⟨⟨Z907,(R (R Z5322 u22 22) u112 112),Z907,Z907⟩,⟨Z1990,(R Z7530 u92 92),Z1990,Z1990⟩,(R u109 Z3139 109),(R Z4769 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4985,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1165,(R Z5829 u112 112),Z1165,Z1165⟩,(R u45 Z2308 45),Z3545⟩,⟨⟨Z331,(R (R (R Z5097 u22 22) u78 78) u112 112),Z331,Z331⟩,⟨(R Z1356 u92 92),Z6324,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u116 (R u113 Z2551 113) 116),Z3868⟩,⟨⟨Z565,(R (R Z5217 u22 22) u112 112),Z565,Z565⟩,⟨(R u96 (R u93 Z1602 93) 96),Z6850,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,(R u49 Z2902 49),Z4392⟩,⟨⟨Z959,(R Z5410 u112 112),Z959,Z959⟩,⟨Z2048,(R Z7746 u92 92),Z2048,Z2048⟩,Z3181,(R Z4799 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5033,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1207,Z5976,Z1207,Z1207⟩,(R u45 Z2331 45),Z3599⟩,⟨⟨(R u16 Z361 16),(R (R Z5122 u78 78) u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1411 u92 92),(R Z6412 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u120 (R u116 Z2666 116) 120),Z3997⟩,⟨⟨(R u16 Z683 16),Z5244,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),Z7160,(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96)⟩,Z2984,(R Z4656 u112 112)⟩,⟨⟨Z1000,(R Z5492 u22 22),Z1000,Z1000⟩,(R u109 (R u107 Z2139 107) 109),Z3258,(R Z4904 u78 78)⟩⟩,⟨⟨⟨Z194,Z5055,Z194,Z194⟩,⟨Z1307,(R Z6056 u88 88),Z1307,Z1307⟩,(R u45 (R u43 Z2394 43) 45),Z3713⟩,⟨⟨(R u65 Z440 65),(R Z5166 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),(R Z6536 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2719 113),(R Z4128 u78 78)⟩,⟨⟨(R u16 Z781 16),Z5291,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1885,Z7410,Z1885,Z1885⟩,(R u107 Z3042 107),Z4749⟩,⟨⟨(R u93 Z1076 93),Z5559,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u43 Z2213 43),(R u120 (R u96 Z3308 96) 120),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4964 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,(R Z5682 u112 112),Z1151,Z1151⟩,(R u43 Z2249 43),Z3488⟩,⟨⟨(R Z294 u78 78),(R Z5081 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1338,Z6180,Z1338,Z1338⟩,(R u113 Z2513 113),Z3823⟩,⟨⟨(R Z511 u78 78),Z5199,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1554 93),Z6787,(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u120 Z2823 120),Z4228⟩,⟨⟨Z923,(R Z5335 u112 112),Z923,Z923⟩,⟨Z1995,Z7630,Z1995,Z1995⟩,(R u109 (R u93 Z3147 93) 109),Z4775⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4994,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1185,(R Z5845 u112 112),Z1185,Z1185⟩,(R u109 Z2313 109),Z3555⟩,⟨⟨Z336,(R Z5102 u78 78),Z336,Z336⟩,⟨Z1362,Z6344,Z1362,Z1362⟩,(R u113 Z2555 113),Z3876⟩,⟨⟨(R Z613 u80 80),Z5223,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1606 96),Z6871,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2958,(R Z4452 u112 112)⟩,⟨⟨(R Z983 u81 81),(R (R Z5426 u22 22) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,Z2054,Z3202,(R Z4811 u22 22)⟩⟩,⟨⟨⟨Z160,(R Z5037 u112 112),Z160,Z160⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),Z5996,(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,(R u45 Z2335 45),Z3606⟩,⟨⟨Z372,(R Z5129 u78 78),Z372,Z372⟩,⟨Z1421,(R Z6452 u88 88),Z1421,Z1421⟩,(R u120 (R u116 Z2673 116) 120),Z4068⟩,⟨⟨Z724,(R Z5253 u112 112),Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7205 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2995,(R Z4704 u112 112)⟩,⟨⟨(R u116 Z1019 116),(R (R Z5502 u22 22) u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z2175,Z3264,(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5059 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,Z6088,Z1311,Z1311⟩,(R u109 (R u107 Z2421 107) 109),Z3739⟩,⟨⟨Z472,(R Z5172 u78 78),Z472,Z472⟩,⟨(R u93 Z1513 93),(R Z6564 u92 92),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R (R Z2756 u22 22) u56 56),(R Z4144 u78 78)⟩,⟨⟨(R u16 Z788 16),Z5297,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u109 Z1936 109),Z7442,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z3065,(R (R Z4753 u22 22) u78 78)⟩,⟨⟨Z1126,(R Z5579 u112 112),Z1126,Z1126⟩,(R u107 Z2229 107),Z3324,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4973,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,(R Z5700 u112 112),Z1155,Z1155⟩,(R u107 Z2271 107),Z3495⟩,⟨⟨(R Z299 u78 78),(R Z5086 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1342,Z6220,Z1342,Z1342⟩,Z2522,Z3847⟩,⟨⟨(R u107 Z542 107),Z5205,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1589,Z6812,Z1589,Z1589⟩,(R u120 Z2868 120),Z4248⟩,⟨⟨(R Z931 u81 81),Z5362,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2018,(R Z7665 u88 88),Z2018,Z2018⟩,Z3167,(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4999,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1189,(R Z5856 u112 112),Z1189,Z1189⟩,(R u109 Z2320 109),Z3572⟩,⟨⟨Z350,(R (R Z5110 u78 78) u112 112),Z350,Z350⟩,⟨Z1383,(R Z6364 u92 92),Z1383,Z1383⟩,(R u49 Z2588 49),Z3882⟩,⟨⟨(R u45 Z622 45),Z5232,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1610 93),(R Z6905 u88 88),(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2970,Z4592⟩,⟨⟨(R Z988 u81 81),(R (R Z5449 u22 22) u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2079,Z3209,(R Z4833 u112 112)⟩⟩,⟨⟨⟨Z178,(R Z5042 u112 112),Z178,Z178⟩,⟨(R Z1276 u29 29),Z6020,(R Z1276 u29 29),(R Z1276 u29 29)⟩,(R u45 Z2339 45),Z3637⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5135 u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1429,(R Z6464 u88 88),Z1429,Z1429⟩,(R u49 Z2682 49),Z4092⟩,⟨⟨Z767,Z5279,Z767,Z767⟩,⟨Z1780,(R Z7255 u92 92),Z1780,Z1780⟩,(R u43 Z3009 43),Z4734⟩,⟨⟨Z1042,Z5509,Z1042,Z1042⟩,Z2197,Z3276,(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5065 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z6112,Z1317,Z1317⟩,(R u49 Z2491 49),Z3760⟩,⟨⟨Z484,(R Z5181 u78 78),Z484,Z484⟩,⟨(R u93 Z1517 93),Z6596,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u120 Z2775 120),(R Z4168 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5302,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,(R (R Z7502 u88 88) u92 92),Z1959,Z1959⟩,(R Z3076 u52 52),(R Z4759 u78 78)⟩,⟨⟨Z1131,(R Z5620 u112 112),Z1131,Z1131⟩,(R u107 Z2236 107),Z3372,Z4935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18194 ok18194)
