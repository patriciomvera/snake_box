import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s27388 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 216397) (lf 3589) (lf 3589)) (node (lf 12530342511750) (lf 33868544046) (lf 12530342511750) (lf 12530342511750)) (node (lf 5912387943877872648) (lf 8316449893414924) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 12674634408839208)) (node (node (lf 27017941639) (lf 210303) (lf 27017941639) (lf 27017941639)) (node (lf 62742159) (lf 14595397822536) (lf 62742159) (lf 62742159)) (node (lf 14919441935) (lf 6909076073117716) (lf 14919441935) (lf 14919441935)) (lf 131821)) (node (node (lf 2285640201) (lf 24196966416) (lf 2285640201) (lf 2285640201)) (node (lf 10911423350197270) (lf 16795916888106) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 111303) (lf 8175028698899494) (lf 111303) (lf 111303)) (lf 66975419)) (node (node (lf 40185493) (lf 8878440194268190) (lf 40185493) (lf 40185493)) (node (lf 8471211567) (lf 8314800089090056) (lf 8471211567) (lf 8471211567)) (node (lf 33866321) (lf 9023167439884348) (lf 33866321) (lf 33866321)) (lf 208137))) (node (node (node (lf 75403) (lf 210263) (lf 75403) (lf 75403)) (node (lf 10492234942923786) (lf 34138553396) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 7614145052117128) (lf 8385169639098382) (lf 7614145052117128) (lf 7614145052117128)) (lf 8812479994762410)) (node (node (lf 44898955) (lf 24204363316) (lf 44898955) (lf 44898955)) (node (lf 7933290003) (lf 14526153000972) (lf 7933290003) (lf 7933290003)) (node (lf 10892384785) (lf 9023574388038676) (lf 10892384785) (lf 10892384785)) (lf 16808995443)) (node (node (lf 28089588361) (lf 45166616) (lf 28089588361) (lf 28089588361)) (node (lf 47802520) (lf 16797532219452) (lf 47802520) (lf 47802520)) (node (lf 31765077) (lf 9023439365003302) (lf 31765077) (lf 31765077)) (lf 34560404157)) (node (node (lf 16005653) (lf 88104) (lf 16005653) (lf 16005653)) (node (lf 25683648159) (lf 7330599735944200) (lf 25683648159) (lf 25683648159)) (lf 118435) (lf 199973))) (node (node (node (lf 39129733) (lf 201065) (lf 39129733) (lf 39129733)) (node (lf 49633957) (lf 28502960186) (lf 49633957) (lf 49633957)) (node (lf 8247326714725514) (lf 9020137608869902) (lf 8247326714725514) (lf 8247326714725514)) (lf 66443949)) (node (node (lf 27552717445) (lf 54101582) (lf 27552717445) (lf 27552717445)) (node (lf 8527424074368146) (lf 17622153887758) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 54893201) (lf 8385584908751908) (lf 54893201) (lf 54893201)) (lf 17350255028404)) (node (node (lf 11416121877) (lf 88092) (lf 11416121877) (lf 11416121877)) (node (lf 25416263323) (lf 16385220598864) (lf 25416263323) (lf 25416263323)) (node (lf 113363) (lf 9021515756511274) (lf 113363) (lf 113363)) (lf 6886012573489609790)) (node (node (lf 25443857) (lf 27405621288) (lf 25443857) (lf 25443857)) (node (lf 11428727301) (lf 8317823746088968) (lf 11428727301) (lf 11428727301)) (lf 30722597) (lf 210223))) (node (node (node (lf 43848327) (lf 205173) (lf 43848327) (lf 43848327)) (node (lf 14914706983) (lf 33876408396) (lf 14914706983) (lf 14914706983)) (node (lf 31863445133) (lf 5992770563492884) (lf 31863445133) (lf 31863445133)) (lf 62772943)) (node (node (lf 21378702987) (lf 37763088) (lf 21378702987) (lf 21378702987)) (node (lf 47539861) (lf 14522670142502) (lf 47539861) (lf 47539861)) (node (lf 32939281045) (lf 8387371615160356) (lf 32939281045) (lf 32939281045)) (lf 13238136269760616)) (node (node (lf 14588969297028) (lf 54041628) (lf 14588969297028) (lf 14588969297028)) (node (lf 8202775069) (lf 8594625800443912) (lf 8202775069) (lf 8202775069)) (node (lf 32817757) (lf 9023990731434034) (lf 32817757) (lf 32817757)) (lf 17347443297)) (node (node (lf 10280715586651140) (lf 55662676) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 20746823) (lf 5851894561392652) (lf 20746823) (lf 20746823)) (lf 29150759) (lf 203069)))) (node (node (node (node (lf 5639) (lf 216399) (lf 5639) (lf 5639)) (node (lf 8104935922943110) (lf 23385391150) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 27030030985) (lf 9020687096252428) (lf 27030030985) (lf 27030030985)) (lf 31333140680)) (node (node (lf 10464723799172) (lf 217471) (lf 10464723799172) (lf 10464723799172)) (node (lf 25681546895) (lf 14527762571272) (lf 25681546895) (lf 25681546895)) (node (lf 6020685853485730830) (lf 8597925945964564) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 131793)) (node (node (lf 10876100105) (lf 26881331216) (lf 10876100105) (lf 10876100105)) (node (lf 50163379) (lf 17620552712242) (lf 50163379) (lf 50163379)) (node (lf 126675) (lf 8175715893671974) (lf 126675) (lf 126675)) (lf 17346914925)) (node (node (lf 56963733) (lf 24469072926) (lf 56963733) (lf 56963733)) (node (lf 17062196783) (lf 5992768952880136) (lf 17062196783) (lf 17062196783)) (node (lf 58981) (lf 9023579756747836) (lf 58981) (lf 58981)) (lf 206093))) (node (node (node (lf 6836920372497540) (lf 218459) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31590275755) (lf 25012237366) (lf 31590275755) (lf 31590275755)) (node (lf 8177645701662856) (lf 8314938333350926) (lf 8177645701662856) (lf 8177645701662856)) (lf 25030561158244)) (node (node (lf 53302923) (lf 45696558) (lf 53302923) (lf 53302923)) (node (lf 5516420680164066322) (lf 16795909023756) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 13040392777) (lf 6696460157996068) (lf 13040392777) (lf 13040392777)) (lf 16271067733)) (node (node (lf 75283) (lf 28494047256) (lf 75283) (lf 75283)) (node (lf 92312) (lf 17622165946428) (lf 92312) (lf 92312)) (node (lf 31765065) (lf 9019454172193834) (lf 31765065) (lf 31765065)) (lf 34019326653)) (node (node (lf 81439) (lf 47212584) (lf 81439) (lf 81439)) (node (lf 17480431529134) (lf 6909074462504968) (lf 17480431529134) (lf 17480431529134)) (lf 124611) (lf 208165))) (node (node (node (lf 43326085) (lf 199021) (lf 43326085) (lf 43326085)) (node (lf 62225069) (lf 34140126266) (lf 62225069) (lf 62225069)) (node (lf 10891859469) (lf 8389842563551246) (lf 10891859469) (lf 10891859469)) (lf 34019318445)) (node (node (lf 14038137640068) (lf 49219) (lf 14038137640068) (lf 14038137640068)) (node (lf 8201201173) (lf 15349983509524) (lf 8201201173) (lf 8201201173)) (node (lf 109267) (lf 8315765919867940) (lf 109267) (lf 109267)) (lf 126583)) (node (node (lf 4973805503337735172) (lf 12392873352220) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 33738815155) (lf 17623379935336) (lf 33738815155) (lf 33738815155)) (node (lf 114379) (lf 9023577340828714) (lf 114379) (lf 114379)) (lf 34560929471)) (node (node (lf 25440785) (lf 33855434792) (lf 25440785) (lf 25440785)) (node (lf 28642218693) (lf 8389841758244872) (lf 28642218693) (lf 28642218693)) (lf 61196997) (lf 219439))) (node (node (node (lf 52240007) (lf 213369) (lf 52240007) (lf 52240007)) (node (lf 10633245832530958) (lf 33876932686) (lf 10633245832530958) (lf 10633245832530958)) (node (lf 31864494733) (lf 8385307883359252) (lf 31864494733) (lf 31864494733)) (lf 66969263)) (node (node (lf 23529857679) (lf 17474107488272) (lf 23529857679) (lf 23529857679)) (node (lf 32930883237) (lf 16247770634278) (lf 32930883237) (lf 32930883237)) (node (lf 8599858840176788) (lf 9021514951204900) (lf 8599858840176788) (lf 8599858840176788)) (lf 13238136269230168)) (node (node (lf 14429703) (lf 66123804) (lf 14429703) (lf 14429703)) (node (lf 21732013667380) (lf 8383657005292552) (lf 21732013667380) (lf 21732013667380)) (node (lf 24422941) (lf 9020281221839932) (lf 24422941) (lf 24422941)) (lf 67501308)) (node (node (lf 15692245060258) (lf 66672766) (lf 15692245060258) (lf 15692245060258)) (node (lf 60661447) (lf 8596275604768780) (lf 60661447) (lf 60661447)) (lf 61197991) (lf 198981)))) (node (node (node (node (lf 71301) (lf 203089) (lf 71301) (lf 71301)) (node (lf 14103628297) (lf 17478134067246) (lf 14103628297) (lf 14103628297)) (node (lf 31327621829) (lf 9023435875342348) (lf 31327621829) (lf 31327621829)) (lf 29152811)) (node (node (lf 13764334260868) (lf 42803216) (lf 13764334260868) (lf 13764334260868)) (node (lf 45963921) (lf 14519710525452) (lf 45963921) (lf 45963921)) (node (lf 8389164252632262) (lf 9020688169994260) (lf 8389164252632262) (lf 8389164252632262)) (lf 64875251)) (node (node (lf 21242381) (lf 37797904) (lf 21242381) (lf 21242381)) (node (lf 50163367) (lf 14318905892924) (lf 50163367) (lf 50163367)) (node (lf 114327) (lf 9020140830095398) (lf 114327) (lf 114327)) (lf 6849983639570143292)) (node (node (lf 15481371) (lf 27421874206) (lf 15481371) (lf 15481371)) (node (lf 17062194719) (lf 7329775102217224) (lf 17062194719) (lf 17062194719)) (node (lf 118501) (lf 9023170124238928) (lf 118501) (lf 118501)) (lf 198933))) (node (node (node (lf 18092549) (lf 215393) (lf 18092549) (lf 18092549)) (node (lf 8245948021818506) (lf 28501911606) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20223499) (lf 6626913094231054) (lf 20223499) (lf 20223499)) (lf 25030561155148)) (node (node (lf 9431338016052228) (lf 14044992935988) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 24609384083) (lf 14522663851022) (lf 24609384083) (lf 24609384083)) (node (lf 11827525788405776) (lf 8314941286140964) (lf 11827525788405776) (lf 11827525788405776)) (lf 6705727163172169780)) (node (node (lf 40708755) (lf 34131213336) (lf 40708755) (lf 40708755)) (node (lf 8202774059) (lf 16385215880254) (lf 8202774059) (lf 8202774059)) (node (lf 56988313) (lf 8316453919946794) (lf 56988313) (lf 56988313)) (lf 9024618898766012)) (node (node (lf 15281266963606) (lf 54041640) (lf 15281266963606) (lf 15281266963606)) (node (lf 35395) (lf 8386818101245960) (lf 35395) (lf 35395)) (lf 28627557) (lf 207143))) (node (node (node (lf 51726981) (lf 209261) (lf 51726981) (lf 51726981)) (node (lf 89647) (lf 52478024) (lf 89647) (lf 89647)) (node (lf 14651005453) (lf 9023573582732302) (lf 14651005453) (lf 14651005453)) (lf 17074802223)) (node (node (lf 14041896524420) (lf 66143868) (lf 14041896524420) (lf 14041896524420)) (node (lf 15717393941) (lf 17622155460628) (lf 15717393941) (lf 15717393941)) (node (lf 109141) (lf 7331290688813092) (lf 109141) (lf 109141)) (lf 66973427)) (node (node (lf 24333593235) (lf 47212572) (lf 24333593235) (lf 24333593235)) (node (lf 33737762475) (lf 16799286225004) (lf 33737762475) (lf 33737762475)) (node (lf 128723) (lf 8597929972496434) (lf 128723) (lf 128723)) (lf 9024756340350174)) (node (node (lf 26147) (lf 17478146128942) (lf 26147) (lf 26147)) (node (lf 28641168005) (lf 9023572777425928) (lf 28641168005) (lf 28641168005)) (lf 62245541) (lf 219445))) (node (node (node (lf 70153) (lf 219513) (lf 70153) (lf 70153)) (node (lf 50159275) (lf 33878505556) (lf 50159275) (lf 50159275)) (node (lf 31867640461) (lf 8174476527162388) (lf 31867640461) (lf 31867640461)) (lf 67493613)) (node (node (lf 23529856647) (lf 13763241594896) (lf 23529856647) (lf 23529856647)) (node (lf 47532693) (lf 14525087119402) (lf 47532693) (lf 47532693)) (node (lf 61017) (lf 8390120394250276) (lf 61017) (lf 61017)) (lf 33355323)) (node (node (lf 48050839) (lf 14595931543580) (lf 48050839) (lf 48050839)) (node (lf 34006726317) (lf 7328538151626760) (lf 34006726317) (lf 34006726317)) (node (lf 66435797) (lf 8387374836385852) (lf 66435797) (lf 66435797)) (lf 201987)) (node (node (lf 7394316839) (lf 24473267246) (lf 7394316839) (lf 7394316839)) (node (lf 102985) (lf 7329775639088140) (lf 102985) (lf 102985)) (lf 64868007) (lf 209221)))) (node (node (node (node (lf 71303) (lf 214357) (lf 71303) (lf 71303)) (node (lf 14376787499) (lf 28501387316) (lf 14376787499) (lf 14376787499)) (node (lf 31325522569) (lf 9017388829779982) (lf 31325522569) (lf 31325522569)) (lf 62772939)) (node (node (lf 11278859) (lf 83484) (lf 11278859) (lf 11278859)) (node (lf 45701264) (lf 14523737072652) (lf 45701264) (lf 45701264)) (node (lf 8389164117101710) (lf 8389843368857620) (lf 8389164117101710) (lf 8389164117101710)) (lf 64874163)) (node (node (lf 38084233) (lf 7191375148781584) (lf 38084233) (lf 38084233)) (node (lf 64843431) (lf 16385215355964) (lf 64843431) (lf 64843431)) (node (lf 8670640303869078) (lf 8317827772620838) (lf 8670640303869078) (lf 8670640303869078)) (lf 6849983638762731580)) (node (node (lf 49102491) (lf 41480222) (lf 49102491) (lf 49102491)) (node (lf 34275686071) (lf 7330049980126216) (lf 34275686071) (lf 34275686071)) (node (lf 117411) (lf 8390129521055848) (lf 117411) (lf 117411)) (lf 206107))) (node (node (node (lf 9710085) (lf 197987) (lf 9710085) (lf 9710085)) (node (lf 45438605) (lf 34139077686) (lf 45438605) (lf 45438605)) (node (lf 53843595) (lf 7331287736023054) (lf 53843595) (lf 53843595)) (lf 34019333805)) (node (node (lf 9434638161548292) (lf 51213370) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 32664022707) (lf 15972886433806) (lf 32664022707) (lf 32664022707)) (node (lf 54894281) (lf 6907841270010916) (lf 54894281) (lf 54894281)) (lf 34021427893)) (node (node (lf 7400970914441363) (lf 20508) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5660817894048293914) (lf 16246167885892) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 63051) (lf 9020278805920810) (lf 63051) (lf 63051)) (lf 17347436095)) (node (node (lf 8141337) (lf 66123816) (lf 8141337) (lf 8141337)) (node (lf 104131) (lf 8175849306094600) (lf 104131) (lf 104131)) (lf 30726757) (lf 199979))) (node (node (node (lf 10228231) (lf 205711) (lf 10228231) (lf 10228231)) (node (lf 8468059663) (lf 27702369356) (lf 8468059663) (lf 8468059663)) (node (lf 5984586550283113484) (lf 7329639273875476) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 12885122300288046)) (node (node (lf 10615529999) (lf 20438855696) (lf 10615529999) (lf 10615529999)) (node (lf 15717386773) (lf 16247770109988) (lf 15717386773) (lf 15717386773)) (node (lf 6128983214411523092) (lf 8597928093448228) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 64868023)) (node (node (lf 28628560517) (lf 48788508) (lf 28628560517) (lf 28628560517)) (node (lf 8809175004828826) (lf 5779876012365832) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128667) (lf 8599304362041394) (lf 128667) (lf 128667)) (lf 9024755801373886)) (node (node (lf 91811) (lf 48846906) (lf 91811) (lf 91811)) (node (lf 7473132551373956) (lf 5850795049756684) (lf 7473132551373956) (lf 7473132551373956)) (lf 8601235784829092) (lf 212283))) (node (node (node (lf 4758337232222555140) (lf 212349) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 45960847) (lf 66649184) (lf 45960847) (lf 45960847)) (node (lf 8318658068976780) (lf 7330601346556948) (lf 8318658068976780) (lf 8318658068976780)) (lf 67493585)) (node (node (lf 7259957204161670) (lf 45162512) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32930876053) (lf 14527771484202) (lf 32930876053) (lf 32930876053)) (node (lf 60951) (lf 6626366559638566) (lf 60951) (lf 60951)) (lf 66451179)) (node (node (lf 48053911) (lf 45169694) (lf 48053911) (lf 48053911)) (node (lf 33872508076) (lf 6274106492733448) (lf 33872508076) (lf 33872508076)) (node (lf 65119) (lf 8388199470112828) (lf 65119) (lf 65119)) (lf 209815)) (node (node (lf 5299825134215644166) (lf 27426068526) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 14112033289) (lf 9019450145661964) (lf 14112033289) (lf 14112033289)) (lf 16267922985) (lf 216393))))) (node (node (node (node (node (lf 5637) (lf 210255) (lf 5637) (lf 5637)) (node (lf 15829952974498) (lf 34136980526) (lf 15829952974498) (lf 15829952974498)) (node (lf 5912387943877871624) (lf 8386818638116876) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 12673603213496360)) (node (node (lf 20573393541) (lf 211867) (lf 20573393541) (lf 20573393541)) (node (lf 23533014671) (lf 34124394592) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853485732934) (lf 7331288541329428) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 121553)) (node (node (lf 4464141) (lf 24465402896) (lf 4464141) (lf 4464141)) (node (lf 10915272581735462) (lf 17620550615082) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 126681) (lf 6697972254930982) (lf 126681) (lf 126681)) (lf 65922747)) (node (node (lf 40185481) (lf 8948808938970142) (lf 40185481) (lf 40185481)) (node (lf 8471211551) (lf 8385168833792008) (lf 8471211551) (lf 8471211551)) (node (lf 6345578553394901072) (lf 8390123615475772) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 198925))) (node (node (node (lf 83595) (lf 214359) (lf 83595) (lf 83595)) (node (lf 5372024291182003210) (lf 7473129837336628) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8177095005538440) (lf 9018488341415950) (lf 8177095005538440) (lf 8177095005538440)) (lf 121453)) (node (node (lf 53287563) (lf 88227) (lf 53287563) (lf 53287563)) (node (lf 15450533427) (lf 16246153205772) (lf 15450533427) (lf 15450533427)) (node (lf 13040393801) (lf 9023986704902164) (lf 13040393801) (lf 13040393801)) (lf 16271074901)) (node (node (lf 54862477) (lf 23393754136) (lf 54862477) (lf 54862477)) (node (lf 93364) (lf 17617452574268) (lf 93364) (lf 93364)) (node (lf 23374361) (lf 9023576803957798) (lf 23374361) (lf 23374361)) (lf 34560400061)) (node (node (lf 16005645) (lf 34136456232) (lf 16005645) (lf 16005645)) (node (lf 34275683999) (lf 8175024672367624) (lf 34275683999) (lf 34275683999)) (lf 124651) (lf 202021))) (node (node (node (lf 43324037) (lf 202089) (lf 43324037) (lf 43324037)) (node (lf 45435533) (lf 48807994) (lf 45435533) (lf 45435533)) (node (lf 105037) (lf 9020275047824398) (lf 105037) (lf 105037)) (lf 62233261)) (node (node (lf 27560059533) (lf 55658068) (lf 27560059533) (lf 27560059533)) (node (lf 8527424342803602) (lf 14522665423892) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 54891153) (lf 9018903611069476) (lf 54891153) (lf 54891153)) (lf 16868812368052)) (node (node (lf 11422413333) (lf 27425544220) (lf 11422413333) (lf 11422413333)) (node (lf 33738290867) (lf 17620560576592) (lf 33738290867) (lf 33738290867)) (node (lf 113355) (lf 8319477576945706) (lf 113355) (lf 113355)) (lf 6885977045520137278)) (node (node (lf 7614993) (lf 31506472) (lf 7614993) (lf 7614993)) (node (lf 5840188786643076100) (lf 8388192490790920) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 26511909) (lf 213295))) (node (node (node (lf 52236935) (lf 207221) (lf 52236935) (lf 52236935)) (node (lf 14910508559) (lf 34144844876) (lf 14910508559) (lf 14910508559)) (node (lf 29717011141) (lf 6626089265810452) (lf 29717011141) (lf 29717011141)) (lf 66969319)) (node (node (lf 27821153931) (lf 14038120544272) (lf 27821153931) (lf 27821153931)) (node (lf 64318131) (lf 15349719791654) (lf 64318131) (lf 64318131)) (node (lf 8600134121530564) (lf 8177090014781476) (lf 8600134121530564) (lf 8600134121530564)) (lf 13238136269760600)) (node (node (lf 7471476828873860) (lf 55617564) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16793237045) (lf 9016838268655624) (lf 16793237045) (lf 16793237045)) (node (lf 25475613) (lf 8175856285416508) (lf 25475613) (lf 25475613)) (lf 17347441249)) (node (node (lf 24338844293) (lf 88160) (lf 24338844293) (lf 24338844293)) (node (lf 54366919) (lf 6274107029604364) (lf 54366919) (lf 54366919)) (lf 62771943) (lf 201023)))) (node (node (node (node (lf 9739) (lf 218447) (lf 9739) (lf 9739)) (node (lf 5513169417) (lf 17340694577198) (lf 5513169417) (lf 5513169417)) (node (lf 28104298121) (lf 8177086793555980) (lf 28104298121) (lf 28104298121)) (lf 120427)) (node (node (lf 13763258682500) (lf 219519) (lf 13763258682500) (lf 13763258682500)) (node (lf 32128196263) (lf 15352396292104) (lf 32128196263) (lf 32128196263)) (node (lf 6020685853350202382) (lf 9020138414176276) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 17624191848656)) (node (node (lf 21242383) (lf 27418204176) (lf 21242383) (lf 21242383)) (node (lf 48064167) (lf 17622163324978) (lf 48064167) (lf 48064167)) (node (lf 108183) (lf 8316453383075878) (lf 108183) (lf 108183)) (lf 17346914877)) (node (node (lf 56963721) (lf 25005945886) (lf 56963721) (lf 56963721)) (node (lf 17062196767) (lf 6274243931687944) (lf 17062196767) (lf 17062196767)) (node (lf 54887) (lf 9023992073611324) (lf 54887) (lf 54887)) (lf 208141))) (node (node (node (lf 68101) (lf 207763) (lf 68101) (lf 68101)) (node (lf 6556273527833738) (lf 26891292726) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 104011) (lf 9018625780370446) (lf 104011) (lf 104011)) (lf 25028547102796)) (node (node (lf 7118946179815563) (lf 51207214) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 5516420955041973266) (lf 17620542750732) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 10891858449) (lf 6907566392101924) (lf 10891858449) (lf 10891858449)) (lf 16271059509)) (node (node (lf 13380115) (lf 39895064) (lf 13380115) (lf 13380115)) (node (lf 95803) (lf 15352410447934) (lf 95803) (lf 95803)) (node (lf 31765017) (lf 6697972791801898) (lf 31765017) (lf 31765017)) (lf 9024618900871388)) (node (node (lf 16530959) (lf 48788520) (lf 16530959) (lf 16530959)) (node (lf 17480431525022) (lf 7331286930716680) (lf 17480431525022) (lf 17480431525022)) (lf 124579) (lf 197927))) (node (node (node (lf 51714693) (lf 200045) (lf 51714693) (lf 51714693)) (node (lf 62216845) (lf 27432884296) (lf 62216845) (lf 62216845)) (node (lf 14649955853) (lf 9023161265868814) (lf 14649955853) (lf 14649955853)) (lf 8882779749193900)) (node (node (lf 7189451020506244) (lf 99936) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 15719492147) (lf 16246155302932) (lf 15719492147) (lf 15719492147)) (node (lf 108227) (lf 8597240898675748) (lf 108227) (lf 108227)) (lf 33354359)) (node (node (lf 4974933052512019460) (lf 12805191785500) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25684694683) (lf 17623383081064) (lf 25684694683) (lf 25684694683)) (node (lf 128735) (lf 7331292567861298) (lf 128735) (lf 128735)) (lf 34291445439)) (node (node (lf 18979) (lf 17488603052072) (lf 18979) (lf 18979)) (node (lf 30789702341) (lf 9023160460562440) (lf 30789702341) (lf 30789702341)) (lf 61196965) (lf 220463))) (node (node (node (lf 43855495) (lf 214393) (lf 43855495) (lf 43855495)) (node (lf 10633247847107598) (lf 34145369166) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 31867640517) (lf 9018626585676820) (lf 31867640517) (lf 31867640517)) (lf 62758575)) (node (node (lf 27824824975) (lf 21244165136) (lf 27824824975) (lf 27824824975)) (node (lf 49638053) (lf 16385209588774) (lf 49638053) (lf 49638053)) (node (lf 8600133718083732) (lf 8319476771639332) (lf 8600133718083732) (lf 8600133718083732)) (lf 128635)) (node (node (lf 40185491) (lf 66649116) (lf 40185491) (lf 40185491)) (node (lf 11126790997698588) (lf 9016975707610120) (lf 11126790997698588) (lf 11126790997698588)) (node (lf 24418845) (lf 7331843665856572) (lf 24418845) (lf 24418845)) (lf 197891)) (node (node (lf 15691169481860) (lf 14045661927496) (lf 15691169481860) (lf 15691169481860)) (node (lf 54365831) (lf 9018488072980492) (lf 54365831) (lf 54365831)) (lf 64872167) (lf 200005)))) (node (node (node (node (lf 75397) (lf 206161) (lf 75397) (lf 75397)) (node (lf 20354934524936) (lf 8954171205679150) (lf 20354934524936) (lf 20354934524936)) (node (lf 28104297097) (lf 9023573314296844) (lf 28104297097) (lf 28104297097)) (lf 62773995)) (node (node (lf 71179) (lf 37783056) (lf 71179) (lf 71179)) (node (lf 89773) (lf 14521858017292) (lf 89773) (lf 89773)) (node (lf 7825252091006094) (lf 8388194101403668) (lf 7825252091006094) (lf 7825252091006094)) (lf 65923827)) (node (node (lf 21242377) (lf 37810192) (lf 21242377) (lf 21242377)) (node (lf 50163351) (lf 15972898492476) (lf 50163351) (lf 50163351)) (node (lf 126663) (lf 8175853332626470) (lf 126663) (lf 126663)) (lf 6849983639570135100)) (node (node (lf 5082103138604557322) (lf 27690310686) (lf 5082103138604557322) (lf 5082103138604557322)) (node (lf 17062190623) (lf 8385306272746504) (lf 17062190623) (lf 17062190623)) (node (lf 120549) (lf 8390126299830352) (lf 120549) (lf 120549)) (lf 202005))) (node (node (node (lf 5511685) (lf 217441) (lf 5511685) (lf 5511685)) (node (lf 8245948290253962) (lf 47759414) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 20747787) (lf 7330600541250574) (lf 20747787) (lf 20747787)) (lf 66444011)) (node (node (lf 4830534739116168196) (lf 47793718) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 25146254995) (lf 15347297571854) (lf 25146254995) (lf 25146254995)) (node (lf 28105874121) (lf 8385310030842916) (lf 28105874121) (lf 28105874121)) (lf 34021435093)) (node (node (lf 47000211) (lf 7472851201331224) (lf 47000211) (lf 47000211)) (node (lf 8202774043) (lf 16797532743742) (lf 8202774043) (lf 8202774043)) (node (lf 47691) (lf 8386822664648746) (lf 47691) (lf 47691)) (lf 8918858818762940)) (node (node (lf 15281266963598) (lf 55617576) (lf 15281266963598) (lf 15281266963598)) (node (lf 36419) (lf 8597924335351816) (lf 36419) (lf 36419)) (lf 30724709) (lf 208167))) (node (node (node (lf 6907426824589445) (lf 197999) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8468059687) (lf 52490312) (lf 8468059687) (lf 8468059687)) (node (lf 14649952781) (lf 6274108103346196) (lf 14649952781) (lf 14649952781)) (lf 17074789935)) (node (node (lf 73231) (lf 66668158) (lf 73231) (lf 73231)) (node (lf 8201194005) (lf 14522669618212) (lf 8201194005) (lf 8201194005)) (node (lf 15725791765) (lf 8175715625236516) (lf 15725791765) (lf 15725791765)) (lf 64874167)) (node (node (lf 28628560531) (lf 14180391872540) (lf 28628560531) (lf 28628560531)) (node (lf 6697975103968410) (lf 17623919951980) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 108187) (lf 9020142440708146) (lf 108187) (lf 108187)) (lf 9024756340350142)) (node (node (lf 84643) (lf 47274036) (lf 84643) (lf 84643)) (node (lf 30791801541) (lf 9023985094289416) (lf 30791801541) (lf 30791801541)) (lf 64342725) (lf 210231))) (node (node (node (lf 5507387911) (lf 199555) (lf 5507387911) (lf 5507387911)) (node (lf 45962895) (lf 34146942036) (lf 45962895) (lf 45962895)) (node (lf 8318658068976836) (lf 8385582761268244) (lf 8318658068976836) (lf 8318658068976836)) (lf 122605)) (node (node (lf 27824823943) (lf 14038120550416) (lf 27824823943) (lf 27824823943)) (node (lf 64318117) (lf 14525355555882) (lf 64318117) (lf 64318117)) (node (lf 45591) (lf 8601226628356132) (lf 45591) (lf 45591)) (lf 32298555)) (node (node (lf 41758355) (lf 17344721098780) (lf 41758355) (lf 41758355)) (node (lf 34006723245) (lf 8384069322156040) (lf 34006723245) (lf 34006723245)) (node (lf 66435789) (lf 9020693538703420) (lf 66435789) (lf 66435789)) (lf 203659)) (node (node (lf 7392742919) (lf 8878992097569838) (lf 7392742919) (lf 7392742919)) (node (lf 14112034313) (lf 9018625511934988) (lf 14112034313) (lf 14112034313)) (lf 60657319) (lf 211273)))) (node (node (node (node (lf 75399) (lf 217429) (lf 75399) (lf 75399)) (node (lf 10488934797427722) (lf 47235124) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 29180138121) (lf 5851894829828110) (lf 29180138121) (lf 29180138121)) (lf 62772907)) (node (node (lf 11279883) (lf 99868) (lf 11279883) (lf 11279883)) (node (lf 91699) (lf 14525079255052) (lf 91699) (lf 91699)) (node (lf 107089) (lf 8600949602963476) (lf 107089) (lf 107089)) (lf 65922739)) (node (node (lf 28089589385) (lf 12527360030744) (lf 28089589385) (lf 28089589385)) (node (lf 25683650215) (lf 16792815707708) (lf 25683650215) (lf 25683650215)) (node (lf 111193) (lf 9021515219640358) (lf 111193) (lf 111193)) (lf 34560407285)) (node (node (lf 49100435) (lf 33864349726) (lf 49100435) (lf 49100435)) (node (lf 25684696735) (lf 8174474916549640) (lf 25684696735) (lf 25684696735)) (node (lf 120551) (lf 9023586199198828) (lf 120551) (lf 120551)) (lf 212253))) (node (node (node (lf 18098693) (lf 202083) (lf 18098693) (lf 18098693)) (node (lf 62216875) (lf 26892341306) (lf 62216875) (lf 62216875)) (node (lf 61710027) (lf 8175712672446478) (lf 61710027) (lf 61710027)) (lf 66444005)) (node (node (lf 9434638162336260) (lf 52512328) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 6556824359486610) (lf 16247764342798) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 54894225) (lf 7330053738222628) (lf 54894225) (lf 54894225)) (lf 34021419701)) (node (node (lf 76309) (lf 26862440476) (lf 76309) (lf 76309)) (node (lf 5660817894048289818) (lf 16795923703876) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 63003) (lf 9020691122784298) (lf 63003) (lf 63003)) (lf 6886012574028586078)) (node (node (lf 8141329) (lf 66649128) (lf 8141329) (lf 8141329)) (node (lf 100933) (lf 9020274242518024) (lf 100933) (lf 100933)) (lf 28625477) (lf 203051))) (node (node (node (lf 10231303) (lf 209263) (lf 10231303) (lf 10231303)) (node (lf 14914706987) (lf 28507678796) (lf 14914706987) (lf 14914706987)) (node (lf 28105348805) (lf 8314801699702804) (lf 28105348805) (lf 28105348805)) (lf 12886153764576302)) (node (node (lf 10615537167) (lf 19337852944) (lf 10615537167) (lf 10615537167)) (node (lf 10844766129644564) (lf 16385209064484) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 32940337861) (lf 9020140561659940) (lf 32940337861) (lf 32940337861)) (lf 17487962426550)) (node (node (lf 28635902613) (lf 17479744648220) (lf 28635902613) (lf 28635902613)) (node (lf 8809037429298330) (lf 6272457225279496) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 8811378329097370) (lf 9021516830253106) (lf 8811378329097370) (lf 8811378329097370)) (lf 8989227831901374)) (node (node (lf 84517) (lf 52516936) (lf 84517) (lf 84517)) (node (lf 8036082504795268) (lf 6624851241478156) (lf 8036082504795268) (lf 8036082504795268)) (lf 118375) (lf 215355))) (node (node (node (lf 4758337233296296964) (lf 213919) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 62742183) (lf 66123896) (lf 62742183) (lf 62742183)) (node (lf 8318657665534092) (lf 8315763772384276) (lf 8318657665534092) (lf 8318657665534092)) (lf 131823)) (node (node (lf 7259959083474570) (lf 6556269740055568) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8597930391455892) (lf 15971283161130) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 6165082517612825622) (lf 8174478943081510) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66451131)) (node (node (lf 48049799) (lf 6415534129699870) (lf 48049799) (lf 48049799)) (node (lf 17342724139180) (lf 6625950216243208) (lf 17342724139180) (lf 17342724139180)) (node (lf 114383) (lf 9021518172430396) (lf 114383) (lf 114383)) (lf 220075)) (node (node (lf 5299825683971458054) (lf 27694505006) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14114132489) (lf 6909074999375884) (lf 14114132489) (lf 14114132489)) (lf 16267921961) (lf 211277))))) (node (node (node (node (node (lf 9733) (lf 213327) (lf 9733) (lf 9733)) (node (lf 15828877395078) (lf 14042152343598) (lf 15828877395078) (lf 15828877395078)) (node (lf 28104298181) (lf 9020137340434444) (lf 28104298181) (lf 28104298181)) (lf 61198025)) (node (node (lf 27017941637) (lf 213375) (lf 27017941637) (lf 27017941637)) (node (lf 32123999911) (lf 14522662278152) (lf 32123999911) (lf 32123999911)) (node (lf 6020121941324106766) (lf 8175713477752852) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 131817)) (node (node (lf 10876100109) (lf 25002275856) (lf 10876100109) (lf 10876100109)) (node (lf 10915271640894486) (lf 15349722937394) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 111255) (lf 6909078489036838) (lf 111255) (lf 111255)) (lf 65918651)) (node (node (lf 40184457) (lf 24200636446) (lf 40184457) (lf 40184457)) (node (lf 17062196791) (lf 8596275067897864) (lf 17062196791) (lf 17062196791)) (node (lf 52837) (lf 8601229849581628) (lf 52837) (lf 52837)) (lf 199949))) (node (node (node (lf 83603) (lf 210267) (lf 83603) (lf 83603)) (node (lf 25144679083) (lf 14180396604468) (lf 25144679083) (lf 25144679083)) (node (lf 8177644761352328) (lf 6626088460504078) (lf 8177644761352328) (lf 8177644761352328)) (lf 16805844557)) (node (node (lf 44899979) (lf 100012) (lf 44899979) (lf 44899979)) (node (lf 5514450355327091730) (lf 16247763818508) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 10892382737) (lf 5992772710976548) (lf 10892382737) (lf 10892382737)) (lf 16808995413)) (node (node (lf 54862473) (lf 24467500056) (lf 54862473) (lf 54862473)) (node (lf 47802520) (lf 17620555333692) (lf 47802520) (lf 47802520)) (node (lf 25473609) (lf 6626916852327466) (lf 25473609) (lf 25473609)) (lf 34021431997)) (node (node (lf 8194894349) (lf 45636648) (lf 8194894349) (lf 8194894349)) (node (lf 34275679903) (lf 8597237140579336) (lf 34275679903) (lf 34275679903)) (lf 120515) (lf 204069))) (node (node (node (lf 51712645) (lf 207209) (lf 51712645) (lf 51712645)) (node (lf 62216869) (lf 48820282) (lf 62216869) (lf 62216869)) (node (lf 10891859525) (lf 9020687364687886) (lf 10891859525) (lf 10891859525)) (lf 34019330765)) (node (node (lf 27560057477) (lf 49187) (lf 27560057477) (lf 27560057477)) (node (lf 92725) (lf 14525081352212) (lf 92725) (lf 92725)) (node (lf 14390073069712) (lf 6626916047021092) (lf 14390073069712) (lf 14390073069712)) (lf 8883330578753716)) (node (node (lf 11416119813) (lf 27693980700) (lf 11416119813) (lf 11416119813)) (node (lf 25684698795) (lf 16248993536104) (lf 25684698795) (lf 25684698795)) (node (lf 128733) (lf 8390121199556650) (lf 128733) (lf 128733)) (lf 34560931519)) (node (node (lf 25442841) (lf 33855422504) (lf 25442841) (lf 25442841)) (node (lf 5840189336398889988) (lf 8599298724896776) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 62247653) (lf 215343))) (node (node (node (lf 39657095) (lf 203659) (lf 39657095) (lf 39657095)) (node (lf 14914706959) (lf 54050894) (lf 14914706959) (lf 14914706959)) (node (lf 31864494789) (lf 7329776712829972) (lf 31864494789) (lf 31864494789)) (lf 62770895)) (node (node (lf 21378702983) (lf 14175560022032) (lf 21378702983) (lf 21378702983)) (node (lf 32932981427) (lf 15349988228134) (lf 32932981427) (lf 32932981427)) (node (lf 7755433910044820) (lf 8388196248887332) (lf 7755433910044820) (lf 7755433910044820)) (lf 13237654830239832)) (node (node (lf 14592727393412) (lf 49180) (lf 14592727393412) (lf 14592727393412)) (node (lf 16793237021) (lf 6624438387743752) (lf 16793237021) (lf 16793237021)) (node (lf 24422989) (lf 8316593774820412) (lf 24422989) (lf 24422989)) (lf 17346916961)) (node (node (lf 30783392389) (lf 88184) (lf 30783392389) (lf 30783392389)) (node (lf 60658375) (lf 6625950753114124) (lf 60658375) (lf 60658375)) (lf 64869095) (lf 209815)))) (node (node (node (node (lf 4650039322884967428) (lf 221519) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14103629349) (lf 17478134054958) (lf 14103629349) (lf 14103629349)) (node (lf 31325523593) (lf 9021511729979404) (lf 31325523593) (lf 31325523593)) (lf 29153899)) (node (node (lf 13764332424324) (lf 19344930832) (lf 13764332424324) (lf 13764332424324)) (node (lf 32123997839) (lf 17620541702152) (lf 32123997839) (lf 32123997839)) (node (lf 27836386959) (lf 9020275853130772) (lf 27836386959) (lf 27836386959)) (lf 124531)) (node (node (lf 4463113) (lf 27686640656) (lf 4463113) (lf 4463113)) (node (lf 48064151) (lf 15349993995324) (lf 48064151) (lf 48064151)) (node (lf 114375) (lf 8386822127777830) (lf 114375) (lf 114375)) (lf 17346910781)) (node (node (lf 14863981684872) (lf 8949633572697118) (lf 14863981684872) (lf 14863981684872)) (node (lf 8470158879) (lf 6626087655197704) (lf 8470158879) (lf 8470158879)) (node (lf 58987) (lf 9023442586228798) (lf 58987) (lf 58987)) (lf 206095))) (node (node (node (lf 3412485) (lf 211297) (lf 3412485) (lf 3412485)) (node (lf 8245948290520738) (lf 27428165686) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 20748875) (lf 6626363338413070) (lf 20748875) (lf 20748875)) (lf 25030561158220)) (node (node (lf 72205) (lf 47269428) (lf 72205) (lf 72205)) (node (lf 5516420955310408722) (lf 15346492262414) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 13040392721) (lf 7329778860313636) (lf 13040392721) (lf 13040392721)) (lf 16807930421)) (node (node (lf 7089683) (lf 39907352) (lf 7089683) (lf 7089683)) (node (lf 8471737907) (lf 15972899016766) (lf 8471737907) (lf 8471737907)) (node (lf 56994505) (lf 7331291494119466) (lf 56994505) (lf 56994505)) (lf 9024618900871356)) (node (node (lf 25677346447) (lf 52465704) (lf 25677346447) (lf 25677346447)) (node (lf 17480430476446) (lf 8175711867140104) (lf 17480430476446) (lf 17480430476446)) (lf 8530729332999330) (lf 200999))) (node (node (node (lf 43330181) (lf 203117) (lf 43330181) (lf 43330181)) (node (lf 31855037069) (lf 27701320776) (lf 31855037069) (lf 31855037069)) (node (lf 14651005509) (lf 8390117441460238) (lf 14651005509) (lf 14651005509)) (lf 122479)) (node (node (lf 14041896524426) (lf 83576) (lf 14041896524426) (lf 14041896524426)) (node (lf 7126927893) (lf 16795911120916) (lf 7126927893) (lf 7126927893)) (node (lf 124627) (lf 9019453366887460) (lf 124627) (lf 124627)) (lf 31780407)) (node (node (lf 4974933053048890372) (lf 45636636) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 33738815147) (lf 16386969361516) (lf 33738815147) (lf 33738815147)) (node (lf 114331) (lf 8316454993688626) (lf 114331) (lf 114331)) (lf 34291441343)) (node (node (lf 20003) (lf 12392904812590) (lf 20003) (lf 20003)) (node (lf 27567426181) (lf 8601222870259720) (lf 27567426181) (lf 27567426181)) (lf 64346853) (lf 197939))) (node (node (node (lf 52252295) (lf 215971) (lf 52252295) (lf 52252295)) (node (lf 5444222897720151054) (lf 55623764) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 29715958413) (lf 6907839122527252) (lf 29715958413) (lf 29715958413)) (lf 34288279215)) (node (node (lf 23529856651) (lf 11976528384016) (lf 23529856651) (lf 23529856651)) (node (lf 49638037) (lf 17622160179238) (lf 49638037) (lf 49638037)) (node (lf 45651) (lf 8389845516341284) (lf 45651) (lf 45651)) (lf 33356411)) (node (node (lf 41759383) (lf 14045636759580) (lf 41759383) (lf 41759383)) (node (lf 25416264365) (lf 5991532002289672) (lf 25416264365) (lf 25416264365)) (node (lf 32815645) (lf 8176268602279996) (lf 32815645) (lf 32815645)) (lf 199555)) (node (node (lf 15692243223684) (lf 8878854658615342) (lf 15692243223684) (lf 15692243223684)) (node (lf 60657287) (lf 6274244468558860) (lf 60657287) (lf 60657287)) (lf 62770887) (lf 202053)))) (node (node (node (node (lf 83589) (lf 211285) (lf 83589) (lf 83589)) (node (lf 87595) (lf 25011713076) (lf 87595) (lf 87595)) (node (lf 31329718981) (lf 9023985631160332) (lf 31329718981) (lf 31329718981)) (lf 62248619)) (node (node (lf 3938827) (lf 51191824) (lf 3938827) (lf 3938827)) (node (lf 89745) (lf 11426245397516) (lf 89745) (lf 89745)) (node (lf 8389164252632206) (lf 8599300335509524) (lf 8389164252632206) (lf 8389164252632206)) (lf 64349875)) (node (node (lf 19499129481) (lf 33860679696) (lf 19499129481) (lf 19499129481)) (node (lf 64847543) (lf 16246165788732) (lf 64847543) (lf 64847543)) (node (lf 102039) (lf 8176265649489958) (lf 102039) (lf 102039)) (lf 6849983639568037948)) (node (node (lf 41760403) (lf 28495620126) (lf 41760403) (lf 41760403)) (node (lf 11192967450090526) (lf 9018624975064072) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 124645) (lf 9023445002147920) (lf 124645) (lf 124645)) (lf 205077))) (node (node (node (lf 9705989) (lf 218465) (lf 9705989) (lf 9705989)) (node (lf 45438629) (lf 47771702) (lf 45438629) (lf 45438629)) (node (lf 54368971) (lf 9019450414097422) (lf 54368971) (lf 54368971)) (lf 62248653)) (node (node (lf 9434636550935556) (lf 51211318) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32662447763) (lf 15349713500174) (lf 32662447763) (lf 32662447763)) (node (lf 54894285) (lf 9018628733160484) (lf 54894285) (lf 54894285)) (lf 34021435061)) (node (node (lf 47001235) (lf 41434140) (lf 47001235) (lf 47001235)) (node (lf 16524801587) (lf 17622166470718) (lf 16524801587) (lf 16524801587)) (node (lf 63069) (lf 9020141366966314) (lf 63069) (lf 63069)) (lf 9024618093459644)) (node (node (lf 15281266961550) (lf 49192) (lf 15281266961550) (lf 15281266961550)) (node (lf 101059) (lf 9020136803563528) (lf 101059) (lf 101059)) (lf 27576901) (lf 216361))) (node (node (node (lf 69127) (lf 201071) (lf 69127) (lf 69127)) (node (lf 6319525391) (lf 33875359816) (lf 6319525391) (lf 6319525391)) (node (lf 5984586550283113540) (lf 6625951826855956) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 12886153764588622)) (node (node (lf 6316368399) (lf 66684542) (lf 6316368399) (lf 6316368399)) (node (lf 15719492133) (lf 15349719267364) (lf 15719492133) (lf 15719492133)) (node (lf 6128983214411523140) (lf 8316453114640420) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66973415)) (node (node (lf 28635900563) (lf 17478939338780) (lf 28635900563) (lf 28635900563)) (node (lf 8809175004832938) (lf 17624990548084) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128715) (lf 8316592432643122) (lf 128715) (lf 128715)) (lf 9024756340341950)) (node (node (lf 85667) (lf 17341512480820) (lf 85667) (lf 85667)) (node (lf 28642216581) (lf 6624438924614668) (lf 28642216581) (lf 28642216581)) (lf 64342693) (lf 213303))) (node (node (node (lf 9808650761) (lf 201607) (lf 9808650761) (lf 9808650761)) (node (lf 62742187) (lf 61536) (lf 62742187) (lf 62742187)) (node (lf 7754883078391948) (lf 9018901463585812) (lf 7754883078391948) (lf 7754883078391948)) (lf 67493609)) (node (node (lf 27829026447) (lf 14175560028176) (lf 27829026447) (lf 27829026447)) (node (lf 64318101) (lf 15349989276714) (lf 64318101) (lf 64318101)) (node (lf 60999) (lf 9023576535522340) (lf 60999) (lf 60999)) (lf 66976507)) (node (node (lf 48049811) (lf 17345794844700) (lf 48049811) (lf 48049811)) (node (lf 25416001708) (lf 5851894024521736) (lf 25416001708) (lf 25416001708)) (node (lf 49759) (lf 8177093236006972) (lf 49759) (lf 49759)) (lf 206083)) (node (node (lf 7394315783) (lf 25010140206) (lf 7394315783) (lf 7394315783)) (node (lf 14114132549) (lf 9018900389843980) (lf 14114132549) (lf 14114132549)) (lf 8671741968485542) (lf 213321)))) (node (node (node (node (lf 83591) (lf 218453) (lf 83591) (lf 83591)) (node (lf 10492234943714850) (lf 47247412) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 31327621769) (lf 5992632319232014) (lf 31327621769) (lf 31327621769)) (lf 65918635)) (node (node (lf 37558923) (lf 42810398) (lf 37558923) (lf 37558923)) (node (lf 7933291059) (lf 14525347691532) (lf 7933291059) (lf 7933291059)) (node (lf 10892384841) (lf 8601224480872468) (lf 10892384841) (lf 10892384841)) (lf 8813030826419378)) (node (node (lf 54862479) (lf 39860248) (lf 54862479) (lf 54862479)) (node (lf 8668436843023510) (lf 16795921606716) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473621) (lf 8389845784776742) (lf 25473621) (lf 25473621)) (lf 34023008957)) (node (node (lf 49100427) (lf 34132786206) (lf 49100427) (lf 49100427)) (node (lf 34275686063) (lf 9018899852973064) (lf 34275686063) (lf 34275686063)) (node (lf 124647) (lf 9023998784497774) (lf 124647) (lf 124647)) (lf 220445))) (node (node (node (lf 18106885) (lf 207203) (lf 18106885) (lf 18106885)) (node (lf 31855040165) (lf 27429214266) (lf 31855040165) (lf 31855040165)) (node (lf 54367883) (lf 8316450161850382) (lf 54367883) (lf 54367883)) (lf 62245581)) (node (node (lf 27552717451) (lf 52528712) (lf 27552717451) (lf 27552717451)) (node (lf 8527424343074466) (lf 16385203297294) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 54893257) (lf 8174478674646052) (lf 54893257) (lf 54893257)) (lf 17350255036628)) (node (node (lf 11416119827) (lf 27400359964) (lf 11416119827) (lf 11416119827)) (node (lf 25685227187) (lf 17620557430852) (lf 25685227187) (lf 25685227187)) (node (lf 6237280849675981850) (lf 8317828309491754) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 6886012574028577854)) (node (node (lf 25443869) (lf 14045636759592) (lf 25443869) (lf 25443869)) (node (lf 11428729413) (lf 7331836686534664) (lf 11428729413) (lf 11428729413)) (lf 28625445) (lf 207147))) (node (node (node (lf 37556871) (lf 218023) (lf 37556871) (lf 37556871)) (node (lf 14910510607) (lf 53526604) (lf 14910510607) (lf 14910510607)) (node (lf 31863445189) (lf 8596276678510612) (lf 31863445189) (lf 31863445189)) (lf 12886153763527726)) (node (node (lf 4865508142411944966) (lf 23123212304) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 49638067) (lf 17620549042212) (lf 49638067) (lf 49638067)) (node (lf 29181184661) (lf 8175853064191012) (lf 29181184661) (lf 29181184661)) (lf 17345866345)) (node (node (lf 28635900549) (lf 52465692) (lf 28635900549) (lf 28635900549)) (node (lf 8809174868251802) (lf 6624300948789256) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 25475669) (lf 8601228507404338) (lf 25475669) (lf 25475669)) (lf 131713)) (node (node (lf 10277415441155076) (lf 53565516) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 8036632260609156) (lf 8595176093132812) (lf 8036632260609156) (lf 8036632260609156)) (lf 29151847) (lf 219451))) (node (node (node (lf 20573393543) (lf 215421) (lf 20573393543) (lf 20573393543)) (node (lf 50159247) (lf 66649208) (lf 50159247) (lf 50159247)) (node (lf 8318658068973708) (lf 8597238751192084) (lf 8318658068973708) (lf 8318658068973708)) (lf 122577)) (node (node (lf 7259959083474566) (lf 23391656976) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 93751) (lf 16246161070122) (lf 93751) (lf 93751)) (node (lf 111315) (lf 9018903879504934) (lf 111315) (lf 111315)) (lf 66975475)) (node (node (lf 78361) (lf 6556271619103774) (lf 78361) (lf 78361)) (node (lf 33872505004) (lf 6696318960945160) (lf 33872505004) (lf 33872505004)) (node (lf 130783) (lf 8319479992864828) (lf 130783) (lf 130783)) (lf 198921)) (node (node (lf 5299825684776764422) (lf 45662254) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5912387943877872708) (lf 7331287467587596) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 16267907625) (lf 212301))))) (node (node (node (node (node (lf 34309) (lf 215375) (lf 34309) (lf 34309)) (node (lf 15829951136902) (lf 8951010109725742) (lf 15829951136902) (lf 15829951136902)) (node (lf 31325523653) (lf 9020274779388940) (lf 31325523653) (lf 31325523653)) (lf 61197001)) (node (node (lf 27017945737) (lf 215423) (lf 27017945737) (lf 27017945737)) (node (lf 32123999887) (lf 15349711927304) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732878) (lf 8316450967156756) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 119505)) (node (node (lf 4464137) (lf 8949631693648912) (lf 4464137) (lf 4464137)) (node (lf 10915272581729302) (lf 15349991373874) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 108231) (lf 7331290957248550) (lf 108231) (lf 108231)) (lf 129661)) (node (node (lf 29165431433) (lf 6556821374921758) (lf 29165431433) (lf 29165431433)) (node (lf 8471207455) (lf 9018487536109576) (lf 8471207455) (lf 8471207455)) (node (lf 54885) (lf 9023442317793340) (lf 54885) (lf 54885)) (lf 203021))) (node (node (node (lf 99987) (lf 212315) (lf 99987) (lf 99987)) (node (lf 25144153739) (lf 17478939361332) (lf 25144153739) (lf 25144153739)) (node (lf 8177645701663880) (lf 7329775907523598) (lf 8177645701663880) (lf 8177645701663880)) (lf 12815647313021004)) (node (node (lf 53288587) (lf 12805194150958) (lf 53288587) (lf 53288587)) (node (lf 5516420955310679586) (lf 16385202773004) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 13040393745) (lf 6626091413294116) (lf 13040393745) (lf 13040393745)) (lf 16808995381)) (node (node (lf 14313150027912) (lf 25004373016) (lf 14313150027912) (lf 14313150027912)) (node (lf 93336) (lf 17617452580412) (lf 93336) (lf 93336)) (node (lf 31769177) (lf 8315766725174314) (lf 31769177) (lf 31769177)) (lf 34021423805)) (node (node (lf 5119330265992800268) (lf 23379074088) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 13150432353438) (lf 6697968228399112) (lf 13150432353438) (lf 13150432353438)) (lf 120483) (lf 207141))) (node (node (node (lf 39131781) (lf 209257) (lf 39131781) (lf 39131781)) (node (lf 49633933) (lf 33871689786) (lf 49633933) (lf 49633933)) (node (lf 14651005515) (lf 9021511998414862) (lf 14651005515) (lf 14651005515)) (lf 34019330733)) (node (node (lf 11839114384516) (lf 83552) (lf 11839114384516) (lf 11839114384516)) (node (lf 8201201189) (lf 15349715073044) (lf 8201201189) (lf 8201201189)) (node (lf 43603) (lf 7330603494040612) (lf 43603) (lf 43603)) (lf 17350251358388)) (node (node (lf 11422415381) (lf 28499290140) (lf 11422415381) (lf 11422415381)) (node (lf 25684698779) (lf 16386432490600) (lf 25684698779) (lf 25684698779)) (node (lf 113307) (lf 9023439901874218) (lf 113307) (lf 113307)) (lf 34560929519)) (node (node (lf 25442833) (lf 34124382248) (lf 25442833) (lf 25442833)) (node (lf 5840189336935760900) (lf 9021511193108488) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 64344805) (lf 216367))) (node (node (node (lf 43851399) (lf 211321) (lf 43851399) (lf 43851399)) (node (lf 10629947297647630) (lf 54063182) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 28105345677) (lf 8174201649253396) (lf 28105345677) (lf 28105345677)) (lf 66969295)) (node (node (lf 27821153927) (lf 17336668010512) (lf 27821153927) (lf 27821153927)) (node (lf 24340417173) (lf 14315953102886) (lf 24340417173) (lf 24340417173)) (node (lf 8600134121530516) (lf 8599302482993188) (lf 8600134121530516) (lf 8600134121530516)) (lf 13238136269754456)) (node (node (lf 14430743) (lf 61468) (lf 14430743) (lf 14430743)) (node (lf 16793233949) (lf 7328125834763272) (lf 16793233949) (lf 16793233949)) (node (lf 32815701) (lf 8386962519522364) (lf 32815701) (lf 32815701)) (lf 67501821)) (node (node (lf 12392634598532) (lf 66148476) (lf 12392634598532) (lf 12392634598532)) (node (lf 52792967) (lf 7329638200133644) (lf 52792967) (lf 52792967)) (lf 61198023) (lf 222127)))) (node (node (node (node (lf 69253) (lf 201041) (lf 69253) (lf 69253)) (node (lf 14103629321) (lf 17340694589486) (lf 14103629321) (lf 14103629321)) (node (lf 29180138181) (lf 9023160997433356) (lf 29180138181) (lf 29180138181)) (lf 28628523)) (node (node (lf 13764334260870) (lf 37766672) (lf 13764334260870) (lf 13764334260870)) (node (lf 8386960790473870) (lf 17622152314888) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 32132402831) (lf 8387369467676692) (lf 32132402831) (lf 32132402831)) (lf 30729779)) (node (node (lf 10876099081) (lf 28491950096) (lf 10876099081) (lf 10876099081)) (node (lf 64843443) (lf 14526165583932) (lf 64843443) (lf 64843443)) (node (lf 126687) (lf 8597928361883686) (lf 126687) (lf 126687)) (lf 16807942717)) (node (node (lf 79387) (lf 26885001246) (lf 79387) (lf 79387)) (node (lf 17062194735) (lf 6696456399899656) (lf 17062194735) (lf 17062194735)) (node (lf 6381115388755739682) (lf 9023580830489668) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 208143))) (node (node (node (lf 9703941) (lf 213345) (lf 9703941) (lf 9703941)) (node (lf 8245123388097674) (lf 27696602166) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28088907) (lf 9018900658279438) (lf 28088907) (lf 28088907)) (lf 12815647313021004)) (node (node (lf 10342375949) (lf 51210292) (lf 10342375949) (lf 10342375949)) (node (lf 25146780339) (lf 15346760698894) (lf 25146780339) (lf 25146780339)) (node (lf 13040390673) (lf 8174203796737060) (lf 13040390673) (lf 13040390673)) (lf 6705727369736931380)) (node (node (lf 39660179) (lf 33862776856) (lf 39660179) (lf 39660179)) (node (lf 8471737899) (lf 16247776925758) (lf 8471737899) (lf 8471737899)) (node (lf 56994457) (lf 8175716430542890) (lf 56994457) (lf 56994457)) (lf 9024618900863164)) (node (node (lf 15277104901262) (lf 53516328) (lf 15277104901262) (lf 15277104901262)) (node (lf 8949980942916766) (lf 8316449356544008) (lf 8949980942916766) (lf 8949980942916766)) (lf 117349) (lf 202023))) (node (node (node (lf 51718789) (lf 207213) (lf 51718789) (lf 51718789)) (node (lf 8316454338906252) (lf 28506630216) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 10891856397) (lf 9023436143777806) (lf 10891856397) (lf 10891856397)) (lf 17074804271)) (node (node (lf 14041895736452) (lf 99960) (lf 14041895736452) (lf 14041895736452)) (node (lf 15717393957) (lf 17620544847892) (lf 15717393957) (lf 15717393957)) (node (lf 108179) (lf 6697971986495524) (lf 108179) (lf 108179)) (lf 33353271)) (node (node (lf 4974933053049678340) (lf 14179586563100) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 25145726619) (lf 16799283079276) (lf 25145726619) (lf 25145726619)) (node (lf 108235) (lf 8386823738390578) (lf 108235) (lf 108235)) (lf 34290392767)) (node (node (lf 22051) (lf 45701166) (lf 22051) (lf 22051)) (node (lf 30791799493) (lf 9023435338471432) (lf 30791799493) (lf 30791799493)) (lf 62245573) (lf 202035))) (node (node (node (lf 6977933276680327) (lf 217465) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 45962919) (lf 55636052) (lf 45962919) (lf 45962919)) (node (lf 31863442061) (lf 7330051590738964) (lf 31863442061) (lf 31863442061)) (lf 8953285932850350)) (node (node (lf 27824823947) (lf 37769232) (lf 27824823947) (lf 27824823947)) (node (lf 64322229) (lf 14523744937002) (lf 64322229) (lf 64322229)) (node (lf 45639) (lf 9023164218658852) (lf 45639) (lf 45639)) (lf 32831035)) (node (node (lf 40185479) (lf 14183613110300) (lf 40185479) (lf 40185479)) (node (lf 34006726325) (lf 6624850704607240) (lf 34006726325) (lf 34006726325)) (node (lf 58043085) (lf 8317006091683900) (lf 58043085) (lf 58043085)) (lf 201607)) (node (node (lf 85543) (lf 6556823522405422) (lf 85543) (lf 85543)) (node (lf 8106588688450694) (lf 6626088192068620) (lf 8106588688450694) (lf 8106588688450694)) (lf 62770855) (lf 206149)))) (node (node (node (node (lf 99973) (lf 212309) (lf 99973) (lf 99973)) (node (lf 7931188747) (lf 27427641396) (lf 7931188747) (lf 7931188747)) (node (lf 29178038921) (lf 5850795318192142) (lf 29178038921) (lf 29178038921)) (lf 65920747)) (node (node (lf 7084555) (lf 51195928) (lf 7084555) (lf 7084555)) (node (lf 88721) (lf 14522663326732) (lf 88721) (lf 88721)) (node (lf 8389164252630158) (lf 9021512803721236) (lf 8389164252630158) (lf 8389164252630158)) (lf 65924851)) (node (node (lf 38084237) (lf 34129116176) (lf 38084237) (lf 38084237)) (node (lf 48058007) (lf 16247776401468) (lf 48058007) (lf 48058007)) (node (lf 126615) (lf 8177090283216934) (lf 126615) (lf 126615)) (lf 6849877879488034876)) (node (node (lf 41760395) (lf 41467934) (lf 41760395) (lf 41760395)) (node (lf 25684700831) (lf 6626362533106696) (lf 25684700831) (lf 25684700831)) (node (lf 117443) (lf 9023994757965904) (lf 117443) (lf 117443)) (lf 206101))) (node (node (node (lf 18094597) (lf 220075) (lf 18094597) (lf 18094597)) (node (lf 49633963) (lf 33870641206) (lf 49633963) (lf 49633963)) (node (lf 61709003) (lf 6697969033705486) (lf 61709003) (lf 61709003)) (lf 62248621)) (node (node (lf 9434638162336266) (lf 48842298) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 25146779283) (lf 15349981936654) (lf 25146779283) (lf 25146779283)) (node (lf 28105874065) (lf 6626366291203108) (lf 28105874065) (lf 28105874065)) (lf 34021427925)) (node (node (lf 47003283) (lf 24172843036) (lf 47003283) (lf 47003283)) (node (lf 8471209515) (lf 14527778299972) (lf 8471209515) (lf 8471209515)) (node (lf 42571) (lf 8316591358901290) (lf 42571) (lf 42571)) (lf 130687)) (node (node (lf 7824008685366414) (lf 61480) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 102083) (lf 7331424369671176) (lf 102083) (lf 102083)) (lf 27576869) (lf 197931))) (node (node (node (lf 3936775) (lf 203119) (lf 3936775) (lf 3936775)) (node (lf 14910510631) (lf 34143796296) (lf 14910510631) (lf 14910510631)) (node (lf 5984022775292528652) (lf 6907426805663764) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 12886153764588590)) (node (node (lf 10611335695) (lf 14045636759587) (lf 10611335695) (lf 10611335695)) (node (lf 15719492117) (lf 15349987703844) (lf 15719492117) (lf 15719492117)) (node (lf 6128138514200037396) (lf 8386821859342372) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66973367)) (node (node (lf 24333593221) (lf 47737884) (lf 24333593221) (lf 24333593221)) (node (lf 8809175004832922) (lf 17624993693812) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 104091) (lf 9020279879662642) (lf 104091) (lf 104091)) (lf 9024756338244798)) (node (node (lf 87715) (lf 47798326) (lf 87715) (lf 87715)) (node (lf 8036632798268098) (lf 9016976244481036) (lf 8036632798268098) (lf 8036632798268098)) (lf 60132005) (lf 214327))) (node (node (node (lf 4757210232804084740) (lf 211325) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 50159271) (lf 66123872) (lf 50159271) (lf 50159271)) (node (lf 8317833031813260) (lf 6626913899537428) (lf 8317833031813260) (lf 8317833031813260)) (lf 122601)) (node (node (lf 6132957785691270) (lf 19352539152) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32932981397) (lf 14526160865322) (lf 32932981397) (lf 32932981397)) (node (lf 36375) (lf 9023988852385828) (lf 36375) (lf 36375)) (lf 66451187)) (node (node (lf 41758343) (lf 41439262) (lf 41758343) (lf 41758343)) (node (lf 33872508084) (lf 5992631513925640) (lf 33872508084) (lf 33872508084)) (node (lf 48719) (lf 8317830725410876) (lf 48719) (lf 48719)) (lf 207763)) (node (node (lf 5299825684777029154) (lf 26889195566) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 10890807817) (lf 8597237677450252) (lf 10890807817) (lf 10890807817)) (lf 119401) (lf 214345)))) (node (node (node (node (lf 99975) (lf 221525) (lf 99975) (lf 99975)) (node (lf 10492233332311050) (lf 33870116916) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8177645701663940) (lf 6625951021549582) (lf 8177645701663940) (lf 8177645701663940)) (lf 61707947)) (node (node (lf 40704651) (lf 24201947176) (lf 40704651) (lf 40704651)) (node (lf 15450532403) (lf 15349981412364) (lf 15450532403) (lf 15450532403)) (node (lf 13040393805) (lf 8601361919826964) (lf 13040393805) (lf 13040393805)) (lf 125557)) (node (node (lf 38083209) (lf 21246262296) (lf 38083209) (lf 38083209)) (node (lf 48065177) (lf 16792815713852) (lf 48065177) (lf 48065177)) (node (lf 23374409) (lf 9023164487094310) (lf 23374409) (lf 23374409)) (lf 34023004861)) (node (node (lf 7612941) (lf 17338547093534) (lf 7612941) (lf 7612941)) (node (lf 34275686047) (lf 6626912288924680) (lf 34275686047) (lf 34275686047)) (lf 118467) (lf 198949))) (node (node (node (lf 37032581) (lf 199017) (lf 37032581) (lf 37032581)) (node (lf 31855040141) (lf 27697650746) (lf 31855040141) (lf 31855040141)) (node (lf 61707915) (lf 8386818906552334) (lf 61707915) (lf 61707915)) (lf 66443981)) (node (node (lf 27560057483) (lf 54085198) (lf 27560057483) (lf 27560057483)) (node (lf 8527149196461202) (lf 17620543275022) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 28105347729) (lf 8315216164049956) (lf 28105347729) (lf 28105347729)) (lf 17350255036596)) (node (node (lf 7121154581) (lf 23398997020) (lf 7121154581) (lf 7121154581)) (node (lf 25416263339) (lf 16246171031632) (lf 25416263339) (lf 25416263339)) (node (lf 114397) (lf 8388197054193706) (lf 114397) (lf 114397)) (lf 6886012574026480702)) (node (node (lf 25443865) (lf 26868748328) (lf 25443865) (lf 25443865)) (node (lf 13578312261) (lf 8177086256685064) (lf 13578312261) (lf 13578312261)) (lf 30722629) (lf 208171))) (node (node (node (lf 39654023) (lf 199029) (lf 39654023) (lf 39654023)) (node (lf 8468057615) (lf 53538892) (lf 8468057615) (lf 8468057615)) (node (lf 27567950477) (lf 9018489146722324) (lf 27567950477) (lf 27567950477)) (lf 66969323)) (node (node (lf 4866635141830415366) (lf 11976528377872) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 47539877) (lf 17622159654948) (lf 47539877) (lf 47539877)) (node (lf 29718055573) (lf 9020278000614436) (lf 29718055573) (lf 29718055573)) (lf 6777925770117435480)) (node (node (lf 12389946041476) (lf 53516316) (lf 12389946041476) (lf 12389946041476)) (node (lf 96829) (lf 7327988395808776) (lf 96829) (lf 96829)) (node (lf 25475661) (lf 9023440975616050) (lf 25475661) (lf 25475661)) (lf 17347443321)) (node (node (lf 10280713976038404) (lf 54089806) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8036632797480068) (lf 9017388561344524) (lf 8036632797480068) (lf 8036632797480068)) (lf 27577895) (lf 198973))) (node (node (node (lf 27015844487) (lf 219517) (lf 27015844487) (lf 27015844487)) (node (lf 62750383) (lf 34157427836) (lf 62750383) (lf 62750383)) (node (lf 106063) (lf 9019451219403796) (lf 106063) (lf 106063)) (lf 121577)) (node (node (lf 74257) (lf 8948807059921936) (lf 74257) (lf 74257)) (node (lf 8470160935) (lf 16383600024618) (lf 8470160935) (lf 8470160935)) (node (lf 114393) (lf 6626916315456550) (lf 114393) (lf 114393)) (lf 66975467)) (node (node (lf 6564361) (lf 23395327006) (lf 6564361) (lf 6564361)) (node (lf 97855) (lf 7329637663262728) (lf 97855) (lf 97855)) (node (lf 114335) (lf 8389848737566780) (lf 114335) (lf 114335)) (lf 206089)) (node (node (lf 31052353159) (lf 45674542) (lf 31052353159) (lf 31052353159)) (node (lf 5911824443228325896) (lf 8175712404011020) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 12674634408839240) (lf 215373))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4248fd23cf83ca5bf806a5db9512545858a17f97823078b7a6cf841a5df8b0a5e2859e16c8b725d096e25de9c1b2e48646194861a18783122c4d53e28c8bce3044b0b5c883ca5bf8f3e01a8b7a6cf841a5df858a4248b8e19186520b88b0a5d0863a1668da65b89c1a36189c25de4b0b2e38d2a35f8e0e6d445ff16283ca5bf83962c4978a2e69c7e6cf8b0a0fb85fa17f97420ec8d2a6d08d7e15e86e26e95c7f0f296fe71ec41a71dccfe5df5c732968a312c4c3ca71e96fd153cf3e0f296fe01a976e71d977e15397422c4858a71c5c7b16a9c6b12497552c4cbd20ea83ca5bf83960f08b5e2de8b822e197825e2977a34a876a31b8b59153dc765df8bd20ea8f3e0f296fe01a839619b9c6a0f08b122de8b822e1854e15597825e2977a17e825610396e20078c8630c5c6b71d977e2f490923f483ca5bf858a163859a16797565b8978a2e38c121f89c7a5de9c6a2708c8636397823838c1e2de8c5171ec3ca5bf806a1d88b86706878a5e089a23928d8d71dd0923cf83ca5bf806a0e58b6e0f09c621249782307858a3159c1a221977a71a974271cc6161915c6f036840d71ac3ca5bf859a16796e25e29c670278c31718c58a0ea83ca5bf97566e9858e16a97425e2861634a9b41421d0ca4215c5f0ce83360144f0b43a8f09716d7823878c5d715cf767029bad3b5ced600651635af97821da977a23b88a64585c5334a9789713c2920be8649712cc3a2ad5c47432909938fce5238f813d710c9a2269977a1da88de1ef5c3f1d88b7e269878d22ec8d622e8ab53e6d0e63e65c3b184864570dcaaa23c50c7358829a3bb90c539acc1a2ee8c522c790924399071396ce5a2a28e6970cc0d228c5c2f1da87bd70ac0da28c5c1b307839e04c88a67065c270338409708c40210180322cd8465707cbaa0e985e60f45c1b6ed843d3bccef24285c174398f55704c3a60288bae0f64b732dc876201b88a61e38d5a3175c0f0fc80b65b35c0b3b98f5d247c76e034891e2f687dd701cc1e10e5c031f680516ffce0e35f45cf34a8d7d0f2c5ce0f25bfb43a8f7123ec3a61379bfa0f58b222c988f96fec01e008840a2cd845d152c2561525bf73088c1e5e18ce65e05bbf129973212884c212f9bbd6fcceda3c150bf1da80a22eb87b53cbc76a0288bae1ee4eef3bb8f2d3b6d0e63db48fb102803211748ef23e8a8623b45cf0e9848a120848611a97825d596be5cc90be173977a2eb8eda0f65bef00d87ce0b18a622134edb173977a2eb848a5e084825d584865af846a5cc90be307858a17896e23b685be5d05bc705c8f234278f134158f113b6c0660d2876a04c839e19882561108f6e3b68f063c881720a6888626887bd173c4865af846a5cc81321229782307839e12097562dd88a601b9bc6173974219884423db8eda3c1909205c8c5e0d28e1e5b885f25e245cf01b876217385d25b8978a0d289a605c878e6facf0e6f9d0ca3f65bc712196be01b848a5e088a62dd8762120975611a973242f8132307839e0e983da2ca8baa5e28e1e31790924268eda3b98f6e3f684421e3865619889a65d09bc65b850bf04c8c1e0e783a6009805602883c6026977a5b887622dd88a60d281723c18f0e3b68ee63db8fda110878e195866226997425e286f734a85810f2c3a66f8977a42f8022015809202696be5b883ca0f4858a16f85e617597425e297560e8825634789a60d2829a3c88eda3e68556195866219697325db84e211543cb02696e202496be015802600887620e98b262ca8b5e2e58ba22ea83ca5df97825e288a6269878e3f48fda3b68ee63d58f6e41c8f0e4269be65cc839e3078132110817231786560d28e0e1bd97556f9c45e12884ea13984de5e196ce5c88c1a2ee80b60e68b1e0fe8d1e17e857e5d050bf6f8977a0e983ce0f5858a17885be17985d62c98b5e2e896e25d0978a5d5978209589a60e88d1e3878d6242f8eda3e68556195866219697325db84e21165be30e980a22eb83d56f7c4866f6c0920635bd74269bd34328f456f3cb7a01c83c16f2cc3e05484616f1c2661605bc33b990762c75bbf5b397866eec14a30d845d6edcc566eccf6e43990916ebc39e02d84aa0fc41fb2e78e5507dc1f600c81f96eacd2a1748d856e9d6fe5d585a65b85ba302c8bbe0fc5b9f34a8b8e35e5b9b0538ab56e5cbde3098cdd6e4d0de3fcd0ba3fc5b8f2bd9b696e2c39a0e5839e6525b870508472063553f20a880e28c553b54e953e28c5b8330e845d6dfce0a3818b59214c32e01448472148a022114c331da89c22e987bd30bcc3230b8ab56ded05e6ddd0f640b48af21688ad405cafa28c8e962ad4ef73bd90156dccaf61f1886a25989256dbcdf611286e21ac5b6b1f1892d6d9ce023ab5b6337d8e656d7c86a2395b5b2be8dae3808eb614386b16d5cc36119501f0c886c219c46ab3f590ea40746a71aa8ab21a95b533078c516d3cbba3088cb16d2c3320d8413f04f81462ad5b470e784b619784396d0c26615f5b3f0e583bd) (ReplayFast.packedGroup 6 0x1e8e5239c83465d585ba1248c7e1be4ea74158fdd39cc6560ec83ca5bf839605c8f0e3c190ca4398f463db83c21628b4615f97562ce867e19e97325db843612884a61019721394c12604c812a5cc96ce11d8c2a238c4e6117400f0138656238800d391c3461b54b470ec83ca5bf858a16a9c5215f48e311d973212596be04c83ca5bf806a1248edd003c04e0ec9516003868a30a976e238845e05296ce3408ce65e397866d984ca39c93a1238c04e1a284de13a82965c8451f7058f3d0a5d7865db83ca5bf951633f8d025df978e6d9841a39c9375003c00e015801e5cc804e19583b214783ca5bf839633f8ce65df97864308c223cf90e63db843a12884ae0a5451f358804e0ec83ca5bf85ba19e857e5db8b2a2ce8b4634c840e32597223918cfe339978e3a9977e5e18e721069345003d732358804e0ec951254588e200c800e16e867a15f976e2ca8b3a2d18d320a6840e3258e523918ce62ad978e3a997860538e7214793a1003c8e2049973201386560ec83ca5bf839633f8ce65df97862db8c222ee84423dd90ca3d19076430800e01c8b1e5b88d1a1709b41430c3ca5bf8b6e0e590c1238d732238819e5af48e3238804e19581320f296fe01a8edf0e58cfe339977e5e18ede30884423dd90ca3d190c30f083be7188b49238c04e19583ca5bf839619e976e33f8d02339977e5e3978639c8bba30884b632b90b610e8fca3df48c323088e22ad4edf0f296fe2db9c75358c04e15986452d2c41a5c845871248e4a1be45770f296fe0e583c23cf90e63db9c0610e84365e08c2204d84925e196ce14093990a6c4a212982971009721013c3b20f296fe0e5829a2d2857a15d8b2a2d48d1a34a8026099978a5b88b8201c85b20f08f463d290ca42c909a430804e5d586ea1bb846e1248e0e5cc97823588c1e26889a63179c0e5de404f0f296fe0a683b22d2857a34a978a15d82665b885b20e58b8201c83c23d290b23ca826e0948586192834a0be96be01382952d2c29a0f296fe0e58612185976e5c88b4a1ba848e11b84925af97325e084a630781321538eda10f4b4b1859722184976e187861a17e829a0ec83ca5bf95125459756713978a34a86f601082665b89ba601c8b4a3b78b125df4edf0f296fe0e58b6e2ef841a0f08ede4398f3d2c4c65235f8d862b88b11713d756184976e0a683ca5bf85aa4a897560f296fe16a942a4e9865e5cc84720d196bd6fdc08e0af4edf0f296fe0e58f563db83ee3b984a213097326d597852c4ca5e2c489c9357ccee33f8d0a5e197825e38bc230684c22d7ce7232b4b4b0f296fe0e58b262d78b8e0f0977e3cf8bbe10690e63d59bf60fb84a65cc45870a683b20f296fe0e5857a15d8d2a09482665e296e22e0807216c83c23d290b23ca9c4d0a6c3ca5bf85c65e28b8217096e201c85ba5d5858a0ec83960f08f3e4398f563db8d5e2d2829a16185fa18486165db97223b9973211c81423b784566ef8c366f2c4e65e196ce2f080b60fe4ee7129865e10e84362c580120fe429b0f296fe0e58b8216280720f08f4a42c8f2a0ec825209b804e0d08299013c04e0098042544951626889a65de9bca3b997316f2c4723b79bca2c98c3a1ef88da2ad4ee7269977a0f296fe0e58b8201c83c23d190ca4268ee62e79782710ce1e6d44ee7269977a268804e00983ca5bf8b821ef9c4222197823878c173078c5d2d2cd5e0f296fe0e585c65e28b8216285c25b880720f08f46432909a3cf90e63db85ba5d58c165c88b4a1068ee5716cbca2d65c0f22187bd305c3b2185858600d840213d84ee13797865db8b725cc4b4b5af85c25b885ba5d5834a35783ca5bf8396171978a2e0858a01c83c23d190ca3c3909a3cf90e63d58b4a3059bf62ef8ee73b9977d6fdc3b20f296fe0e59bf6119804205285865b385fa02d83f56fdc3ca5bf839612884e67034c175af8f6e0f296fe0e5973204c816207f8c166fd843d309cce65e14c175cc83ca12884ae5e18532339849d2d2d6be17096e216e97560d28d5e0f296fe0e585c65e28b8216280720f08f4a42c8f2a3d190ca3c3909a3cf90e63db8f563059c5a2218b4a05881fe71f973210f84a212b9786309849e14c5c7f30583ca5bf8b8230a97823878c512d2cb4a2c983ca5bf80720ec8396004801604c829a5cc89a22698c365de97861ef8bc200983f617e8585716cc160f296fe2e0817204c973230a9c593b7c4721184d5f16285c25b885ba5d585c65e28d5e0f296fe0e58b8201c83c23d190ca4268ee65df8dba5e38cf63408edd71ac7ce0144d5f34683ca5bf83962e080720f08f4a42c90c23578e16387978e34097816d1c13205c4ee70f296fe2e08cee33f8edf5e1978238785fd1e2c76226987892dccc226d14b0b16e83ca5bf8b825e28d2a0f296fe2d78b7a5e08e4a35f45ff3068c51153c1320f296fe5db8396153843e10d8c1e1979c6a5e0454f3cf83ca5bf806a0e5854e0f08b7a2db9c765e0454f3dd8ee63e7854e5c88f723b78f5a)) (q (ReplayFast.packedGroup 6 0x709454f0328a3110dc38e48e429b04d84aa10f42970368409013c14a238400f0a6800e1859722184976e013856e15c861e186855e17e83b20a5854e5cc83ca6e996e25d586565bf839610d8f3e3d190e64328f563f085765e285866ef939a13a9bc9161c47611c97825af8e1e0d286d515dd6e219583ca5bf8396544951622f977e1068bbe0fb83f66ef80aa11d847211396be45880520d280a61b58ba66ff44370f296fe5b880726e98396544951610d454f0f296fe5b880726e997560e59512545867e4398f3e10dc3c24308b825df88be5e242970a6975600386165c886125db85fa0f296fe0e585760a5847612597325af84a619f90e615342975459512013829a15d82965de85865cc83b200386165c886125db9bbe5d5855e17e86560f296fe0e5867e4398f3e10d90c2706977d10dc3ca5bf8396001806a10d96be3dc88de43a8fc61a345870278b9e1da869e1a88c2a22e8c961ef8c322b88d02397429715d829a5d5800e1859722184976e17e83ca5bf839601e82965cc85863cf90e619fcf563db8ee5161d0c271d42970ec800e18597221848576013976e6ef939e13a829515dc29a5d5800e1859722184976e013856e186855e17e83ca5bf83965e085763cf90e63d58f6e19f8ee65af97321a885861a1977a23b88a64ee46871ca97560f296fe5e089c226f978a39985aa38793a9161c3ca5bf83b2013800e186861215b86165c8829a5e085763cf90e63d5867e5af806a0e585fa5d58f6e5db8ee65cc8f4e4158fde2de861e544951611386fa12f96ce16189a21a1977a1da809e26e9c3201445870f296fe0e5800e17e829a5d585763cf90e63db86165c886125db8f563b99732013844e0ec855e186856e19f96be3d190ca3c3909a42983461618886229977a1da809e1ef87b20148b926fb45870f296fe01a839605c80121e385860fd478f0f296fe2de8b1631546fb0f296fe0e5800e17e829a5d5978215d8f3e4398f6e1859722184976e3d58ee65cc804e11286a2157861a15b867e5af8f4e4158fde1be872a5de88ee22993f11cac09e0b246fb0f296fe01a97822de975626886865de89c226f978a39985aa38793d915dc3ca5bf800e1859722184976e013861a19583961ca90ca3dd857601a96be1be84725cc84a670145771ca90ca42b829a00386165c886125db90c215d472b0a697560f296fe2de800e18597220138572184861a157839654495163d78fda19f96be01a83c243085aa5df978a2e39c1a361977a26886871d888a61e3467f5d583ca5bf976e17e86560e586fa11c97321298ee63078f723df90ea3f28fc642886861ca808e19f81911cac3ca5bf8b7a2218c551bed5166d292821a4d2f20de93c51a3c08e1a1819619fc13a19f468708b867f5b383561ca429b00386165c886125db804e15b8572187861a15786560ec83ca5bf839654495162c2867e1a186825cc84a60a697823079c063dd8f7e4328fca3d190a21a396be1238692230808e1be819e0b28ae204f48c30f296fe0e5951254596e201c9bce16c83be5e2841a5df88bf2e38b111a4c48e2218c5e38386f91a3c3ca5bf83965db97221299c063dc90ea42a8f764328f4601a83be161c41a15dcd5e5df429b0f296fe0e59512545849215d829a5af806a39484363dd90ca3d19c7a0ef429b230829915dc3ca5bf96e216180725e285b215d429b023819e38f86f9003c00e5d585ba191400f0f296fe0a696be01a800e5e08d62309978a2e0804e19583962d18e1e0f08f464328fc2391429b00397820f296fe3588c265e28b8201386560e5829a12384725d597322d18e1e307868e0f08f3e3d190e64328f6e4268fc21108c5e1b5812604d88865b3822e064808e0d096e11a3c3ca5bf80725b885c2191429b00397823588c265e2804e0ec83ca5bf9512545829a015807a01c977a5b8876a1709b422ca8d361a397562d18e1e4ea8e662b98ae21ef468f17086821be82ca2b88ab604f86910a6cd62309978a0ec83ca5bf9512545868e0a6858a2d185b215f97565b88d3602382ca0af86fa0c48ae22ad813e271869322f819d0a6c00e5e083ca5bf8d62309978a2e0804e19583960f08f464328fc20a6973219f975638786d10a6cf46432909a3cf90e63db800e5e083ca5bf8d62309978a2e0804e19583b20e59c060a6976e19e9c425d5468f00397820f296fe3588c265e28b8201386560ec83961a0869e1a397565cc976e2d18c1e0a683c210e8eda3cf400f0f296fe3588c265e28b8201386560ec83961a4800e0ce86821a783321a397565cc976e2d1829a39c83c23cf90e63db8b7210d978604c81365af96ce125822e140818e00781ed39cc3ca5bf805601e806a5de96be23784960674c270ec85c634a857d0a6c4b2129829a5b380ce5c84693358804e0ec83ca5bf839634d86861a8869215f97565cc976e16285c217196e25e280722e083c23cf90e63db8b72309400f358804e0ec83ca5bf9512545800e22188ba230977a5af8b86) (ReplayFast.packedGroup 6 0x4eb86fe07581c207293ba0f88e7a4ef8402260910268d9106191894640a90ee4ed973272882aa4f0480325188014f6c3a64f65cdb2948bfa3735cd737c8dee2d65ccf25b88e53fbca8e2ac8e653f3d0da3fb4f3b3f38f39728c2da04383196daccd66da5c6337a874a7285b5b37390ce5c8d1062bc910239e4f9f4328f9d3eccde22bc870a3678e792dccb723ec5513378870a5c852430ca8851136c4da1a4d2424f144db13686914eac37a4bc44db4f195124f48ece1364fe73668dcd136d5124f484da3f99b59401cbfa03a877a2014fe737a87be0b693aa3f98a62043831a19185ea1768e5d3f9cdea73393be4ea93ca1ef93ae36693422938aea0b68afe451914a4ed8bfa73587c273689824ee885a3f99106401890a24181a6326836a0d78ea21d2832a0cb8a062898daa1019c0e0c680de71886453f9d0ce3f98dca1fe8d3e1de8e5e4f086ea5b3ca5e5b35cdb37a9cce4ef93ca1ef93ae3669cde73647bf2bf87461ef5cdb37a9cce4ef93b61f093ca4d08bfa7368c9a241900644190ce3728d3e3398e55737d14a215885a4ee8c7e23c88e63b78e5606086ea35d8d721ee5cdb4f293424ed8bfa37a8afe4518ea23ab8dae36a874a4eb939e10183e268b86463048c7635c8e55733cafe33381d63a88a2654553ab0b68afe4f2914645293422a38ae62b883620d793ba4f0874606981ca07581c24ef9cce4ed8a62043831a19182ae4ea5ccf216893e2938aea2fe877a1f087fa2429cb63f9551313693b24d095124f29cce4f15b6b2bf9b69735c9362bf9146452895225193ba4ef8c7e075886a0d7892623c832a0cb87d60608051733cd963ae8a4e73582da7338ac63738dc62fb8bfa34f93b67369b596dac1ea6da5cdb2988de22bc82da73489860438e7a213831a21191021f182761dd91064ef902a4168b0624f93ba40c93c226bc98e26b551354493c5735cde22bc9cd643355134f284da4ec93420b68d962938ec67338de22bc9512735d1064408e7a7349b59544cec62938ac63658e6e2bc90ce4168dc63738b0634f8bee2fe838e24d95124ed91f20438a62213852a1f287c633793be345893e31f93b9734c2da2bf86fe1c4836a074939d733cde22a38ae64ee9ccb2b18af22bf838e0d8835e47c86fe0758e7a4ef910224f91064168b05200c7c22004eeb00690563ba56cf35d96cd6d0c9922b89b41731c33a21c8ab522ecafa22e44db4f1837a1365cc31f1916172fca2a0c65cbb41b90395c9d7925c1841a5c95cb7441900572acdf61b78fdd3d5c3ae3d55c8f1c79c8d136c4da4bc5ca32be9ca9136dca21365cb32638a420a38d562b489b140cc99240c48c326488c172bcbfa29480ea1f0894a2005cab3b38cd23ab5ca33259ca1729cae631f8e55728c6de1915b5b0e391f1136c4da4bc8df61cf83321ab83b26d69c9e19349c71e789c56d6cdae6d690a1727c73e2be8b09726cafe2c25b4b2bf9b49725da1622897dd5b3c9922b896cd136c4da4f25c932b98e613e5cfce3e544db4f484da4d05c8f0f8860d722c9726e35c8713591123e3d0ba3e344db4f192f213692430e29241136cdf60b684d93ebcc7e2b98e65136c3322bf8ec63658af20e38c966d2835e47c93ae1bf873606981d64e793be0f88ca63a0910e44490da42e8fae3e38606136853610a86b5720c9925b35c533719bbb71490f16d6ce021cc833271f86b26d69bb90aedc1a37142ab0ae82aa0145c7f2bf82f20cc836d71ecae23995c7721a8ab571bcd662d65c630ab8051714d0f64345c4f3778d4e1b18e25710c98e35289b1325cafe32548bb1cc88b970cc5da1944f732a38a7e3dc5c1b6dd90d1703c10603e8051701cd563715bff19c8faa6fbd0f63ec5bcb263877a26a4fa74418fa56efcf364335043441904227d5ba73688daa2d65b4329789cd5e2d112404d0ba404577b26088f15dbca425cccada2638d4a389834226c572314e901d5b8cafe1cf9b495b3c2b6273553f2668ab5545c97624b55133198df239553db2e583d14eac2a201453a32ac8e5d4e6c5aa66653474368fad458ccce24850e337f8dfa2d650c32668dfa34e50a32be8e021cf8eb541dc9922b789cd41ac99227350331e489c53fac992271412341b9069047c11e00781213f7c55e1ab4fc732f8cc62d64f730bc83613dbc32e070835d3d7cb7240b4f5730a845d3d1d05a3cdd1064404ee737d8edf2b98c7e3984e731f1884d394d0f643c4e4743e8d3626c4e3f40c8e2643690f9358c806357d02e43d8fe934dd0da40c4c971cb82f26d24c3343c8b7343d91092d9d0f63cd4b4741a906e4384b133768e252c2c2da6d248e30cb83610efc07a0ef48c32b7879227248bf2f98be228c48bb38087bf36b8ea91e3cb6636e8c011cac3aa2f99c6d0a5c3aa191863228c8be60a546fb2d38b3603084091b5c08e06746a33e68f3d1a7cba62708d8d1a3cb9254f8c111a1c22e06341a31388c2a116419b0668022068467f2e98d7d161cc2212e813610f457713c8bd2))) (q (q (ReplayFast.packedGroup 6 0x43d5d332ae8a3a254877a7235d2f1ee8b9e23c5d2b0db81e307681e20145d272fe8fe5748cdf61b78e656d7c96a6d7457315c8d39747cd9e70f5d1b2eb9c2d745c7460d84d631de8aca35889ad744c2ba26c5d0f02587b5737dcde4445d0b6dd89b1732c9727325d072aa88f5740cdae1d18eb573ec73e73e5cff00d82bd73ece023aa5cf727c8dc573cc08a01f88ed39dca7239d5cef2d69ceb21d8cc22485ce74428e525455ce33068b623018c564159081737d0122435cd33768d9639d4d5f0cc836d201cb3a35e45632018d5e26a42eb0ba8561732c7c62495cc321c88e942dc08a1ec42f70bd90b56dedb7a26a500340090356e0caba3559b81728c9125e28e7d723c9ae6dd905e2c15c7f0b98051711cd9670fcdda39e5c272ab8931708c35e0cc8751158c56209c5c1b2e987b56f3c86a2484d8f1f08911360cd8e2ca8d816efc85a2425bab2db9b3d6e8caba3b28d4a6e0cb066de89b16dac2e609c466b19a8f316d9cdea3ab4eeb3ba90456d5c6a215457432e487b5545cada37786ca3895283333910737a8ea1440d0ee3a850f7216890543ac09e1ed50e72e487ad436c87201450d71f1883d0aac2aa4a050cb020808a27250bb0318a3142dc2ea01450b322a890672d8ff5429cac2440500728f9005425cd9e7234b5f2ee8b5d423c972730507b2bd95150efcb860ef45ff0eb9c21152cb6217f41a30eb81a10a6c39a0a643a30e8854941cc41e6e8506f0e59bcd156c3a215645530e88551155c3a215543f30e683f10fec39a0fe43ef0e683ed10fc39e10f44430e7844110ec39e10e44470e784451e1c7621e143c30e583c1242caee24249b326389b126ac98e26a4b072ba8b0539ecaf239e4e7f2bc8e7d39dcaf239d4e872bc8e85245caee24549132bb8911241caee241490f2bb890d0eec3960ee4a7b41b8a79006d0ca0064f274328f253f5d0ea3f54f4343a8f41415d0ea425500342e90013dad0ba3da49f743689f5414d0da4354ee343d8ee13fed0f63fe4f334418f313e0d1063e04fcb3f290b5413cfca4234fe33f28fe10c9d0560c9502741590253c6d0563c64eff4158efd3cad0b23ca4b1f4398b1d3b5d0e63b5504b43990a52c7d0722c7504741e8b1d29ed05229e4f334128a793b8d04e29e49f741189f50c9cf320c9401b3b880195bfcbbe0fdc39a0fd426b1718d2a09a861a15f50332968ade40c53d30b683613a0caf23a049c72b889c54f3ca6272853cb25c9b69238cafe23853c701d9c3d161c39e161404f0eb804d4f0c3aa70953bf2ea9ba91bdc3b21bd53bb0eb9b814edcafa6d953b30eb9b550f6c3a60f647af1da87ad1eec76a1ee4d3b2668d3909cc99e09c43d30e983d10f5c3a60f543cf0e983cd103c3aa10344130ea8411115c3ae115440b0ea8409101c3aa10144030ea8401275c99227549cb26489c9274c99227448831dc88811ecc76a1ec47b71da87b5249caf624947df1db87dd119c3ae119445b0eb8459118c3ae118445f0eb845d24acaf624a49232bd892124bcaf624b49332bd89313adcafa3ad4ea32be8ea13abcafa3ab53af0f296fd003c00e5d045830ec858115fc3b215f457b0ec85790dacafe0da435f2bf835d0d8cafe0d84eab2be8ea93accafa3ac53ab1cb9c7d430cda243045770ea857523ec46a23e53a70b58319401c956401539f02281110dbcafe0db52f31f28a31190cc9619051f321a88f1458ce46014514b07483321cd83672bf8365451dbbe37150f301f8111271c99235b89c543bcd6e3598fc5319cc666e94fdb2f28c113dbcaf61f18a31391cafe3db4b0b1dd8c4623b49cf35689cd28ddc463f649cf2638ada1b38e260a38e451a4dc1a37242ab0aa8691136c1c207280510aac2aa4f284da2738a022828a362978a624f193c24ed93ce352898e3b290ee2c293b143bcaea2be8ada0c886ca3778e2643c90ee43d9106417904a2c18a7a24d894621591624ef4b0b5b893a9273d3c64d084da4f393ca0aa8b0a4f08afa2b6838e0de91f24bc852a0b696e21bc93b21b289ce3b28aea29382da5b893b23778e2643c90f64178b0624d90d22be9146452910236693ae1d18dd20d8836a2388bee2fe832a07293b67038052728809e21149cf4e782da26491464d08d3e35393a60ad863e273831a72890764eb8a8e03e93b64ee83e20d78402254823668351032938eca440503b3668dc52c2cd4a2638a4e3b28ada0e3837a47c92f20b696e24ec86ca3778e2643c90fe43d906e434903a26c827672893b62fe8dd10aac6924f293d236584da4f38ebe37693420aa8a362978a624f093b63528bfa2c28dbd0aac2aa4f157333658ebe3768ada1b38d4e440dc52389502f4348dbd2c2d0d243d902e43c97310aac4da3b493ca4f393d20aa86f24f48ebe4ec837a4bc86ca3658dda2bc8ada0e391f2734852a39e9ad2440875244190ee713863e4e942ab4f28a4e36584da4f38ebe3768af2451914a4d0838e0de91f24bc8afe0cc82da14a8c962c2835e732939e) (ReplayFast.packedGroup 6 0x2be8afe55291574c58726524447b11e8e0e2bd8afa2bf852e07d956a45595763868ed256051572bf8af614b81f62a68a9611d8ce64c1956655b86b24559f0111ec47a14b8af62bf92fe06bd3f606b91f911ec47a563961a2bd8afa57495ea12e84aa59895ca6e58cf67b7965d574d61a1628a1a2878a2227f846a11d847256b965e54e8b7a386806a59a83c23448cf63d496565988ef222895b33068c55563c47a56395a32bf95a21c487261c793161a89311568cafa2bf933a2bd8afa06d94d5563c47a552cafa2bf9f021a89406504d2fe1c893e14e4c9026d34fdf3b08bc73af94111a8ca9a2a58fdd11ed30627c8afe2be875a1888e0e3b4847a5898bc61d5855e19585fa162847611c95d24e495b217a95a2552962e58286a256355a358596a656886a341b86a20e8554b386969a55284c60d19299589c4764e495b210696965898e1a5a256a32f49f0556cd5b256f5683030840956cd5aa38695b158cc0c2100447b11e9631590cbd210255d357496425948e1258b563358c965258b8e12179964158cc5e6574d6ae3868e165a8539357195da38695d14e2ca9629f9c7d460d1824e1cec23af9385460d3923b1938945ec34658c515712d84b255e466b2bd8afa2cf917a460919646a915633789463299681199c66619a549f292949d7c2d30e0585f07102803e2d65f032be8afe4fa92fe1c594054ccd3320de94e97bfc33e0585efb02c9ed17bdc70e1c493397bccbde1025eef12c813610f43f702c83f57bacbba3015ee707f81917b8c0b61319ed17b7ce1a59a5edb3069ed94c1cafa2bf93061d65edb3868c517b4cbc20fc540f4ce94f20de92d54c1ded21d551ff2bd8afa2bf930650381ae47f52f72be8afe4bd4bc72bd8afa30d8bc63375ed705293b17b4ca9a2a5855e1ad52ef4138f6527ccafe4da92ee0de9271181cbde4f0460318189f21805ecf0528506117416701b87866fa81657b2c05e6cf5ec703680ce249404f30a84760135ec32de9eb67afdbd63155ebb2ee8b6e7839eb701a9b3d7acc82642f5eaf3298e7d7aac7c225189097a9cd2a15f5e3301f822a78c5ea333287d22485e9f2b7886a25a8c7a1e988e5711cebe7115e9b20c8b9202287b97a5ca4a2518b057a4ca4a2b08b0539acb6239a5e8f3668bfa3725e8b4449116404812224189de2c15e8729781060ac83197a0c08a2e488321ed5e7f2b88ae670b5e7b2e78ba63964fff2548ffd79dcbaa1798d85680c02606457475d1842210697155d1da02105974579cc0820465e6f00780360b04fbf00e803e6e9400b2e883d5001cb6e19886d20028fc23ef9bd23b683c20018441002cb1a2c386621b48fc26f48f9e0f0800a1555e6b1428405651cbaa0f441fb2b88d6e07e8fe9373c59e6514b472d18dcd799cc361165e6301082c9797c13e787818d796cd561a45e572e883d1023c08e0b2402f00a802e6e95e532b88c7635b8e55793ceae3ac8daa4385e4b2cc87b5791c1260145e432af8b0578fcabe2548b0578ec1e6077805178dc09678cc13a064510302680a22724e5f39891023975e2f7359d5578ac01e06442ef28a82ee2499e2721e8051788c92e24a8a2a2ab836d230ca5a230544b3299449787c08e02589c9136ddf6136510337a8c6644044db136885377d836a0d982ee2145e1b6e98eb1785cdde3895e1304e81f1783cc06782d04e3d44fff1de87c22ae900222b8ffe3fe8fce41787fa36e8b05781cffa0cf88ad780cde25c85dff2aa88e577ec3320d941cf1f581ce2495df70ca82e60d85d7b75e878577cc0526dac32a6da4dc73719bba38c5def2b99deb3248e61779cd5672c828e1b0853a16d5de330180f2544cefe4224b735448b723ec5ddf01f8191776c93e771c85a2435c7f3208e614f7c2ee71f4693290869226c52fb3208e593e8ceca2b092f916dcfa216d530f6f48f0d4becd4e77152f74be92f61c987124c352f74bd87164f752fb4c6870a1c892f94c6c71a1c0871e4c65dd73a08f473d18b052f3caca26c4bcb2f38bca28c5dcb7359dab2e39da94e6ddca775939a6a95dd7165859e66d5dcb67b9dca6c557235c88b051d7cafe2be875d5abd6a638796ad774c77a26b5147376914639e5dcf3718b472d18b0511fc47e3d55dcb1639ac13e8dcba3e85dc77149c4d770c7c625c884d76fceaa3ab8da23198fc676ecd723965db731f9b5d5c8d7224165db32b98c7e2395daf3528dc576acb8a3965da737689cd768cb1e3f45d9f30d850a1175d9b378871239e5d97050845d335ccd6764c96a24a50f303090f1763c7722ad5d8b33493b5761ccce2485cab0cc9ca9760cd9637150474118ea61e15d7f38086ad75ecfe23d45d7741a8fea39582b275ccb9e1ed5d6f6e48dc975ac32e077835d759c7de28c50032b288ae40089a9758cd5a0a386ce6445d5f2ce8d7d756cba61eb5d573498d7d754c13a0635d4f3808eb5752c7c62484c6731d8c65751c85a3cc5d4302587b174fcaae23c5d3b0259d372e987b943dc7c2)) (q (ReplayFast.packedGroup 6 0x750c8ce7505f8326088ed3eec16a2cbcf223154b0b2cb805129eca7a3ee4a6b2c28a697dfcb6e0f05daf2909dad7decb860f05f4f03381ed787c77a7d390f51e8de1e06440a71e890ca787910202950f724e90f5710cace71049e32fe89e17ddca0e2ad5f6f36086ee6c55d573608aaa2a29d561e98b9a2395dcf2b09cf72939dcd279c9e673d467f272867e41a488f2238e29753ccf67535bbf24f9bbd7d3df4e7db5f731de9f6f2908aca26a52f336c92f1789c1027894dc73668dc57dacbfa5285f676ab991a16699bd762cd7235a8b5922bc94222b5c6b6df8ab51fecfce1fe5ad76b588a65fe461b1868a311cec73a762476f1db9c697d8cb9e2e2883d7d7cdae3a84dc32168dc17d6cefe03c5f573528e25559c6b655986b17d4ccd23ad4c8f35b8c8e3995c7f37a8ece71f5f4f4049035757cb227575f4b2a789317d1c8be1034d6303a89562fe8d61744ca427444cf324c8cf22495f4304e9f3f02e81ed746c0a27465f3b2fe80ea5e55f3779e87ad7ccc5e27cbc09a0f65f2b04e81ed7c9c2661605f23100840603588bd7c7c82643287b57c6c15211957432089741710ca427105f172e883d97c4c0ba04454132ea84865045e6b11c9e697c3cba60259c2d7c1cdae3ac49ff27f8ab5540ca4229495017a2c85a24f8ca67a28e817c0cca606c9dc57bdcc2a1165edf24f9e4179ac1420655dd311386b176ccbaa0f65d171f5893172fcdea3985cab2bd87c65835c732938abe3559b79714c7125c85c073338dea3a88c663985bb303081156dec9521de9b7a2c15ba335589b16e5d0ca0c65aab6ee89e169bcd9a365947150cda6e3538d4a50c5a6f50f8d565385a4f6939a6e6aa86626b25a4f6e59a621969a4d6e5c66e1979a994e9ca5e0a993a56e0c5666d25b572c98b363045b4b0b582716adca0272f5a3b21388422e49c2d5e4c0ba01f81155c9da826ad86626bd4dd32909c05370c98e2b28ee1278cdc22788dd15abce825e29dc55a9c2de04083195a8c7366d2569b0bc87420da568f2ab835d5a2caca774566b0ea96a1599ca4e6e04d6328f8d61598c2e60d750d72ae90d5388cba6388565f2f79e69596c0860f356570bc9d15589c72e72a508f2be908d0efc3960ef41a311d81a1271ca5a2714e7b3658e79586c92e24a87d6789561736a8da24388fc63ab560f2649c710aecd4a0ae89a9241c9461f08905582cd967148b1142cc85a42c55eb0cc835d38fca3a2b38d4a3b28e3e26c55d74428e522c44d7f575972610784226594b531da8b522cb8a5e2728fea0ad8d7d576cab239855d75e49a3a10599d956dc98656d55d316397451a5c6962ad55cb3ce834d21ecdae21e55c725a876a1dc9db156dc76a1db810e2988841467d19e3b191a956bcc821b98e5921ec2e228c41c7071887a24950d728e8b0538cc9724354e2327087b929ace2229a8e3156aca4e6e855a300c8195564c956528558f4cb91d60e3926955ed3fa5018ec64ff539753e8ca6533447b11e82a9460d1824e5447f050847d55cc3b20eb86b555bcc422d650730e69071543d50e56a84165715567157875943cc23e43c555f0308111556cb36117554f7828c01002c092002554b050845554ecb96504c0920f553e7188931b2f48405155cd1e1554fff2948ffd4c1cb964bdc0860f5523f3d38efe03b51ff03c8efe3d3447b149847945ec3824b24f9f4b292ce3b192d50dfcf9e4b2837e48e4f9f0dc837a4954d034cb926a0e2923d2a6d4860de92b129fc5ba18e4a1f2f480c210349f3307843d11ec47a1b689f216285d617685ba1778a1e2bf929a4fe837a4bf4a1f2bf8afa1d58a1e17e8a7e56b9666564960e2e0807234782566d583c129fcafe29f87261c4931529fcafa2bf933a1c39491287cafe2be8756287931a4bd9471287d5ae59995925838b8201c8d1e09583c23cf8f9a15483e2572930210085fe59880ce57a84ba55b47234cd837a4b446a34b4838a497466b3e7909911ec47a27c8a962be8afe29f866a3398cee33d8cfa14b8e621a8875a4c1862211a87225a595da10695bd1c8cafa53f94ee3b194f51a8c7221a893e628747232bf8af607d8a9a2a5930228793e61c886ae55c955e16f841a5564a1f59a96562c094ed1c8d5a21c8466b2bd8afe14b81f619a957a28796624f995a21a8941247f4a1f19a8a1e342968e27c8afa2bf875a4c1862211a95d610695b5287cafe2bd852e07d866a55e847a4e28a1e4c18472553917a4b44a1f59895a2552466b11e866a4e28af62be940253f8ca6534466b2bf8af614b81f611e8a962868a1e2be8a7e27f8d023448d0a55983ae11c953a1d6875618884523b48bea3998d7235a8b5a1da883e19a553b29f8a9a2bf8af607d8a962be953a4f986ae1718e663b4553b2bd8a1a2878a2227f956e595953a240820648655672a68a964c186b24f9965e57a965a55b8b626d49bb216153e72be8afe5599ef655253032f784051c8cafa2bf94264c087224f955770a882e955ac0ce1005567) (ReplayFast.packedGroup 6 0x851cae22ad6143040884984fca262104e871c48ca63788e8517ccbaa17c4c3f2da8c3d84ec332380873e1ac60bb2f08c2212ba0b984dda5e68484aa61d613384c995a10799c584cc3b610899c584bcade1e488e584adb1269a84ae68861271d281ea3ad8aaa2ac893228a836d848cd56744611f00e804607c611b3079c55845c3b20eb86b9742dd0a40261136e49cad843c2da0d7414f05381f16fadbea05c610b1fc816521ecafa21e4d5b3a48a311f7d43253d94de3569439031c81603187dd1c1d3ea4bf87064f861070b882da1d35e6722e845a7998ea1840c32e0d760ff040810a774c0527179dd183ec95676ec77a1584c7731d9db90feccc27524013004842e0fe60f70c2a0f50fdc05e0fd851e6cf565b120965983dc08208c9f110a5df2218b829583ccb7a7ad60ef0b695e983acbfa2518b45839cc66339910519ccdde1b2832219c5b6f0cc9b6d838c7be837cab25955b6f1cd9b6d036c0da10260db6e99105835cdf61b88e6131ecc7a2d650cb4329fb5834c17e0628051833c2f20d85fcf1c49fcd813c93e790a04e41650471d89045715dc560a6556f265899a2a78aa255b5eef3079eed832c89a1fb878566cc07216999b1773c9022584a0b282862e77360af0b88a624bc59b32de99b1175c48217583d17b6cc8623b5dcf1ca840e0358a31708c5b241b59b37b699976f583c1662c83282b591350093fa3b293fd1d6dc221d65593564922163ec94a53258ef352958f3b29dcd45ed58e0ddc37645e91c10ddc3760de922162ec032008811516bc5ae83298ee16a858e63e58a70cf83425f245af62985ae66c85a266245af16485ae66558a762998aa16598b963be0ca63b859e64460cb16c85a61669aa1648c07a01c9921831cb024885b8708f807e6e160c304d858682fc1be3c68f7982ec3f2004843d82dde3678c884182ccab20db60af2e48c1182aca621db80520408841829c0ba78460a30ca835d730c2de072835d05ec10e2988ade1e488c225f80a621082a61db817a730609f480838e50d609b0958291825e09682698be1649999826c5a616398fd825d9b6645859a6a960935da87f26b9608f00d804207c56a700780360b296a5572d5ca40f608b2299ec13e8cd9a3e84b472938b45821c14a11950a71b28dde429608354590fa4149dad2c2c3a62c283d981fc08681ecb960f6607727b860d115c14a1155b9729782b26e55f2f34a8579794cdea3b387bd71bcae27949c6e39545f317c9f2d81cc0ae016820203c606f2d88bbe1fd8c0581acb6a41ca0671e18fd63d64dcb3528dc9720ca5e720606308a813a04480527cf832a6d2446330e8461243dcb63cd890d817c3e2135605b00c8409815c0660d28161814c5e676c544726985b25115d6722f9d65116cc3a116604f2bb8abe751604b2b88dea3954d8b264899a362604736b8eb5243c91224389ea39d604322e8dae1198c3a3a8603f28a835d245ce825e2891580ec2da0da60373808ea17fdd2a250d837a4c2451318885117ddc05a2d888a630fc7f21e145131448401117cc3e1174fa32938fa17a3ca527a3456f0cd856d7c6ca3a7fd550329395015a2ca3e5a2579308a97915a9ca625a956630ca9661797cc3e7c65d772649e5d71acae275d400716380050bbc2e60bb456328f856155cc86e310553f21a8df655c8c7e25a9f7654f8e662e99c6980ccc8625e88f180bc7ca20f602b53e8ec253d5d1721a9d157ddce0a3308af621a896a7dd9bcd6e8ca4e6e86023303a021809c2025dd470f1c394511c9c72671160233028b597aac1a67aa601f21c8155806cc8623c88ee21b9f1a704849d763c99676360173339d91804d212253949943bcdea3b38ea23338cc62be899229790ee28c803a1f7600f2578946486600b2b08b11801cc7e25e88e515bc56e6d2600348a96ce4875fff21a89297fecc923995ba32ae9ba17fdcaba26a545f253945d7fcc86a25a88f1764c86a7645b7f2648af621a896a7a89b7d71dcaf671d47ab1ea89c954fcaf621a896a7a89b5e31e8c6a54f4cd721a8cd57fbdaf63879b297facfd6420496721a89667525fe73559f7171acaf67a8953d6dfde9e71a553f2d69b7e54f5fe321a896a7615fdf21a908d68bc96a6f359c75df99c61059a2d1f4c7d228c5fdb1b882a97f5cd3e40e5e8b2af9e897f4d0c23f15fcf3789b597f2c63e4ab452314882a97f1cdea3b38edd7f0cd3e76049d741a89d629690bd585d6163aa5fbf2e79c2d7eec09a0b24e230278e21748cae67484f673f28f657edc9ca70690696d6cd966d65d2331f9d216e0c2a26e040a729882b20295fb30a28ee915ccd6615c5faf0ec83ae1a95c7b35d9c797eacece37a9ca5419cff2419473336b8731753d4da0de92c51ccc73275388b97e9c37a4af5fa335390397e7c1860aa54071c39405261c9862135f9b4ac9f970e2924d7e4c37a4ae5f8f14b82a97e2cd9a73d4f5f7118f5e710454f034854d7e1c0ba0145d272949d256e0c3366e05d2f74b88e9)))) (q (q (q (ReplayFast.packedGroup 6 0x1408f523bc8f4e3a9a02a57c8aa22a7899a26589922838cfe33b95fa57f89223108b7a83295b2847a02257b8886439602b3439d41756c63e5a95d4354295f6756a02a750a18180ad5f6542805e1088b823d4904e2dba02a57c8cfa7ba95fd80add5a542805e1088b823d4904e2db82aa087821254b956212595fa81ba029860c21a54b5d5b542805e1088b823d4904e3d38efe2dba18257c9d5a33e95fd756d50a0178b6e1088b823d38efe3d4904e86095f22ee8d1275661831fd80f202b80b2558a02b570a1c22ed8c05756d6062a8899a2648a82301878e1f887f258095ee2e99d5a35e8d86232a1812e0db3e0ee8b822db858a580a19257d4503128850213c95fe7be95c1750c9927505507541a02a53a5d7b1fc9d79887c5de8876193266899286462335a6917988bc6561bc5d431f887f21fd95ee75095f188ac9a6580621f392a21d74bca9e2648a8274b87b17e1c07e265899e04e9f8527fc9fa27f46ab1e186aa258502308490213c7c20a3c750232269021889cbc27b8a2233d98cb1783cbba01784221fd9e0e6cf566f229966d887cb9a362621b228967168ac3e22fe9a29795cbfa79555075418ec63af94ed6f2ca3e6f26217189862a8734e9f2898e9e248491b2bd8a0e2468ab507bc14a07b61971d39f5e1d55c3b1629c3a16b61932e38d85773cef2317469b2f083f510ecc2212b84391a5c69a1a54f1f02d8f1d408e0ca1fb9be64089dcd3c7c4c604a8f1d716cda671660e749592220e192c975fc7ea43140c71f2881203188e54a0c33275f4f472b08a4e3d192817dccd4a7dc4a0b28b8a09830cece839606b12ea0c175ec06281a4dcb2908dc954fcae654f42bb2b382b9431c07a75e4b7f2df90c5291cdfe86542832918281299cec62995e6736b9e65832cb76832600b2de8c156decabe6de6007145a191155c5a2155467b18486797d0c22a7d05cd3169906d0fec8760fe40772df80754a0cebe7344e073b3928115cce0615c5ecf021a051126c48654e400b1268009117c15211755c714193c22cd9ecd54fd5c654f5c073b39c050aeca420ae5c6b2979c6970acae6801578b3b0a00915ccda615c475f5e2a155104c75e10480d670a44db0b69e86136444330781323f48ea63f88eda4278f161108c5e1b2817175ecb8675e83bd6ebc0c26eb460702685e20f3451b1468605884cb7a6cf4683172930e83c45cb01a88a2082816909bc5ca1a0826e1bd59ef16685a267b47ab2b787a9849cafe2ad8a160d85ed72de9ec976fca620428319143c50e7b54d033098c961bd437f0df8d01709cece76f4cdb33682da1d281ea849836e2899c25883cdea3b38ead882cd3e352a1a648750437e391790b3cd9a0b39041881cae27635cfb5b88a2e73e8cf642861ff87f90a1880dcfa87fca2e5b861fb41693aa069890d714cd9671461f7378870a5c85c532938de23b19c516cecd4a6ce61f3298887987bc1d28435edb26081867b661eb2fe977f03a977d879ca5e2b889c9876c97a321a12d820df8e876912944bcd4a820502f44a912e0e19135389ce26394902d878c2f20da61df1d187be0bca0b16deca3a6de61db465838e44d61d72ac8e55763cdf676361d329789c9763cafe0cc9d8d869ca5e86961cf2a88a9628c48032928801872cc1a2de95db3149bd67b24cbb2a395d932dc52a45e4b1732d8b1632e61c70e3922d541e1c680a9505772ddca39861c753f8eca53c61c313c93c186fcfca3df4f1f3068f1d78ac46a4bd5ce70ad88c122ccaee2168f3222c542704e9e2a78454233af9c463529ce5507d41e3b18eca509541f5088ec250751473af914586ecc961915e8b1c79e8986dc6de3b961b307a8cd586bc28e2b48d9684861ab2ab88e5869c2b627461a31d2a03b074a03922ccff622c619f0b683620d781d21d456a30b696a1371ca423528dc5866cd9e3a0451f1479ec976dc7467c15d6770a9d6516dcd5616d500f2b99db536eca8a31045b772c86c20a385b51fed00e36e87f930fc06230f619732f8c41864c6224c05b7f2b79b7d6ffdbfe180618f0c4830228c618b101930236a91053edcfb64d1860183ec28e8625e572b2a0f9651de566518e59862cad279661872289ec1860ce621778e55397cae237a8e5d19ec67a16e857985fc8ce5d0617b2e49d0d82fc13612e890282f84456ebc4f67bc52ef2ef8c064bb9bad3c7cbc224081be32c8fca3c74ed70e7813602b8ed5754ca5e3fa478b01f823e754407701d878985dc0be0c1811185cc4f6102455709585551a1c13a1a1616f0c2865175cc08a75c50c726980760958d1e16890c5835cc82835616b3c48169859c4f27d3614f296811d5a2e14e5a261635958ab2740615f0749699856d3de28c61571f0894a2445ca33299ca139fcde239f4a733678e75299ca4e3658a722999721854cd9639d51473528d96451606302e807e8184e777a58ca64169cb63cd8e7624142830a089ad853d02a72d90f5852c7363574ad700c819122bcad605788ad) (ReplayFast.packedGroup 6 0x3a68dea2ac925e44f93d24cd513f37a837a53b50e70e28dea53b4fb72898eb13d2c0260454f2b37a943d104c8be1044eef3a29b15362cab25958645340ca7a3ed49972659a11309dc0e0c6467f297867d2e0c2da1924b7f2ac93d12d7c4aa12e9a192c6ce8a0d84a7b13184ae618a0866924997108994d20ec73674a416b05a966e59f478f2de999631545d72de9ebe41b4553377832229e8675140c82642d43a32cb81750b1c5fa1934293565969e269967105ac89e886401700595a60a484822a98aa2266899e05a85be160857e18486b105ac016569829212295fa12095e2121952e05a950a2a88a9e2648a8257782c617885e65619602399834a3878b7e57b9d1a3cb821a23c897e47342c700595a60a4848257895de0b1848a57e848654b8a9e2a09c1257b88f6229942d0b1c0165698592165958617c96010a4c0165699c1e58082920058606569429300595a626495866f895ee269829257d8b9654e85d654b95e20d2928d0a4d58600595a66f895ee269816a28589fa0c68a0e27e816a2fb884a54295ee1fc89920bf926505ac2aa00595a605a9586021a0525808aa22a789922a08486120848a54b95e257e8e66387834a4ba89a657b9d1a3cb882623c416b021899226785e20c282c5005c0165619d4214040172a98a16005835e558878e580807220e95f60aa8aa2267852605a95c21068bbe02d8b823d08f5a0fc96fe12f85fa5798c26191874e17786b505ac2aa149850200595626eb963257f862257984ca57985026eb95fe1e3960201c883a57d8b6e2a98aa217e861657786ba095859a0f08f3e3e6904a0e885521968b1a5788b5e177960639086ed005c5021e3960208c80ba20e95f62668992005816a106811257084f287096322c8863e361416b01c8b823d38ea63d28f2a005816a57b85021e3960208c80ba20e95f62db811204582fa1f887860a49f8654b833e22995fa88795e2169926e82685c6577429301c8b823d28f2a1e396020ec95de095859a44f829217783425784017265816a57b850201f952e00588a634195f9005c0720aa850208c80223628b823d38f123d28f2a01f952e0cf8a8205a8a9e34087e205c8016047927a0be88f612495e21698291362c83a57d85022a98a1610695c213ca16658c86220d84d0305a95ee140878e580823201c883a57d8b6e26787864318ea61068f4e57083c2859858a1668d02577499705a95ee20e95f61408a9e2838a8227e95f220f87ea265807e54b88ea0cf889e4b64997140823202e811505ac2aa140878e580823201c883a57d8b6e2668992267808a74d8ba62099c2e57c888605a83c2162859a1698d8a57795e21b8858105ac5020228f4e3d48f12413816a0ea956e570416b14090e605a478f140878e08c89952ccc08a7ef4997558878e07f807220e95f62db85b20f08f4e3c4850208f952e04a9efd1e3c07220e95f62db85b20f08f524138f3e7058eee57b8b32511878e570416b140899626780ba7e1805254b812605a478f20e95f62ef841a55b95627b895fe33d878e581556f140808a20e95f602e81161f892e1511c50202283aa030811620995f2511821655b5447265899e140808a0ea80c201481260aa883a57d8b6e0f08f4e3c4899205a952e05f9c2e2c894452ccc502022883a57d899222190b670b9fbe1f888262c88b3257e95f2228952e7e1956208592e2570944714080c2103811218f92014b8cb6e1068bbe3014eef01c883a57d8b6e16c83c23d38ea63d28f2a14089a64f180761f888862649f5a487483b14089927a695ee01e8b864b8883a561944674b9602269921e16c83c23d38ea63bb93c601d88861f89f5b04798ba0be829e0579dde54b5d2f177a19120ed2e214089927a695ee2e1807a0aa899e0c280820b1811e16287e220e83c257c8f4e3a98786226889e57e849654b544757892e214089927a695ee2e1807a16983c23d28f2a51195f220e811e0be8342826829e57789a658085c6864544724d82aa14089927a695ee01e8b8657885a60f08f523bc8f4e3c492e20ed944674b8cfe1275d2f2a78a8201f849604e88e6064544757b9562511952e12595fa22695b233b95fd511c20a04aa0554b8c5022649e9a57b8b8601e81fe74b952e75095864b895e2169823209283c255895f23d3812a227a1694b8c5024b8824a57c52e31409d2e750958654b89927a695ee0cf8a9e2a0893622788ea51192e2177a229750c992267830a02082c174bc23e140544714089927a695ee8649446580556f55890e77e1822254b4b8b1f8811d140ca9e2838a8227e950a750a02a57c850255882127e390e62e28b9257e88e657b884222687ee48c50e7750950a43984165708bd20ea8cfe33b956d439df8e80a95f25428502558821202b8a0e2a789260178b8247a91ee3d389467d6450380a95f2750950a0178576570841602c8b823d38efe14081fe08b80ee03c82fe1f887ee56195ee0279d2d140d50a750857657084160178b823cf9c16)) (q (ReplayFast.packedGroup 6 0x2299b0d80fc2d218346df1cf86dd80ac6fe7264b0b2c288e57fecad20a3a121031c7c603143f710583f5586e0825865fbf2d895b1408c062408468304a86813d1ceca3d151472909145282ca162825f93107a06d1aece021ae4e9b0178e993cac8a63ca42832b482817e1c062832451303385111eaca5e1ea5f5b025a17d0fec9720fe5f273318cbe2d6e0822d64dc77eba0fd295cace37142cf29582cd172c12a172539312e93917a2c0e284c5ce32ee9ce1642d90a0cf97fd798c5de7205e2336c9ced1e8c13e1e845ef23085ee40c5cef2898da673b5e1b24084c68895dcf7738f5177ec5666da5deb0a9856d247e1622478369578c2e21d095e1778cc7e25e9d4284b5d676da8c25751ca5e0ad9c8230985c66da4877330845221d47d32bd8db21f45d4321c88c21e4897a0a9a0a9309c2da3918c2574be0828304e5f3b38e5d5a6d13e5a647ab0ac87a9142c50a337569f329969d74ac3321cda11620e5d1733e9af544fc2a60ac81e1071c1c604148830b68e462bf833237d9c1e7308ab644f888159bc1d20b6966d73fcaee7515ccf8288105722c9720fe9ea27625c276ba99a21069a0d707c1d683b5bff2a381e20d740db28c88be0365bcb07a96016a8cc0e6e952fb1b892f96a7ccce7225a4b8629a211b7e0821b75a0336b87468378eb51b7ce021b759ff02e8eed665c74a49bddf6820926d357cd5e42858631cf93b5606ca86310577b3ac8eae28ba0b1357c73e28b8d5d1aec73e0cc86b95bfc07e62e81912d4cb52127569f06ca05d59fdbd680256732a9835d59bca8e0d754471fd944558fca8e4f4563775a81e6014561733389760759e21581cece88046df1b79c25072c1ca03756030b6a14957fc73e77e42870a194d957ecc1a175487721d8c4119cc6724424ad70078ad557dc6ae24855f33679e891abcaaa2ab86ad57bc96a4039e7a4c7475f3a18ca606c875d579c85637e4a7b29e9615578ddf60788369577c2aa0e3852e487539b1b99fc54a3c0ba745513f2d380513a5dcd63b74c7b1d18a7a1ef4c6b5398ec65374b83075a0152c2cc6a31e491b1b8913d1c6cca6243444b1b6844a84e42870e29251053c0d22838ab6246814d09fc27e0a192391b5d42a50f86ca4a8469f5da99b61089b010bbc2f20d741071948b82075a08225d82da570835e2ab928e04182ee0ec89762ab928e04181ce3338b0a1a7830a14b8ce633d8cba5418e951a7c3b22ab928e2a38cce25d824e6ad852e3398cf61b58cba1c695061a7939a45641070419e86093808e6ad55d751094363b194394e1d3864dd55cb33395c12e0c1d614b95ca0bc8b81572d5ea1ba55c3075897624a907a2aba03d0bbc1d601482ee5a381cd569d36e4da8ec64dd558752494863b1948955bca8e1ad55633668b4554edfd2836552f297830a43255173488db5542c01e00c819d511c0b22ef9de150bcdf61ad533f2a18a8e05553372b29bc94cccc2282f4dc32bb8dc14c7caaa7a89cd54bac992851528f25d89254a0c28e2b495ca72c526f0788851499c86a7a8525f0089e61201cb2220144d3069842a13451cf858851a0da516322f9681457c04268051432ac8a8e77a4e7b37695d639e513f37d8ae67fe50e706c9ca119cdbee19c41832ab8a8e060896e07588ea022824d405cd4a6de471b21a9ccd1c3cece56b47071c1870e1c0871a4c5470f1c393113f1c73e4a04f2b2dd806e1e14eef05281f13adceb633d8ea93a6cb6e1089b3d3a5e0964504e8b30884ae10f4dff7e4931d37ecae623c4d0308b9e112dfd81a086978d2d4ce622b981912c6d7665da8e125d7466f6b4866e6a94a7b37e8dfe3f19e19265c01e73f466f19b9a6919fc7020f89bfd192daaa545457b26597190dcc3722c68ab215e85fa192427f0a3827e494457b0df9656492838a51944130b89d6618e437315e8a8a37a8dfa19f82b20a98e027c98a5e2d48eee1bb8b1a0dc8b7e41086ca37f8e022ac8aaa2a88a8a2be82da59593d20d78e8a3a68e961d29016104a0860348a7a0e38d02489919a4584d033b28fa284a93e129ed4664fe853a6a78a7a67f457b3bb8dea38086ee2c683722df86ca0c88dfa2ac8aaa3758a8a1f78d8258f96363ca96564f4857a3a29aa26c58d0214e8eca5194f2b45e93323ca932a4cb828e38f4f2b2b6837a536828e72c902a40f8d363cc8f3a43e834e38b815a31188965de94b93bbcdea50e8f2a1f78d8237a8e021bb8b1a0dc8b7e1b28ab27fd94364f48eca3bb4f2b456915e2c68dfa37a8ab22a2867e0a982b27fda09e362c2da7309161340d43a14e94692dfce022c69486380837a36293152c6cab20dc8e024ac92a24b392ca3e892ae59590410a1c2864b1437337a92d20dc913e0b68ab22c68f2a37a8e0252386c21bb913e4398dfa37f8dd676d857a51b853a6a78b7e1bf874a4078d025004b7f44f8b7e0dc513f37a94ee37a837a4cd4feb2e48b8e3fa437344f838a473913e37a83724cf51cf2ac9656192513f37a925d439d0e6) (ReplayFast.packedGroup 6 0x4bdb0e0e8980a04b9af622892bd04bc3a26029b0e04b824a3439b0209699b60219eb26b988a6471829e1f88f210a7c11602e91c9096d2ca04b8d0e6c083a26029b0e09687e283f88263c89ae5096cd0e6c0824a24d964a5948cfa6c4825a106811e68883160c180c222f840e5a0a1c288c425b2ee8c1a0e58b62038a0f27ae9ec28228f3e3d48a4a6b98ef24139e420229c1a1528c024189b163f38d421ff87662c7412f0e8980a6c3976a016812e1f981fe08e988204a8d0e6c0825a6b98bae7469c127cc89a2162991683782fe3c38f260a747e704b83a2602976a0169b0e1f99882080911a47188a66b99be2704846a17885be8379a6a6459aa63c182563b547e704b976a33e9b123439b0249c841e688851223e84f203384026b49a6a18584b619b86a64a5412f0e8980a6c3812e0e8980a6c387e242287e66b943a36c392ca206824608f9af65da83a2121849a6c087f66f89ae6211889a4b64e734089ae5206db0e4b2819a11c848669a99b639c9e3201f81925bf81463c59af646d881a6c0841a6aa92e1206daf64b29e822069ae6249889a4b7894e47151b746d895a49e4f176f195a139cc19a12199b611c9a6a5da83a26bd93d67b58f3e3b68e7262085863c54e73066848666d9ed63d4904e2de9e3639c9ae54b8daf66209b1224084ba6d390aa6fe858541fc8fe83240032db8bbe4b8907e4209c163d083f20009b3d6fac6226b45bc708f807e59296523439b021069a2285d90f203083160459f46205964f18c8a31568c07e08f9e6a69a8b7a3078d0e6c095a21f888266b98cfa0ef9b12583cf524139ee9568cd0e6c0807e08f9e6a69a8cfa6c48bba5e4811662080c27159a21544c89a43153d7343869d39ccd0e33e9b026c487f27ba43a366d976a592965224d93d66b980960e8869e105a17a20a880e6889a3a2f48a0a58386327c89f4614a852656843a302589362de976a0179ed63d38f523bf8ef241383a239c8b222e49b021fd9f9230180f26888bba02aa1726c44e73025976a7439c2e1f88a5a03c80aa02b80b26209a2215d84f239c8d010e8c1fe2569e6a0e88c554f5d9b62de976a1fb889a7e190c63a9869e42795b233b9b11058c16225681714bdcd066bd523381c951230151af04c8c1e6458c560199bc5422d9b61f8908a6bd88226c0869e33e9eba6c4508b66d8b7a5da805a08788a20c981766c48f0e6f49b3e33b869d411cba212292f53c8cf2a3a9909e7ef8f1733e9b11313c06e6fa87852ffc2226bd49f71dd8cfe21148970868175059c21e22781651f9d9b65da806e2298f2a4318fe21a784163c59a228378576620472708d81150e8cc1e69a432705d8f2256c412f5da83a26bd8d0e33e9b1204b88fe7e38989096cb62229a10904bcc1a6c08bba2d8976a4b296465938bfe6b990be66d869e7b59ec28729eba3cf8f4e3d48abe2259e9229287e6412904e416906232a8cb23008f363658dda714872627d8f32096812e0c94bff3068bba2d8805a22987f27dd91ae3f48ea6411904a427908a32a8c4e2ff8d962b08d4273d43a308788a20e8923214b93d50e8c8a2087805a1fd87ee6c09ae633b90be6c499b63068b7a0e860c304c812a8309a69845c7f61fb9b0285e9ae5844c8a22279b0e75c9ae5474ccfe6c051cb081988146fd1be4728ca647460ff22888a66bd88266b960df04a820205860db51993fa0f89369832c7e226260c301398810fdcb7a0fd60bf52e94da1de94a1334c74a334977982cd2b24b5870a4ab605706c92c1712d2b24a687024ab4c3b6b9a05660241af30ea08506adc4a06b81aa06d9219712d1d64c981b24bf5aab6eb9a2143ed29a4ac87124b5503f4b38d4a4b14f3b3529aa934dde5e7124a772b49c4240f8d363ce90fa0d38a767d552534948d4a49646733ec870a19c60a3520948a352948d827c71e7475c877218e817eddcda4cb4b132c49cdb0d490411e8c9921e84b132c482fa1944b134958b120aa94364cb94f253a8d967ed943653ca1ba5218b7251991964638f7273649e384489e1736d4f25218b7251994ea36593fa1c49d9a44390522b88a5e2648d960b68afe465918e6e59cda52889c64bc9de252e9cee53296ae14b922173bc97273b9ca9736cd9673693697eddffa5365f6f58d82a67ed56af329894206c96ad578cbfa7f34b132c4a09e57849cf37789cd578d32e495943653c94862dc9466465918e53b8ed253a8d4e7db8f731d082da3dc9b96578609f2c4932e5a892552c4cb1282894ee4fe943653c94861c4a09e53a60a3325932d2c4d4ee4fe943651994f22b6871e747910a3948b1235394e9827cd4e39e609b1c78e7b2b68e7981bc15e4d74a7f0bc874636b8a7d80fca5e0c649870438985403cae631f900e2599ff274e8e6575dd0527495bff0229bfd20ec33220e513f44f88c143dcc2202c8bc212b8f670fc8f6632b4e6b0668ade75d4de716e9b6914fc53e39a47fb78787fa43d46770f8860110ccde610c86750fac3ea80f6057))) (ReplayFast.packedGroup 6 0x12f01f823e85d4127026812e2219b0e0499b022d8806260281760bf976a0c988ee2eb9e2a7cc91ae69a42ff0bf817604b809a6c381266c080626028886016841e688851a23ea0066209a6a6b49b466fc9eed0bfc17604b809a6c381266c080622d888860bf976a6eb80866888bbe33e88ee2eb9e2a69a8c1e7158c56620909a08c80ba42181161f88c050bfc12e0269b0e0499b02018980a2d8805a0bf9a220c99af608794450c9ccfa02642ff04b809a6c381266c08062602805a05d8b62221851a23e988269aa0de3078b2d05dc1266c0809a66d81761a7841a6aa417704b809a6c381266c08062602806a221a0f23d38f1205d8cfa2ff40632d888860599a6a0e78c1e0e599b6024848601894120f39be26c59ae61d880f25da9bae6888bbe0c940f36f89ae61078c3e6888fd2801860616f8f9a6459aa619b8555018c39666d84860599a6a2d880625da9bae6889be26b98cfa6bd87ea4bb82fd018c39666d848602488860189a2203c9af67e490823f58c3e0e840f30599a6a22188ce6b99d7a12a8686620406303884f62f7851a1029be262080aa6b9a09230f80623f88f0203c821274543970599a6a30788860e5976a6eb9a221069bae6888bbe0599a6a3078b627159882315909a6f4a21201ca0f664543972d888867af8e99059c4ea30d816d049ccee026c4566c0809a04990465da848a0029be26029ae6824a0c22da81664bd42bf2e1807a10580b21fba0667b441bf02b821206f412766d809a04b88861159b022db812669a82be688841a0e5980a1ff930e7ad439722188d223783966bd42bf02682be5da9b12308812e221840e602a0c21ff8f063b6858610f988212884b66fa9569103c8d21f992e10afc12e2218e9a3d38f123a987fe30f82bd049d9b61159b022db840e0269b1204b804e6208126688841a7b88f5a3d083be7ad82bf6b988de602412766d9b022db812e221964a59484de11f8f5660280320088042049806a05c8f0e6f49b3e7df869e162840a1008be2185862e036a0960c582bd115ccfe026440f0268c8604b432718185be1039915058d76a0589ae5026db126c3812e221809a6c09fbe424909a3b69be60c984565da881a688889669a85863a2988204c980a1218789225de2a11a8baa2eb9b166b993c61819915206c086592965223e80c269a8586620823287084f27c4811658c82e229888bd115c3266c4812e2219fbe4278f124269be64219092705964a5948c3e6b9881a688841e7e490727b89af6128a12a130988222d88c611a9ad21a58455206c12e22188fa6f89a6a121980a04c805a05c43276c4812e2219fbe4278f124269bd24248eda70599b63a6976a0c99a6a16198821ff980a1f99a22106a0b91ffc06a6d147e713c83d702e8d0225997910c9c12e2219fbe4269bd266d8e9a5da909e3c490927058326688841a83c9ee2602988211c87890c9d9b63a6976a04b888613786fa58c816e602806a7df817204a9882185a0f6825416f11c9d95026db0e6c4812e22183261268b96602809a5da930681f9e2a69a81320f59a223a28f7a3c4817205b806601b81fe6459ae617c9e9a20c8ade720811d0f5cbd20e6c5265a0409b126980a6c4812e221805a1f98b9630688fa11a9a220f593da6f8839a2f0809a6b999161d88b7617985be6c5840f6a993c63479da10c9db0e6c4812e22199b60c9976a147980a01a840e1f9da6a04c81723c18eda16189f2620857684a440f04b9b126c383265da851e602872668887666208f1e103476708c80ba1398eee25981163439cf11c9cbd21379681147d9b62de8c1a2219b8669a851e6209bb6161451f2de97921f888326b983f356c807a28d87850c9d9b62de9b120fc980a1478326688451f017812e22184167b28f4e3c488950c9d9b60178b7a04b888615d98820808325103cd0e6bd43f32de9b1204b840e69a8726688a12a02c84162f0851e0fc47272de888615d98821618f7e3bc95b1103c4721039a221059341103c47215d84de620931a1889ad2132927d0e5dd7e6b942ff1e298810a7c0ba1c9425b0c29e71058e09230f9fea7ba412f04b829e41181620e59af6103812e0a792ca09692861f1895a46e82323399079058c3966bd840e1f899b604b829e0bf980a01aa0c24b2964a59484760589a6a3c38f066f4904a1d99ae67a0808a20b9b022db9eb61069a226eb9b124e4988208ca1c285d88bd1d9cb862278c4d103c12e0a782fe6029d728449ae64b687ea47442ff125823e066429f04b976a0bf848a002980a0e59af60a789f60e8dbe26b942ff04b91d25da83966bd83a2602821e04ba0c20bf99b50e8c3966bd976a66d805e04b849606681fe08b988202b83a21f8840e6c0869e21180f20258efa0678ce641281426c4939269a440f33f812d0e8c12e0e59af65daa11633f869e49d4397341812d0bfc05e7c28e990a7d0be6b9889e1fb92d9096d28624f9289)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3699313056173605),(1,4370085884745253),(2,62212749),(3,14311925769224),(4,5299826029448941067),(5,55399466),(6,7154040715702963204),(11,17556679805061),(19,62215823),(24,1211133905107500517347900),(29,22280832846357),(35,14592727393421),(38,9023579756722204),(41,15146926027397),(49,4259152724754796169),(54,4439367835574685334),(60,42612975183081915293256443828064244233),(65,7295555907166858),(71,26883465353),(72,220001),(73,9023442317768732),(75,39656073),(79,8811378329066123),(83,2309849959943228694671),(88,317387438039933417219712645160),(89,62740109),(90,8318039591262733),(91,31452649101),(94,7508385767961233),(96,7297273896444549),(102,27425579149),(104,31859766443),(106,14179607584783),(107,17273598858895),(111,4866742897996469257),(113,3754291685651981457),(114,3572702457211719815),(115,14321487258247),(120,3500961729889246852),(123,6133853018201734),(125,14179607584911),(126,9024618896928981),(150,26882675334),(154,64317079),(155,32932980379),(156,12252775786643),(159,28494031381),(160,23376048437785),(161,28494047261),(164,4403831274281687125),(165,7825802243693735),(166,20492642438671),(167,14389251740292),(170,172),(174,4512205833284164),(175,1025256141130255059465),(177,77879),(179,7444210364093853209),(186,12599998097555),(187,24603604110),(189,6838365632402564),(215,21381065870),(216,25543128214),(217,25543128206),(218,25543126158),(219,13078081645710),(220,66975412),(221,73759),(223,81048),(230,30915513993),(238,20073077033476),(239,39209685029),(240,20079522630148),(242,14315832778760),(243,24204364420),(244,30648916133),(245,8387991441316489),(246,30648912516),(250,10915272581733895),(251,10351222040580135),(252,2003440213277313573),(253,3842113202309641),(254,61710025),(256,24473325190),(257,30917876903),(258,30915776134),(260,595841864648240012910748825),(268,5660290128466959898),(269,20426534929),(270,20493317461543),(271,20492643227146),(272,2999563005083423349252),(273,10492234943714826),(274,8984889764174495),(278,17273598859435),(279,27291900075),(280,17273598334602),(281,16105367754378),(286,114357),(294,61164173),(308,10637450623344166),(310,3843905729190507153),(320,14596634151561),(322,4584082397619377831),(323,32126883471),(324,50155151),(326,62738063),(327,317476979311080030559352445500),(328,89745),(335,586599205440266907706914),(338,25030561684073),(339,8670640303840903),(340,302676207383063020954211357),(342,10774259678340626),(344,1071787896534284404744),(347,12875144177811),(348,17418698454711),(349,61165199),(350,2143214871364120891942),(351,16654588274322),(352,16655125145234),(353,40026002959),(363,8597929985124405),(365,4263158111036445),(370,9436913024114189),(371,17350251342003),(373,3842391036414485),(379,14664815966901),(380,64309909),(383,12806296000167),(384,21311373730854),(390,4439367835580985011),(400,25145982616),(402,2310249386378032669),(409,3810949247288091113011),(410,187187),(411,2364612604068494342203),(412,2310320022336857117),(413,10911423350201897),(414,32530856627),(415,1126334332071099257370),(416,3840668213714445),(417,23123008132),(419,4439755827360402070),(420,2183901960995908116),(421,4006951489216804523),(422,2003120387992078857),(423,2365369207839256508457),(424,33862776929),(425,13081982624938),(426,923799119578130554884),(427,13975604524722),(430,17548612031647),(437,17342319852084),(439,8989426056512671),(445,16861283575442),(446,31586864777),(449,12806295993407),(451,17557487708845),(454,7444458922175127054),(456,33864349793),(457,31317642889),(458,52260007),(460,66942647),(462,34426681007),(470,8949980403936398),(471,2291985805262741009),(473,4295746396267290249),(475,7085755747341444),(481,11406618723912196),(483,3842391036414468),(488,2309849961116707397773),(490,28642194053),(491,15696548434117),(492,14595962014340),(493,15695473642116),(494,15696547383940),(495,17626477194911),(500,8142461599575702),(503,33878534261),(510,159987345389664694688725371972),(512,11547633910583816),(513,33887211220),(526,1792709036090150429828),(529,15970888681608),(532,6838846670838916),(541,8812342414243501),(542,8986886527348377),(544,313731750881862328265608864388),(547,1795682111209822756312636),(555,11686650724760081),(556,577126495305366597022732),(558,34426681015),(559,8142874722520726),(560,28642218644),(568,25543126155),(571,16245767637132),(574,44912293),(577,11759152459977801),(578,11757088458443790),(579,7444458926201937422),(580,11759150178274318),(581,605636407630738981682190),(582,17418830575277),(583,4600722195060965014),(584,16383207118022),(585,14321487285390),(586,16383207117966),(587,16383207115918),(588,16383071587470),(601,31998188233),(609,8177644761330321),(613,24199113351),(618,11970670340647492),(619,11969020535539732),(620,11970670340647444),(625,34017225417),(626,15147331848340),(627,2310247114462751261),(628,16796599290004),(629,8600133716494996),(632,2310108300318102033),(633,25855734900759),(639,17209454072986),(642,30928359063),(647,31320526473),(657,17555203658922),(661,2310249385299310647),(665,4476743352096318),(666,1796421422760450411498044),(668,1182882868545022357039),(669,1182847683689335498764),(670,9024753373904034),(671,8985027473132703),(678,48788511),(693,27418237575),(705,12393708111573072),(706,1144938034923066876855458),(708,8949217221441565),(709,25168269057070),(710,2365587071120497211400),(715,18500196812876),(716,16315023723145),(721,2310108441118816336),(722,1921456566119264700936),(724,317525549293511676366122194052),(726,16661580728482),(727,4294052922707957263),(729,213789),(732,4512334934207005),(735,4619014006835814417),(736,17551303458449),(738,20438913609),(753,6130962634424366),(754,8213862748890262),(755,11970669802986004),(773,12815647311435819),(777,1995748864086720455825),(779,8425243860378778),(780,196477),(782,2365441548558075468348),(783,22279223282185),(793,8989434124272802),(794,17483235115604),(797,17626203257013),(798,4620673727437030559),(803,4566454682265155757),(805,49114783),(813,89758),(814,17626205091995),(820,17626457521806),(821,27836898958),(822,17551295594137),(828,17688741645454),(832,14179603651206),(845,2171499380147937171098),(846,17212950832818),(854,2375008110893843709590),(855,17555459489422),(856,2182738192483231761),(863,4295601049061874729),(864,33887201460),(866,1792258112626897789572),(867,11759150178275854),(878,8390129952855210),(880,14680278366460442),(881,605413898233909788423824521),(882,13237930111324245),(883,2365583970761425308180),(884,13238136269744693),(889,13012316268691),(894,8917891906114700),(895,26885014088),(897,34291969231),(904,32935873173),(905,310076433066994231655051324),(908,15971963998916),(911,2256100635178203156),(913,21380014731),(916,213885),(918,17626207213756),(919,8989429549594786),(922,4511425430014730381),(924,619897339777031492435189257),(925,1182883607762180018735),(926,1182883855705268844573),(927,13449243305475131),(928,13449243307596862),(929,13449173369910831),(930,20493313527306),(933,2365748992358908262562),(934,39219120649),(935,8989016565060799),(936,17626477227246),(938,17626477227198),(939,17626477223102),(940,17626476174526),(941,34291182782),(950,199467),(951,17626208770748),(952,7516303143849202714),(953,17626196965563),(954,276136600307031751799606276),(955,7259960828305030),(956,208749),(957,219983),(959,207625),(962,201485),(964,207629),(966,207631),(967,3912966606691853),(970,22279759104525),(971,28506688165),(972,7444245549811274778),(973,211839),(974,13414058667855957),(977,4477021459104336),(978,13763663172230),(981,16309915047562),(983,4477021452532756),(985,1164148211437266816518),(986,217897),(987,8670227180917398),(988,3843905249899789977),(992,211759),(995,217903),(997,221999),(999,66650652),(1000,4406374602403381),(1001,211767),(1003,17419646114492),(1004,26268053304887),(1005,17626474057406),(1006,1007260601921215665156),(1007,17556679805063),(1009,17548748612767),(1010,208751),(1014,33212975304),(1015,11974536395310),(1017,13238136266076215),(1018,16042431721685),(1019,17418838702235),(1020,217929),(1022,213837),(1023,2183160955518882316),(1024,1071499419523797518348),(1025,5912985871642284561),(1027,4566455299665140412),(1028,217935),(1029,2310249383822924361),(1031,5660817893912503325),(1033,207697),(1035,51196048),(1036,32805067465),(1038,13238136269221943),(1039,28486986268),(1040,158),(1041,62212745),(1042,199535),(1043,208745),(1044,215929),(1045,201581),(1049,181065),(1050,16797136956052),(1051,20080730589717),(1053,16796599294612),(1055,14389788843593),(1059,34279888073),(1061,10915890115400214),(1064,17556546614943),(1065,2256065247200966173),(1068,1016519721563463126084),(1069,14595962014345),(1070,4439367835568378503),(1071,27432946341),(1072,34289608370),(1073,5232362016805),(1074,3970782161138690185),(1077,24206461151824),(1078,3700107475337940100),(1080,8989294401258658),(1081,605636478632801317969425),(1082,15695473642133),(1083,1206541406433952425128598),(1084,22454278793),(1085,4440864526978569),(1086,17479757233692),(1088,15147331832453),(1089,17626478013678),(1099,2310249386641487389),(1103,1007758479850705944130191),(1104,9024612846361243),(1105,8744182524478),(1106,25144671889),(1109,8949633556182063),(1111,27419025549),(1112,4006810747964042377),(1118,81040),(1120,17488603838504),(1127,34142487137),(1135,4582917178604140560),(1139,8985096188935830),(1148,8318658069502604),(1151,5280754788997532676),(1164,970295055908102478345),(1167,5279627789579062276),(1168,6836922121784452),(1172,14588962990616),(1175,28501420683),(1177,31058927309),(1179,13080231231108),(1184,2182737021564630028),(1187,16383072342663),(1210,8918855859934362),(1212,4169151857939541654),(1214,17626207188653),(1216,32125836455),(1222,31320530087),(1223,4566489796305585314),(1228,2002452160196910598),(1229,23380213668425),(1231,15209858668683),(1233,215863),(1249,34125183528),(1250,17626201684141),(1252,12885122160547343),(1253,17482427457071),(1254,17557477485229),(1255,13558175830662),(1256,9024618089248923),(1257,28628559496),(1258,25146769038),(1259,14311925762056),(1260,16448965138058),(1261,17626474052795),(1262,17271987721866),(1263,32939009701),(1264,30915776143),(1266,27835850399),(1267,13833995626641),(1268,25543128217),(1271,6836922120737924),(1273,31322889383),(1281,8948804627494431),(1283,66665598),(1284,64309901),(1287,8954171206451758),(1288,2292234983696791069),(1289,7262022815260301),(1291,8914590545564826),(1292,17345809543797),(1298,3717308022226184239),(1303,7260500635446289),(1319,14595398087252),(1344,28506649177),(1345,66713729),(1346,27425577607),(1347,4023836959047710761),(1348,3840672517083173),(1349,17487963212982),(1355,7755226541011593),(1358,1211282345727947841299618),(1359,8915898634172058),(1362,12805221734029),(1363,10317281478887464),(1366,15897598187146),(1367,11496591528580),(1368,2310107478105301047),(1369,1201790322956962565274778),(1370,24473325199),(1371,8811305308611754),(1372,8812479994763946),(1373,12599998100115),(1374,34136982062),(1377,34140127802),(1379,4406377435939408),(1380,13763247907405),(1385,66650664),(1386,4406374609231892),(1387,17626207185581),(1389,27028959889),(1392,31998164625),(1393,23130361487),(1394,34279866001),(1396,2143034725444812558885),(1397,34138554932),(1398,2237627809430260233),(1399,28479629341),(1400,1182883712694265601577),(1401,8917891906082891),(1402,25140472974),(1403,2365749729787613116578),(1404,2310318100881632815),(1405,2198916836458438424242),(1406,3912965939022357),(1407,34274623118),(1408,12874072011406),(1409,34291938975),(1410,1182883855705276723260),(1411,10316663003058216),(1413,17551299526289),(1414,4294759441364491396),(1417,17411174394527),(1420,24473325193),(1421,1912738515754624294532),(1423,29712006809),(1424,31318429318),(1427,4006810751189470870),(1429,34273574554),(1430,25414421129),(1431,32125834919),(1432,41756302),(1433,2310106995455191572),(1434,8530729735642279),(1435,15210534220433),(1436,28361698446),(1439,10317556886820389),(1440,30915776137),(1442,3876132708717076),(1443,27287956622),(1446,1968079487948692468373),(1447,2787748967574243398161),(1448,25144671897),(1449,14595554095751),(1451,1182883606523211701777),(1459,34013014681),(1464,34274623126),(1471,14045654620809),(1480,605636479971047367548990),(1481,2364936863241665028155),(1484,4477021453314589),(1488,16039743163012),(1489,4185614698131509797),(1499,3511010781704006969885),(1502,9024754715016846),(1503,2143574099672466477585),(1506,13378805574976060),(1508,26881104521),(1542,8812479994772138),(1560,17626474051231),(1577,6625950746819093),(1582,26881365641),(1595,4406377430952528),(1598,14169118380561),(1602,4185965305452853277),(1604,33868546606),(1608,9020688169978373),(1617,9024610562562213),(1634,31333124745),(1637,17546997218948),(1644,4546426507119125),(1649,2143575159334322085929),(1659,4620282292405036565),(1663,7259960828305033),(1664,66940575),(1674,1097399799597468485443113),(1675,31998188230),(1678,1996074744839839223940),(1682,1211282343754042326415398),(1683,4258096022131628091),(1691,34139075191),(1703,34279887502),(1704,4602378271506924706),(1709,26749511816),(1717,1921998830070982023740),(1742,2365587137364595366997),(1744,17418832654996),(1746,12252776573075),(1748,25030561155115),(1749,61723336),(1750,2310319824512790590),(1751,16247378778820),(1752,8918445423950011),(1753,17626478009534),(1754,23932512403),(1755,17411172293279),(1756,27836912270),(1757,213845),(1758,4511584128113225),(1759,3844364161122124954),(1760,25146241683),(1762,22860613667),(1763,16383207117454),(1764,193353),(1765,15146913442949),(1766,4511425704485265035),(1767,17350252669107),(1768,11971014608316948),(1769,8989020060222626),(1770,20080190573060),(1771,62738057),(1772,13766347526788),(1774,195449),(1775,11758256690334734),(1776,7155734524663464994),(1778,14250076356249),(1779,16383207119558),(1780,203557),(1781,187173),(1782,11841933744778),(1783,22183746186),(1784,51730597),(1785,203589),(1787,213819),(1789,12389946041485),(1790,201515),(1791,1045463497967181873357961),(1792,4168341099096118404),(1793,4602588412175284386),(1794,203559),(1795,3500503712831706249),(1796,51734693),(1797,199463),(1798,16863704746628),(1799,14250072158865),(1800,20081819273749),(1801,2143575933531698788393),(1802,17413595304644),(1803,15696548432516),(1804,49623189),(1805,8847524773337740),(1806,8598137485731893),(1807,13449243309435966),(1808,23381431069204),(1809,26267918594622),(1810,12806295944732),(1811,6849983639429609013),(1812,2292092597885236783),(1813,3736558609911311),(1814,4457805617201508002),(1815,6838640511356036),(1816,34291932831),(1817,32936921749),(1818,2365749697146938036377),(1819,1211263844659203900015778),(1820,2310106995454415413),(1821,8811239547181722),(1822,8918857738975413),(1823,17557481420973),(1824,16797136153241),(1825,1182883608651498277902),(1826,2337933950032466766498),(1827,1182342260393806694420),(1828,9024618898758332),(1829,2180108357854895044646),(1830,25550470809),(1831,34274623129),(1832,605636478632801317969422),(1833,17626208790733),(1834,16933634019990),(1835,11548799724179985),(1836,23380884744733),(1837,211791),(1838,219989),(1839,9024756740372668),(1840,10947106513543),(1841,4511425704498656907),(1842,27836125838),(1843,3735324625006304394),(1844,20080732949013),(1845,8918925657080994),(1846,31),(1847,13483184410629134),(1848,3912969837645864),(1849,14664815962777),(1850,31595798214),(1851,1088251064248307531203734),(1852,16245767606917),(1853,2310108442729429072),(1854,66942623),(1855,7444245411029359130),(1856,17557083483807),(1857,8847524772546700),(1858,11794748480203284),(1860,2310108442728114708),(1862,28507736741),(1863,13449243309407287),(1864,17418830575285),(1865,13238136257932841),(1866,2309344394049402512516),(1867,34291964578),(1868,4510276845343252),(1869,16864778488452),(1870,16864778488461),(1871,8318658068952716),(1872,1968278351810740695684),(1873,2032985753218765894289),(1874,16383207118025),(1875,55617567),(1876,16797136160921),(1877,8883743293020852),(1878,14595554882183),(1879,33887211188),(1880,4402138085548386845),(1881,1995749427243638925457),(1882,27824827531),(1883,11583989342064728),(1885,14821433001930281),(1886,3699591022661129),(1888,13238137075853400),(1889,17551438222534),(1890,4566279105339288226),(1891,17415606728351),(1892,31998188174),(1894,13449243307570735),(1895,16447085301386),(1897,2310320026237037085),(1898,17626204326588),(1899,13238136807418965),(1900,32930613892),(1901,17626474049183),(1902,1071787896534285455880),(1903,13833189533829),(1904,15971963998856),(1905,11759150178277902),(1906,1211263592351795425933474),(1907,10317556894713932),(1908,605380804738976608546262148),(1909,605636407631978352910398),(1910,11759152459979278),(1911,14038137640073),(1912,2337357418841751761540),(1913,4263158111562269),(1914,14662395310739),(1915,9024618890623149),(1916,1792546448899089960068),(1917,49888915),(1918,12874877315219),(1919,8847524773337796),(1920,605636407174237379394619),(1921,3847806284220272228885),(1922,185125),(1923,3912694289943049),(1924,7259957204163206),(1925,6849983638758520891),(1926,3912760448536079),(1927,2183831177381321289),(1928,4457592790163484322),(1929,979405834208519798723204),(1930,30646553225),(1931,4530250033173981346),(1932,27417975433),(1933,14045251968653),(1934,3735817413582200452),(1935,12393708110518857),(1936,12393708110520397),(1937,6836920371447819),(1938,14045668525700),(1939,4620674419198098594),(1940,34291936927),(1941,1118120682659363693064),(1942,2183901134749723156),(1943,27295046827),(1944,15146922896025),(1945,9024747328854187),(1947,28494080647),(1949,32946890917),(1950,17626203261628),(1951,17416687291012),(1952,31326309001),(1953,14657823253125),(1954,4186670233060135433),(1955,13237654550507049),(1956,12393711870976073),(1957,12393708111568457),(1958,31328406153),(1959,30791802573),(1960,31058927306),(1961,16860746704530),(1962,11761420202710089),(1963,6886012574018337839),(1964,14389802781321),(1967,20149464254540),(1968,3842391033268749),(1969,14321487269511),(1970,20079519484425),(1971,64309897),(1973,20080727443977),(1974,27566103185),(1975,12393708110519885),(1977,14037734197265),(1978,12674015933009960),(1979,20493050336783),(1980,32123735686),(1981,16311526185131),(1982,10351839440555529),(1983,9430856979715076),(1984,6021283025603812881),(1985,17626474052791),(1987,16864779537037),(1988,10464725373572),(1989,31856872068),(1990,23380216818244),(1991,2106899606564699736713),(1992,7825802244218023),(1993,17556010027170),(1994,6132957785692806),(1995,16861284100275),(1996,59853461),(1997,4620602260527876796),(1998,2365367375775979033105),(1999,6132957785691273),(2000,11978432912009),(2002,16383609769102),(2003,6133578140294794),(2004,17557085584559),(2005,3507191623460580272700),(2006,31327619725),(2007,17626477223095),(2008,8354461990884038),(2009,2364612251259747990581),(2010,13760163266601),(2011,71531252252367396711527904982933124),(2012,11971292707461705),(2014,20075361880580),(2016,16245362598540),(2018,2310108302739021879),(2019,145),(2020,12673878489058825),(2021,12802249225245),(2022,25004393018),(2023,53813901),(2024,6777926045390630453),(2025,27405883423),(2026,34291968205),(2027,25550747299),(2028,72387552951062352637466172199942),(2029,80992),(2030,14592731589266),(2031,25028816327244),(2032,13246177390424664),(2033,34291948220),(2034,24333544476),(2035,2310319753507403311),(2036,4602273061315110050),(2037,13246177388834871),(2038,66419387),(2039,34279889609),(2040,34279889606),(2041,11971012995617333),(2043,2365441970768929155664),(2044,16247378778764),(2045,47266868),(2046,4511930544056861),(2047,16383207119502),(2048,6378904787920912),(2049,62750375),(2050,12815647305127461),(2051,14175565029961),(2052,7261743898468936),(2053,34279889550),(2054,1040842787194150164454028),(2055,7224499296082059),(2056,8530729728574626),(2057,2364610771030647250445),(2058,25140474431),(2059,8178677569393348),(2060,7754676517034636),(2061,17626476174523),(2062,13080230441617),(2063,14657823254664),(2064,4620674413153048202),(2065,17557083487415),(2066,9024756742478037),(2067,1182792796278001277466),(2068,64309892),(2069,14162527789583),(2070,30915776139),(2071,5444222898795205134),(2072,1792546871317714770569),(2074,3910831196610054),(2075,14024149574157),(2077,10915273791532582),(2078,31320001156),(2079,31320001161),(2080,195),(2081,16105367754383),(2083,14179604701327),(2085,4618312934497517621),(2086,605636534121097378684445),(2087,13449243309403695),(2088,17345811114554),(2089,7259957204163209),(2090,984109663875323186975876),(2091,8142873914863257),(2092,17479759330844),(2093,1996002546301737705101),(2094,10505161318092839),(2095,14595961962565),(2097,19361210896),(2099,25549422234),(2100,3699789372880132742),(2101,17626200897197),(2102,24473288743),(2103,9431337881833988),(2104,34426678943),(2105,39919712),(2106,1182775521371123126825),(2107,25140474510),(2108,20080727443981),(2109,39132809),(2110,4265431901956637),(2112,21380013195),(2113,13150430245527),(2115,21381067406),(2118,3842111726177807),(2119,14179608895631),(2121,8811238468959898),(2122,2365477294646656792623),(2125,2143215012239865051183),(2126,17548748608671),(2127,8705411282995336),(2128,4186954117812400775),(2131,14940754747529),(2132,1182883713315296285231),(2133,11759150042456590),(2134,595841864647958121852769412),(2135,24607800977),(2136,34288004767),(2137,11497396838026),(2139,47262345),(2141,20304695940),(2145,3842391704357389),(2146,9024756726193319),(2147,8670639495393941),(2149,4620498492369493150),(2150,13449243305475127),(2151,4582214042942780049),(2152,17546996429457),(2153,16796192172697),(2154,8318658068973723),(2155,4512343263570461),(2156,27836898975),(2157,17626196965045),(2158,49113247),(2159,188203),(2160,60378767),(2161,17474107523613),(2162,4370504641169929),(2163,17281662946454),(2164,15146924716692),(2165,9024618093459611),(2166,14664816235181),(2167,17626459618958),(2168,25549422222),(2169,17414667448980),(2170,2143574100840697582097),(2171,12047289496209),(2172,8986473002528409),(2173,605636407174237379393079),(2174,1668723441261932168388687),(2175,34288006815),(2177,17414667204255),(2178,1811046918475095534096),(2179,34291965118),(2180,20080727443972),(2181,17277631692471),(2184,10387031881980974),(2187,33872500795)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27388,get4 s27388 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27388 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5141630509299051cb5e33b8cfa84d814668597de67c8d2e5c69a0e2d8805a04c8c1e2288fb9051c41e12f41434fe838e47e40f33be8e5a031c5e66514063105976900bc02e05984720189a226c480c608b824614a98826bd845e131890224a93f5031c1666c49b0e05084720669bda063888666d809601f8b7a6b9976a10581626c08d0e6bd82be1288531018c02e11c8166018822e091823e14a8d1605b845e126892a03c845e55281422379506031950e3ab88960258696236819d03cc45e24a81424ee8d163b7819e02580c76d580c641c8459031d5a655e929649d8b02024d4f232994c9018c02e11c814206681660188532138873a54140633b78ee6118402f00b849a12180925049be20f386860319b0e6889a6a6c09b166b9988212a8062091823e14a8d166bd976a4d2889a03c40631219be26b9849a6c09b0e0669bda221806275e8d165da897a62e40c700b8486024941239686866f8849a031824608f852a2119912237a13630d8f59031c02e1218092504868639685325418cd245e402f00b8cee33e80c66c39a2269a99b66c09af63078bbe10680620e893427159ae614b9e3662040c77e38fe200b8cfa33b8c9a14c80c632f8cce331814610399122379c2615ea0a6431a136085841a61241478209c7e3969fc62b88d3e7c3814601f81920119d8a06ac6467949179051c57a21189f5031cfe200b8cfa33b9506569957a3968cba15e812e01f81463b78ee62b98aa22aa8d2623981aa5e4a0a67c49f42031882e3328f6e4f4a21636d41ab44684a5051c57a01f812e5bf9e3206490c684d81461069cca612835e06a451f3a58ede2b98b2a79e8aaa2c2402f3f8802e84a9b0e68899b66c4934a4fe82aa105841a14b976a6c091fa343851e6bd895a4fc507b49c936a0e391dd00bdf8e3f885324bb8d164bd907a3968dea7d7a08200b8d72191507b237907a64452f755e907a56952ef14c8d0e82092ee4bd8c0e00b840e6448b5e4b682263e6a0a67f79e3100bdc7e7f18dea4418a863109ba600b804606452f74bd840e6448b5e4b697920898f994bdd10676a8fd94bbd57a2d792da2c092220898f9a4b8d792829896678c48bb2f7965e102803222e93b14b7c23e01f9bb149dd2765d54d3b34e9a0d4b6da0e69684ae6bc529768699ae10597614a2c0ce3bb5287103927b49e927f25798f949ed49a25394a13e6d72e3e6976149dd9a21059a0d475d7565ae820a5b242570959a0d46bcfbe6bf98761329ac53f4d0924268eda6f48d023f4996e69784220ef4fd33f48e9a66b858660f4fd36bf858661d4d033f497611fbc0ce34044a712991ad0f2cf5a211878a52587ee0f29ae91fbc7ea1fb975930dcc360f2c3ca1079a0d30dcb021fa94a11ccc956256937d1abcbde30d84ea33e9302102a00618580324ec87321ab9ec633751d34749c9646e841a22899a9474dafa22897fd472c40e67f8ed73b591ba08291c761d841a60f51bb5f2841a5ff51834e1918112fd6ca12a972d129c4be61284a661644bf12f84b267c51b72c88d8546bd86e68184aa695511b0d78755431d96e65384aa60f508b13284b2699508769784b66b150832a58aa243c96325a080c204582e220d92f141ec57a3d08b5d3c0c20608696c92ffcf025f7478b3d6878a2ff9a153c3d4ba52f8eca5304ea73a99aee3c398011e2cf5a1e2841e6be88a65ff5073281a13d3efcfbe10897625b284ca5d34fbf66b983e132999d3d9c5fe1008406114a0362c88fbd15ecf6615e4f073c1841a6bf84c661d5023100840600c9559116cea280d84593abd3b61168ead3f8c5260aa4f673d9841a10796f53f5cb6e108954e3a64fd35cb85865b24fcf5cb976212e96c93e6c4ae5c64f67669975a1059a113d6dada5d4841e6824f233d68f2268684a66994f5b6959ace12b9a053acc8962be9f063ac8a067c84f435e489728294f2755a9db68594f2313084b667c4f173068c521528b7a669473b1ce84623ab4f0f2279add3c1d9ae131983d3c0d80613197a93bec49e0aa4ed75f7820a6124ea76b588a222697f5350c5762f4968261e975e02b8902084a06934ec2265c64d2f683971a08498492d7cb5e68699f212e9849347daf269684ba12b987215d9a0d2d7cd1e2d784ae61f4d1f69984c661642576bc84c661c401b0958019313cd2e36d4c0316f8d39046c03200881192ffc8a65f74bd716f9fd12f1da96668859a6414b872bfa1592c7d3de0db4a372f58cdd01ddbe601d49f74d793664d6936e7879361142cc362f7850927cc08655748df4da93723b2936d234cbc23d948972848aa23a8417705281751f9c5f21f9481b64397b622999011ffd2ce4b28eca4b447e71799e7687986511e2d6ba5d788a65d447634b292d23b092d5181cc1a7864557507941a2f1941511fd63a58789a656244573b6a0b9103d22a4898eca48843a31fa95110e5cb7a7af9ed50d5c7f243143270d591d50bfc7e21ed41771419f4d049cbc28889ef9026c09a3398125) (ReplayFast.packedGroup 6 0x5843d300f802e3be853245e84ee13c8afe33483d228283690f4cb220f485e639695050e8c02e2f482aa149851e5a083a1147c02e15da08200f8efa2e58bd20ea8526343964212a801e103a07a3969dca735981a76243a300b85760aa803e3f3852634391d647e403f00f82aa698848666a802e14983a233b8bde6eb8cfa1469afa102975e6bb987a02a8e9a01784221fd821247f43a3149848666a962a58b802e6c183a26be8d16117975e43c92de5a096320b8883622f445f10895a611788de36ba1890e8cd0e3509aed0d5cae6772403f00b835613d8bde4f09f8e0d58cfa00b84f62f783aa101840a00f8ad6147839b541a1de45e43570e68d16091802e0d584f204e8f4255a8f266f783a255e907a2c29afe10899ad2c2c622421842265b84b666743a300b84f255a972e5d8957a12d86225d343570e68d16091802e0aa8486149835643c92de5a0963201f90820b888367d795064e2836f3988a8222f4357345802e0e8836e2c38ad622188ce7f199122c29afe66b9ae210883552c3c02e1008a7b76d91790dbc3a20db8ad622188ce25e8a7a2c29afe6999ae22d88c1e3f48c552c2cc1a2c384ba61d8b0a60f4b0f65b9a5e2c2c4220e54a7b47e934a03a93ed0dbc3a2100840a2ed957a0db9afe66b89f710895a50dbc9f661d983e3f584220dba1c927dd08a12e862269543a35cb975a34097623f38c1e3df8bba3bc8fca3c58fde32b439b00b8bd20aa839a0aa89f600b857633b8a7a616852e00b857661f8bd20ea852659093e62b58eb261b83a212d855529ec52e00b8bd20ea8d0e14996422b583a21038212347991127dccee12696f62de972e30782aa00b85763408f7e3bc8c56221852e2b5852659049973168b0e318492b1318c1a23448477b580b247f481b0e394e91e2c38a46c47673a895726e9473b37a9ded1a1ded67829f9113ac21247e443710da0e512fc05e48f9ed512ac4aa5fe820261c44ab08782125ea44a702f90b9118c08676c436f3b2836d117c8de44195a50f2cd6a7c943a376aa0823a5436f3af938d064c38e48a40c72a3a1a900bc0c600b8192026402f00b80c66029b0e68883a20db976a0f283a10f3c30a26581110f2c09a0cf9916178a16d0dbc09a1079b022e59f320db43a3688809a66d8416106976a6c08d0e33b9af66c48f1e620a0f60dbc33e64542bf3c097aa08396b9095d1ba5f7423b08996b9067ca8a70d40f32a29d05031c02e03c80c608e819e11a9be20af852a7e09e66237825668597de68288a63c342bf14c84e213984ea5de9179067c0c62379f8e067425764483e2836946e3b29469067c0c600b819e0958d0e25e857a047830a10387fe0e3990a7da94e9095c23a03180f200b825633b84ea333857a4729c25095c0c603c823a067840e00b88ee82083ae3458b9229e84e264482be1d98832095a0164a142bf45e83ce49d9db683683e20e8895e7f79455067c23a031802e0678cfa3f8917a76d840e1ff8f0e0e382bd067c40e1ff8f0e057819e3a997de7a091b908ec0c6541416f2a39d3d031c0f2396816e11a80c505bc16e06ad272064d36a0e39f8e477416f7e38e5a03c802e05b836e7f18dea441a20e3989f5e1388a8608e819234381aa17a83c9064ce9e06494b251693f248594ba0f8894e683423b37a8e622b8816e88384e24418a2e3969fc634f8cba4af91c20648d0e15e80e245e98620d780ba8218eee0fe92c64b39e564ae419308e8d1505bccee33e9c2606491d205b43cb642845e631841a62a436f00b80f232e82aa149957a3e7836e343857a45e83ca02ea0f63bb990a25c8116022845e25a881a063445f629833e10697dd0f2c57a2ff8f060d7833e85d8082631436f3458192063823b3a99e82067d276725819e10599aa22897c9067d75e22896b9064cede2aa8df9051c2da0db40f300b81463be852e6f880f27e0852a644819233e819d064cb5e08e92da3a9816f2c094b903cc14614b802e03c414741e82aa149802e3be816e051845e06487fe103917a0e3a16283694ee6858e127b39a1d0e8c3e2517a0d90afc15e0af414705b81460aa852600b8efa0e9845e0e88cee33e8cce82081f60f28bae31e840e1ff83ce0e3a0d90e8c45e05b82aa149802e1188f9a3c8917a1d1840e0e887fd118c526644445f05b95050f2c8ee0f243cf5f7971a0879a0d0e8c21a0e382bf83697dd05bc02e3be8e5a7b3816d063d4c652e8ec652f416f00b8efa39685f22ea82aa0e9816e7f19c7e2a18ae22919d1a0af8cee33e878a4af818e34e92150afd1062818a2e6e9831a40b416f00b8efa39685f205b8cee33e8f9e06397de5c69a0e087822f489922e3b19221063d90a10796ba0cf96dd05bc02e3be8e5a17c82aa14981623e68f9e05b92da343990a10797de0cf98c505bc22683141470aa852600b8efa05b814606399122d7819333e9ece06488ee067cea63c3419382083a62eb8bd6704418f05b9505051c526051991105bc2aa149802e3be8e5a0589ece)) (q (ReplayFast.packedGroup 6 0x48893d26658a8e2ac82ae76f9e627d4936a52895025368d922fe9cae3529d6d074c74a11292d2074a03a064444b0aa844a1d286be074a03a4f48a8e2ac9e627d48d9227d8a074ac838e48249f73b283660e389f31c992c50d9c72648741d30d981d21e2c39a1e291c10d9c74a0d9493332d874a83981d20d9c3660da8ab228b9f51237d2ae0e392050f9cd9a0f9860d22fc98e2b38ee122ec19e303876522bca423528a6a26a48373338fb67f848173669ff91fed83261a859a61147e71de8a3e1f087f91d8c77a2b287611e7c41a5ca47631f090b11d7dcfe3fd88ad1d6c52e1bc472b36687273528ace76b9bba78547173af8e791abcd961d746337119d1e51a462f0a89b4917fcf3a12c45f31c587124bf455739484b1147c63e481450b29f82f21d191cd13dc79e73b44df22fa1c112fd22a4878dda7118c3212c42870a192c512ccace7d544ab4e593fd122cace3528a42582419702b9331013cb6e5838e9900fc7f647f8e9900bc7e2304401f00b803e13c801e0138ce606595690f4c95a478403f00b8fe200f804e6eb9632065d5061888eb100fcfe27e3801e341819600f849614c41977e3840e7e381967e3802e0ea801e3419d2e0f4445f18b964d095c256254893e526409b82f809a116d4ae3b194a5068c94225694c900bc1a200b423b116822208e422b08aa0a510dc38a4b3439b0e68435116d7fa0869755096c0860f641a3339801d026c18e1de8c6a82f407f3b091a100bc07e007809a0688ba200b41a38208c2a0eb9ba6793a036068402f00b801e02683ae30a807e11da08233f8d0674b852a3d59ef61168eae79980321a288de2818a266e9857a2e69f62191825a17d402f007809a11d807e0eb853233f9d2e00b88dd0f4c03e08b407f541804f0e8801d00bc09a007804e00b807d0e8cc820aa439b0e4a0e5026c01e026836f12282a9095d4a224e94c9066cc6644141970078c7e3208199026c01e3418cfe3f8809a4b69c264d2409b00782aa14b8c86125809a4da91de256935d026c01e33f82562c08222488407f471984900bc01e3418cfe709807e240802d01fda1a6bf841a66b402f0078cfe3419c2614a802e3b5a0c500bc01e33f8d06709857a14a852601f8216448921a5868cd60108195007c02e0db88fa00b836e1ab801e0db99b60e69b0e6c48c1a02682aa11c852e60291de0579ec10e6c01e00b836e1379b126c39652592839a1a7968258c8be218b80da0c582aa345852e20d811d0e6c4de594964a2f485761c9931a28298825da8632343868e39c9af50dbc01e69a802e0db8bde13d851a101988280186166b4866e1a984b24fa436f0079a6a00b9b123f8836e620801e6c484ba02681430aa852e050436f69a956a14486166b4866e1a984b64fa43570e39225038c2fa12f40d71c494f100fc4aa475401f00b803e137801e2f788ba142851a33e839a1029ec614b80d65a39179007c02e00f88fa03899aa137801e14b902279983566be8d1609289f65d7435700b803e137801e14b902279995c682083aa2f48726343836e590401f038802e00f88fa66a84de14c84720079afa345845e5d7835603096821be8be62f8917a76d851e00885fd038c02e00f86ae0aa852e00f802e13783a203885560f485f117fcc9611945f3038855600f852e00b84de17ca04200c8b0d17cc0e2155803e11c852e007802e23e84de55e907a18891ad155c03e11c852e007802e23e84de17f956a10084063d980d617c8556460875a46b45f300b872a345938a8358ee62a08a8622f89322628a6219343a300f82aa14b802e13783560e883d305d93c22cd8c9682143a30aa852e00f8472007835600b88fa13783d25a0840a5ae96f65d8975a00ca0420e88f523bc8f1638395050f4c2aa14b803e11c801e0d58d1600b84de2cd8be62f883fe0f485f20458112147889687c45f300884664ea9179147c11604488360b8a1ce5418e624e28a824bc43d30aa852e00f8472007835600b88fa13796ba5bd97625d68b0e0e88f523bc8f16383855646086223ef43a300f802e23e84de83c86223ef95790d5c02e00f84de55a96321008f665d896ca035957a132875a5d3401f00b803e13783aa2f485761c98d0e590a082007803658683a212a840e76a9dca0d59e7e3a992150e8d7565d896ca4758902486439b2f7a05a767436f093950a0d595050afc08603089f282b811500fc2aa00b803e3be82be13d8bde102801e4c0851a14b839a8148e590afdf8e0db83d200f85260af83a2149802e29e95690e8c02e0f4852600f8efa0db82be4f08b3a0e88e590afcefa14780e20af840d147c02e396a052007840a2ce83a381480a21f9436f0f483a200b803e3be8526345851e03089f202181165a0963229882e22058b222f8a1ce0f69f5e11e836e541451f0f4852600b803e3be96ba14793c255a8b2217c9f325b7833e45e9db61d84a7b29e950517cc02e0f4852600f8efa5ae851e4f08be2396910617c96de0cf8f9d147cfce) (ReplayFast.packedGroup 6 0xab82a218f8722072476b480881648147632ac81811d7c38e0d9d22a48186ca0d9475b18f86ed1cac6561b086d51c9d22e3ec9205072c0521db81c91c8cafe55a96727c84717154801e1b586ce1bcc6c252342e72939731071c9761bc8a2a0b981c51bcc1d63919ccd01fc07e46946ef7e387891bad1fa714922d1b9ca8e4e846db2b29db9140c93a1f942430908f41066cece06640031068001135c772135448b82084890e2c38a3b743e77c785010b4c2d20f946bb24e8761065c212065439b07f83991a8c05a837469b2d89ee919fce0a21d46732988985141c5064a245f713c87ed176c16271e45bb0588c75158c16217d455705886e9154c1621bb45470589659150dd8e220451f3b39539142c16255944d71ea9d41122c7aa778438b82095ed0a1c71e5a7414f286814d078c4161a641cf82081e1007ceba007418321a896e0739c760cb832a0608051074c95248441935358ec653341873b38dea865a20d058c1621b982a9058c16253b8186064816253f4193058872207481624b4852a06441d305892d206481620a194f636592d22b18186541940207485ba70794aa39d94d10a1c1624b485da1bc41d31a88163074818605894f1074c1d20589fb5074c16215081624b28162463919606195061af94ea07482da158863e519870a19c85461c5853629782b634f9b6a798831a6ffa1a5074c16219fa0e5058c28607481624c5837a13582a9074c38a12281d206192d687191aa46985ba7078c9614794ae53594fa539894669b98ed0e2c1d20e2448b0748186058875a483838e4ad41d307482871b682a9074c2860588186074855228141d3058924e05881d10a1c6be0a1848a1e284bf3768ec27268c961bf84be18c838e44292ce15592c5122c2860588a050a1cdda3b081622b086be1ae828616e8c967269c1e10c86fe18c910a4458e52048978a2c1903e57784b210dd4a625194cd0a1c2863b086be142914a1c9848a10d472748e9252496924682692491aec1621af94821229489058c18605882aa4b5838e14b922d17bdcda49a416305886ba061867e470863e4b38a4e3658ec237786562b086be4aba0b23ec9722442895e2568e524ae92be5e285ee40f41630589041154c55259b9e61058c6ba0b683223b08dde1af838e1c9867e44a912248192261c2867229383661c585360588a5e0ad9e628829b6a6ff83191c9c63e1aec78a19fc52e88b45df25394b112fc4be48945634fe86561c48546154c63e798875258f45474b294da50894e9150c2aa1b69485142c37e3259f99122cec2122438b06192d60e29261135c6da4ac418706194ea06192ce061844b0aa852e0d5443328e949d10bc3b20eb86ba45b43eb0e39121074c38a4ac4187061863e061850a0df418706182aa4b286da521832253b8dde07493fa2be86be519864e836936a19f85361c98eba7e3917a48882da17794da10b8c860fa94ca21a8836333896a3a78ea2123819d0facd4a1c0918a464919646386be06c83ea13594a272b9b927a343eb2bb8a423528322377867e15185421c08d9a2b68f863e29bee6dd8e5222f90524d1843226a9c4238b886637283ea2dd828a112442f53b94da3528eba2b6918a464919646386be3c3842e5328cce225855229889720fe8f6e1249aa2345455353694a282f8bfa03a8956158442f057898e0c88dde19f854615087023668ada2bb9cfe1d789422168dc243387821df88b21548faa3728c4a10b83ea11245df0b6a0da53b92ca2b69196463899229782b6798831a7c89b6a1778a8e2b7a1a60d7876a3c347271af94664da92ca0c88dde4fe867e14da0da3668ada465918e2be9cda1c9932e53682da1ca899229782b679892220c69f226da85de2a38ade869835e52e876b1dd808a58d9e3205794ca54a875d135c97a32184d61338c9a10a8d1612388b9109dd262fe80ea4378f6a109472b465918e1af863e14794661ca94d9061c1864b4874b0aa85db0e3852e48a433f0cf9d3116ec5da4f3444b2fc8ee9061d0420aa86da07481864ac844a7f28eca1af8d9a16e89f247085fa0b6929a2be899229782b6798831a2a38ade17796320d8835e4af927286980ba25683e2022811620988123569a3516ecd9a44d91323b286be14789f1112c1860aa923a0e4852e47041870aa86da1129f960aa86da45c916e1af838e482863e147945282894823668eca2b08a4e40e8a560ae958e43489362269b76394947a06188ad147ca5e0ad8de6309444b0aa81d20e2844a0b1850a492444b0e38dde3b28ac21af844a16e851e18f94623528e3e7d5827643f93ce72e94567c69f721dd9eda51645bb29782b618f85ba237916a4599d65112c38e0c88dde3b28a4e1af8d9a058872657741630b68a5e0ad9e620c68a8e2b785ba177835e6daa1a61da808a0588e464f39e4a7034163022876a02e85fa55a81624489216477811658d83e2209921a24f95ce81343673668eca0d941d332d874a074918e53b89320b68cda80e94ca))) (q (q (ReplayFast.packedGroup 6 0x4d541230e3810707e86ee048810652491aa10dc36648b41071bb812204196a207e86ee45c948e482948a87b8a8e75182e650a41070488ed254186ee820810610d8366489922a29384be5cc920112fd1fa1bb8a5e2648afe05882b6477863e4819f220f89a220d098d50d3dce60d3443707e86ee103c1ca482410782086ee04895062b181060cc8366489922a47e92122938d963768e764869b7e485895280a97210d9c3320b68e463259e8673080526e08645041e082048950607e86ee0b68ac648283ea39181d6136835e1d4832a18f8105048c1221bb96a207e852a482412354181fa1bb8ac6820812252494fa48b94e60d18c96535947269b8816510876e0b4d4ae25187ed048c1220b486ee577836653d922a1db8c9650f881651b43671bb840e4429b763948dda1bb8a3a76983650b4c1fa1bb920a52294821db8a4e0b441231bb812210d9c1e48a86ee707922648786ee12f9c9a0d086fe3d7443707e86ee0b6a0a2482948251d81d66de835e51e8a8e2a98761048cac604894f650094aa85494d1048cac607e83ea1bb8dda1038122577440f7268c961bf8631048d10a4459b763948122435976e10d43eb4fa948a51da15251f43675db943a1db92250d1d492707922d0b4d48e769942907ec2aa07e852e0fa427b320852e2d441fb0d981fa09e8eba0d1427b09e81fa0aa86ee5b382d10d9c1fa7e3838e08b427b0e381fa195827a1c583667949f8e489921e4809de6481436707e840e0aa43470dc87be191427b0e383661128a4e07e816200782aa1b28eba1bb8ac632085ba56b8cba34f8d6a13586ea09e9c6271f9f2614b8a86441a00244a92164238a263649ba64868a4624f8a620b683420d1835e1a490023bb8bee1dda14109ec22e46782791bac6ee07e816200782aa11283661358eba56b8d6a3208cba16e86ca1eb86ea7949c627c9910614ba002484921648191fa1de91de8628fda68a46eb195822e18fa19d135d39a103c52e08b436707e82aa0b4c52e0e3840d09ee1ee1db41fb7e383ea0e38afe1bb9f8e07e844a09e82d20d38a621958ac644a920248583664818fa23668b7214e922a48b8ae20dc8e5e3b387a21558c828128d3e7cb9cf65fc88a26af43677e38afe1bb81fa112827a0b4834e485912a2648a4e29882da2b192f20d9922a2719e5273b922e486893e7b786ea418969a4149fc26d043677e382d2480827a264844a29381fa1bb8ac671390fe0489ede48697321f1a1f248b434f298848a25e8ade1e4903213588ea755a1da39a42d30e3827a07e86ee0ad88c25b38162268844a2939f8e0c88ac648a92161b28dde1d688364818d3e3669c822a182d2423921a813893e5918d1258842d3481922a3778aea3b4922e1c996461c2910a7808e522238ee109edf8e0fa844a7e3827a0b4838e1da921d0b4c27a1129f8e0b4834e794838e0c88ac62ba921e480922e485898e1b0828e72c9282378966640a88923cc434f1df87290b4c44a07e9f8e25e95de0b49e5231f838e26383222b18aea480922e1b09cb24a08de240a815a5798f310b4d5de293838e48a89ce480427b0e3875a0d3844a07e9f8e0c886ee2b1921e0d992161129f8e4818d9a0588ac6477827a7188ece47e83e269282aa0d0870e34f9d1109ed206366898e447912629383222b18aea48b8726378870a442910e3b89e026d69b76414934621788622228bf62fc903a0b489ae351827a7ec4367263920644a81622938a620b68aea25e8ae631f9fc648b8726378910a4438ee26dd905221588f270a87761e5903a26b8d3e09d8fee399831a0d793d24c784fa08a43574368df90d3c38e11286ee7e3863e0d941fb7e383ea0e3834e11283567e386561bb82da2b1912a48092061d78b723e88d9a297922e48a83723b38e5e07e8556320a04a34f90ee73d8a266e9893673a87e50d3c38e1bb886629789920b6834e1d1891e21e434f7e388661bb912a3dc91fa0d592021b09212297899211283220b68afe2b1922e1ba8de2365871224d89521f99d9a0aa921621a9d6a7a7910a1ea8ade32188f27888b666fb815a28c901e0d387d614d827677c486711283567e3838e1d7ca4e0c89202484921e1b0928271c89ce0a3815a485922a5998ae631f9ff21f943570e3875e1bb863e7e383562938ac6484920648589522c190624149d26477475f1bb875e18f9f8e29782b60d589a241d8d3e0e388371bb92068008d9a429475f7e3875e11288360e3921248792162199b7a34f88771c382a9219d2124879216405922920dc44a1d784327e3875a69b838e2b1921248b9206485895287d475f0589f8e112875a20d9fc61d7483711284327e3883686c838e484922e47e95e247748371d68ac610c9f8e1f98b064168f360e387251fbcb462fe93751f9e00e80441cb4f382a604395b60b69e862978e46072478314a876d1dfc3721d18dae3ad472b19585521ca94323608ed26c54773366a0e9072c4da14a81ca18887211dbc10e4f38a620b68e46) (ReplayFast.packedGroup 6 0x4908755026c4360b889922978db21889f8e1528a321f681162f68bca3208ae271f96ce10187d22d08b3e3838272014833a1d585423988e5a345898a83480f2388809a007869e5da99b66c4a1ca6c3409b18295d6103935235f85ba026929232992a516ec5ba4fe460b8258f9e1b0958516ed44a10345432d08b3e10d82e22648a5e36c8a321f6805232096ce2b884062c885ba127813e8348e3615045bb2cd82e2821835d152ca1a4e28cf63428be9150c7b675444c7131994a12e9835131c4c612b983914bd5be5a58422547452b608981e1529825136de8a6718b4a4eb44d75f299aa22899a112fc07e2c444ab5b197d6108981d10dcae20b89b9510ccf0a172433b0ce844e50b442f2c98465103d2aa01f944d101ca5e704910276c9d51100c71e5ab43eb34d84650d9d6aa59e89a656742730a98271056cd9a05643472a89cd62f68b850cfcbfa03a86d90cac01e6c042e76ab866269c42d33869799095cae254b41fb17889d5075c0a64e941cb10184022ce803615f41c785d90ba04441930078b11060c6ce2c4415b0f88609048c7c657d41077eb9dd1029c0363d2407f0e380a601f86ed029c1fa0aa852e482407f727807e7e3922d026c38e82080a61bb809a01f82da5b891a610d40a701f81fa52480a651f8cce5708a05029c0a607e807e524837250a948a1bb809a2b1838e293917245b810648294761369e961d1906251490527e8903a5238d3e3b39faa71a40a71bb809a0b696ce02996e207e809a1bb96ce0298ac6522838e041920a51d863e572945251f87724d5409b07e86ee02681220569e52727948a52094522059429056c12201f81fa52494fa53994422058c9651c41230e381fa01f809a04886ee2b1815a10b86de058809a2b186ee07e807e048815a7f19c6210b9172520920a51e95ca1db947e51d833e3ff415b46a91a6524922e0d196265a8876e5359a6e0b4412353e948a46686dd026c6ee0b6809a5b880a701f91a6048409b07e8a0607ea0a2154948e520807e524948a1bb8ac6572947e026942a360828e20586ce56a945229d9b1624d893e8589656056947a338816d026e1a245c916e1db863e51d94522519f8901fc6ee07e8e6e0298ec601f838e026410745b840d026d48a08b919e466836501fc38e0298e6e07e958601f80a63b18e6e1bb822e467919a32596a21db864501fc6ee07e8e6e02995863b18ac601f888608b845a537809a83b96a2707895206984aa0649dc65a29e06402407f10c807e1bb81fa39b80a65618df63b18eba2b195de08b845a52fa0ee5a89c1e729a1b606984aa0648d3e57589461f0828e742891101fc0a639b807e04140a70e381821bb81d607182da2b182e688196ce27180a6072888612f91224898a4e095921a72a89727888645095d5f27b7893e329a1fa48141cb07284be48541cb1229f8e44840a72b880a68818a6209583ea0ca81ca0a991fa489906a4f28d9634f921a24f9cf50b9c1820758e6e1bb810646891224f382b645682e646644bf2b880a6264810e4e985410fac2560cc82da362883a47e432b88182560d991fa485913e58042575a89151060c38e07581c60cc8e6e1bb81820ec8b4200a804a0eb8b4e44891865a89c1e4f3915245f8cde0b285ea329816250b8ed24669b3a46841d70e381c639b86ee0b681d6707a082448812206095ea1bb9c1e0cc91226df8ae229782da6e59f6d075c1c61bb82da2b1a0820758df6095802a012917e45d9d2a2519e9683b915241681a61c6425707181d637da0820cc8e6e1bb8afe2b181824ba83664898856484921a3659e9639d905a47e9cb67aa9601075c1c639b86ee041917e45d91a225187c2726a0ee5a88dda1bf81a67289151071c38e07e916e39b81221bb8ac6482818207296ce071852a0fa4183060a1ba07e948a520a1ae50a41830488e0e1bb82da05881825899b820759c1e8209226800920609592120ca82ae78e95e90cac7c62989b820cc81620b6897254f9dbe78e9a3a7899cc9095cd9629386ee7079bca47e871e44791260cc8e0e2b1953e4859b7a254877a3518d524359dd6299905e3288c9e3fe9bc222a909a31441d71bb81820488df65898332058a08207587824899206486825647e96021cd84e61ac42573658a4e1c78ca657c8e82485910e74890527f541d782086ee6e096260cc8ac60ca81d60958d960ab8d8a486921239d91f90cad6a21bb42571bb96262b181d6365832a12f825639d9e964fc905a83b885a72d9ea9095d4b209593622fe8b4512fd3ee526949657c94550cacac658981d63658df61bb8ae60ca84be39d9e964f890624149d264d244bf7e392190cacd968209b820cc92124fb949a515a0ee309871e32981a627f8e824d6885644383e2245934681d41d751a94ce5298a724ff4183058812207e86ee0b68ac645c920a5208e461e0947612f81d60d78a8e2a98aae2ac832a0609c0e51e9b7a74c8d3e09d86e66ad8cf112fd47e52294760fa9e9685790625149d76)) (q (ReplayFast.packedGroup 6 0x18f85490cbd81e5f5841a5f941db0cb81da0d746c70519179181d27a22f45e31079949116c45a528454315099f61059735150c422106971111fc47e68984165dc447f108896d118d9ba654841e5be444300799a234499b50d9d7de6018606600434b2a18db90a4d9ce08897d1092d9de65a841e5c3416b247936901bd962675841e5c040171b186ce4ac400b00289927468a9e2a08542217400b11885e211885e6121884a4118462058800a2a889922a08e6600588660a4806e53894c22398aa22a08162399815e05a824a48a406f264806e387847e52d4293551962a0d29595005c99200592c501bc06e2299676387961d01bd5363879551005c4621f8829200588e62a88a821188162399800a11f82921f8801638792e6284816a33e8d123a895060d94017058847e59d955201b8f2a2dd88a6110846a00548e754889a6550486756695520d29639118c9922679fba118884b27e8a0e2108d0e212446328389fa81f883e1519046118824a2a88a823998aa62a7899245ea12623992a2344886619187fe184959e1649611002c97a00248e701f94ee50d9d62536400b2a78a82239800a23a49f315885ae10349eb22f9179275c4fa7ca49cf01f9435103c40e4a849af10895b91aecc461ae44f70fe89922969caa1f48da613d86de38c491b1e4903270a89c6359886e2d647af0ea8919075cc8a07546730ce867101ec07a7de467f1eb867d268c3b234a8b5915ac56a2d649872a2956d25de0564a6472b3329b5e3db9c761e5872a313496f106971d060c58a060491b82389190b4cb1a25b82d25e9496f3858e1e5e7493f6e380a6586455f194855e19349331e888ed247c07e49c491b04e80ce01449171a486b5112d2ce11294e9244e10e45e48df31a94d90b1c2c63259235230d46601f92ad22fd22201f91c122ed4ea01f92cd1aac7ea01b8b6a1aa489f0a5831219446ab22786a91e2cafe1e2455716796b50fbc5560fb426b09a8d2a09b867a0d841cb18581c91efc3721ef48af0588645127c49e66688ae6b048b35a8914a15248ab22a99ce66385a262c48ab22a9ab2166992922bc5b263f48ab16785b263c41d3564895a074489752e807e4af43530589436225835222b4897225807e22a48af0589ff522ac1624a848970589309224cb622ef841e301488f7cc8319222d2ca52186ca53b48832dd8c151acd42e1ac872e7a9487b17885be6da48670079649218d7f25ef85a260a474b7e993210aac74a53b409b02682a9217e0320aa47671d982a9041c1060aa473b1ce82a919fc67e0aa485383582a9211d2fa0aa483b87682a91bbc6ee0aa48376db82a91fbe01a0aa47e756b82a91f6d38a0aa47d731c82a90f1c3c60aa449312482a9120c4820aa448712182a9123c48e0aa449712582a9062c18a0aa446b11a82a911dc4760aa447311c82a9114c4520aa446f11b82a905fc17e0aa47af31b82a91e9cc860aa444f11382a91e8cc920aa478b0bc92f11e0c01e69a477f21c80511dcc9425ab89ea439476f8408051115dc16115476b0079b0d0d1e0820d14767820a0d11d8e08278e475f820876d041e08204144f782084f5066e082066475b82087651cde0822c7472b8209e211c9e082722471b8209c591c5e08239747138209d891c3e0824f746ef8208dc51bae08281846e7820a0a91b8e08271b46df820a0211b6e08270142f782082f51a4e08271746738209e2d18de082214460b8209cd517ce0826e945bb82090e1014e08201440cb8208a2228580ca7179b9a014455717c94064ce454b1e2a0e5150c4866f845330178416211433b463833a14ac07e44c427b09e82a9149d1420aa451f3418ef9127d9ee37398bd10dc91a0aa44033678401104ca8a77f440f50d807e7fd43ff07c96610fdca4a78f43ef45593e90d5c81220b8a310ced13244e837a46341d72b88d6e3fa87a62ec409b2b88c8d024cb3a024899229782e24bc87ca2cf8b362d0a02202641736f59cd1026c67202640932ce96ce7e38092075817109cd7961059a3d075c2aa07580925b38ae21018db22d08b3e10d82e2297899237d9dea09c86361a28c82152849e28c813e700427337d8db22cf81060ff87da1528a31075df8e2cf81d614c917a10d82e21558df677a9d29075c0925b39f8e2ce86e205cc1d616040937e382e236c80922648a5e1f48412026cafe45e40937e3809209c8531024ca5e26482e236c8b422cf8b362c884362b8809a1b8848e124846e149833a1d58afe28c87da0248e423449b4275482a60d590e9024ca5e26482e21f496ce2b884061888afe2f28db228c8bda7e384361f6811602486be2ed8b422cf85fa3838d1626288864e99e4605c40935698f9e55e8d7e01f809105cc4be05c99ea6919b360fd97a105cd1be05c852a265821a5e74173424909e7058f1205c97e65fa84aa12b83ed05cc21a05c806a5c3433b43b851d026df8e02682731d09179026c62236c8b422cf84360b88a5e2b8899271f854a28c87da0269c5e) (ReplayFast.packedGroup 6 0x6bb890206f407b053847269885863dd9bd23a69afa12e9f8e065807a6b79f5a3f884ea6bb419705384166859a621628646188861669381963439aed0a4c14e66a8efa0ac82910c8c7e2388429305383ae61e98023269aee08289020a4975e0a59afa1aa9ade053808a7e3962a58ba17624f91ea1068fe2685916220b9bb10a4c14e61e9aee60082922db8bba10887f648c4313053801d072c5be07242b305382b10a4c2926be43036bb82b334487690a5c14e0a4cd0a1da428f053896e2f1426b1cc83d2479895e4e0401700586d508bc14e1fd893611c84765f284d666a821e7ef8962409909d083c07e0de93161b09309058c912152414f1209042058865210f820e22e8f9e01f814e09a82da0c6828e569414f1249f8e45e9f8e083843e08b8f9e5419fda561832222e814e08395060d486be2b98ae206388de0579281053c20e10f95a612395067f695863e7807e53c8de222e8d962bc9f8e08b832209d83521af814e237898e2b49cb2796928240a8bfa0578f32528818e215885d053c43e0839c320c495a622b8f9e01f95067f68fe2035848e7e3822e0a4826a058833a0d489920ac82a602482960d68462184814e2ac8e3a182826e15581d6271876226284d9053c43e0839c32264829222b81623f883120a58f9e01f95067f680d609a95a6024835a118862a86383021239f8e11b833a1228e561b8814e2708aae31088f633e8cc206884d90d6c2a60ac846e0ce848a33b8d0e3fa860a3048e561b8891a7198c4221f86e50a4cafe410426b058a16e09a426f18d835e189875109ac43e08381620ce826e12395061948e4e3928fe20c1957a7e3822e7f68f9e56182927fc917a0e388ba09a9b6a53c94ca1ab94a20409dbe1df885d0a4df8e45e843e08395067e38f9e08b818e0579fda561832205886520c583063f8826e39395a622b848e0ce83521af8afe22e826a4a08ace23791622b58d6e8748a6a13d83e67a081a229f426f09b843e08383520589f8e541822e1949b423e788de355881909bd04211b835222b8c960bc84927e3849e0d88612188859e6e2848e10f820e0d489ea3e785520f3839a0a4838e3839b4233e8d0e464835a09b993e14f9935127c48a29985510a4c8aa0a482225fb859a5ee443f22b848a05887be410435b0838f9e56185b6237428f53c8d9608383522978a6252888de2fea0f909bc35201f828d083df8e083421b1c395e9083c9ea120826e123848a29c846e124835a1548e0e08382220868b7e5ce979e04c8c1e12790923b6843e33e97a23a284b622b972a1889775127c26e124848a5e78b7a11b9b525ce420f124826e1228a7211b96c65fa98220838c1e2de97ae57696c612a841615d97e50f3ca06521435b45e8c9622b426f12383ce0d6848a058826e0219ece7c59c1260a86520c5849e2748a661f7449f0d683ce12297be058826e70498127b3982a2698352218825a2ca867a0c593d227485a109bc35a0f38ac612297be0d497d616c982a34a867a09b89fa4f490410f3c16285b435b4109f8e058835a02083cd0d6c49e7e3826a2bf8546058848a0d486be1bc854a0c582da191a0e232584be27a85520818e4e38e87fa137835a18a9f663f890f90d6cafe18e8a321d0835a05347fb12287fa0d4449f12284922958a661519f8e0d4816285b86461278aee45e4a571519f8e1228352058a16e191865212786122954b0703096412c0c4ba161890286f8b152bbc6128334ad72b890c92b3d522549859a54c47df05887dd2b2d2be4b39fe64b14ac712283525fc97d616697bd1bcc48a0d4961256e859a567401700586f24b4403f017803d29fd81610697cd29ecc1a69f4a773b38e59145ceaa44185167bc459f184859d29cd7d6086970d29ad7b25f0859a5f64a572959179299ca8e8754a4b01f92d1159c56601446433598d6e2d6448b1229041155ca66088822615596b1122c48a1548a4a0588641299c22208996c1292c48a05886be3ae8a4a15490420b696e212f4a577268551292c48a1548a4a72785ed292ced2122c9fa22b90420b688ba7f6833a0d48eba29292ca4ac8a4e49c8ece4b58d967e38fe222f929a43e9fce7668bfa44392ba4148dd24b1848a13d92be5ab92c1292d04205886be3ae8ece12f4a3f3b38fe21d540d74fe80d652145a37539329167c5a21679aba1669939167c5b216798f5168d9e662d85a26644a2308682224eb4a1b86e9179246c97a296891a1e48c0a80b4a1748e807e4954a1305aa0da01f89fd16dc35216d88b9282df9e45e414f053835d0a3c28e53649ff4ab83e24a649fb058865127de06e477496f25b98f2169998d25bc59216398b1247d51634891b523acd6e35980922d648e75bc821a5f140f33b787a203c45ab1bfa0461c145970ce805111fc47e5bd970a16596f111fc47e5d285aa5cf447f163859e5d9446311f8461229c52211947331cc83d225491ed19ccd2619c88670248d85068c18e068822d0f4d37e0f49379212c1a252e46cf)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6403f053842202b808200f9af1020ce9a3cf904a1088c1a2ee8cae32a81b2477407b0538b7a61d9afe6ba8c1a2c09a5e11c97fe17288a22cb407705380020138fe2007801a66d98825da80766c4807a1a780b668893e63ac407b0538c1a2de9eca0e58f3e3d388863b68f121619a6a11c980a27d86a101dc14e5da80ae66d8cee33e869e6c09af600fc21200f40030538fe2007800201d814e37a8ece6929a2236b80c214540773f8807605380020138e6e006994e612814e0079a223428cf63449a126869a0e2ee8c1a2c0890267c8caa11c90aa10c97dd01dcafa58c968236b8be61888eb62a8845e05380c2016807620180b101dca5e853405b020830e0444003033814e0f7804e0078e6e006805a00099b6620807a6c08cfa2ef9af61a0980a059a11a1e04003053805a0f7804e3f88e6e0068cf634480aa2ef80e2000987e6bc86820d984728469a65000c14e306807661ca1865ea847261684ae4d391da2578001038c14e60f807666b40cf053801e016806233d80b7053801e01680620138e6e0068d1202a841a110983e66b8b023c7996e11c97c902ac14e61d9afe6ba8f1e2c097fe11c9a5d018c14e033405b053804e0078e6e0068d0a3438cee6c498826bd8f1e2c081ad013c14e3f8804e02a80e20078e6e006806202e80ee23f80e6344805a3be80b607b9d0228440e705399b66c48b7a1068c1a039a0f66c090ae42a99166f49056708906e3149b16162a0963838b8e173406305383de15e8d0a01899b503bc14e03b40e3053801e33d8cee033d9b6106832902ac14e00780aa1468cf668840ab053804e3f8801e00680aa3448d0a0168efa05280b6038814e6539a1a68397de15e8c1a01a88a27cf878e740858a191405b0538d0a4b8812615e404f0538fe200780f601680aa3448d0a03392e2049994e6869a0e684971a1fd804d049c13a55aa1c285985f67a88aaa74040cf053801a3be80b603380e355a9d0205d40cf053994e6869a0e04c97dd02ac14e688956a0338eb276d89d607b8ef9016c14e03d801e39b801a01680aa24d8d1234384426c4976a0ca8c1a7b583963cf8f52221904a41380e641f889102ac14e01680f60078e6e00681ba342819604a8c1a02a88d212b80e211096f6669996e1fd847204940e30538c1a23484ae038972e11c8135038c14e2de8c1a23484ae7b581e20e58f3e17e904a03981be6968472193823a03841bf250893a14c41bb05399b66c49af65da8c1a43da18606bda6a11c980904ac14e01680f63f88e6e006812a784847223f819603990ae42a9c0a6fea0ba696996e69786865cb419705399ae6bc9afe1a1976104ac14e01680f63f88e6e0068efa3bb88fe048812a3cf904a04d80e66bc86866bf40e730680e504dc14e5d897565ae8133306a18504ac14e2dea0f27b296b9048c14e11096f666b822e669405b05380f63f8801e00680ba016844266d99ae24d812234287e24b899a6049c4d6738405b05380ba03d8fe2007801a0168d120909b123be980a3068eee7b0897230e808a0a7405b05380ba03d8fe239b801a0169af23068bc24b88efa5fe8eee83c88fe3cf904a32a405b05380ba03d8fe24b88efa0528eee07b81220fe8059048c11673c826903dc14e3f8801e0068cce33d8cee33e851a66d832a6bd9a221a1976a03bc22a02e8eee3be40e72f08ca902dce0206b40b318589f101ec14e6c49882688807702d8929019c73e1cd405f0538a75016e1fe119401b053801a6c18cf61da401b06a814e7e3801a61e805e11a9a6212e8486600820647e805a02d9a1613b88be0c99ac9016c14e7e3801a61e805e1219802081846a69884ba1618f7a3c6812a0dd81b9006c14e017806612183b60068576685846a69884ae3f8814e6009f8e3438a2247e401b05380665d7805e12198020169f8e6be841e68584f223ea1c214481ca6988b226b29a9a1a99a4e0e78c2204c9f3212d91f6111914e64380e60068f75019c05e121814e0179f8e58a962e01e814e600805e01d846a69881326bb9a163a28f7a3c4814e83d990e01982227bf40770539802053805e7e3962a58b846a698813201d807b13ca1c20af956901dc14e0179f8e11a9a6202e808604588266b787e26858e8a7b3a0f63dd9b0a01d990d017c2b2053807a66a8c9a7e39aee017975e02e80b283d82966439afa01c8b6e2ee9baa3d4904e30187e21fa81160229add02cc14e66a9f8e58a962e83d82966be841a68583aa13ca1c255a86fa2f98622185845e1ba83163be811e1418122821405f05399aa017814e6bb9afa2db9e0d017c14e6bb807a66a8576685841601780ee698405f105805e11580b23cf82fa0ee858a19440ef0539aee7e38472600821e47740b312b9efa3d88efe30880b203d80ee252812501ec14e0c0814e61e829211c9a621618f7e3f284ba308807a5d789024e49afa3f88cb22c18bc2685407b053829261e99aa0538472698813612e85863dd8f7a6f48f1a3a69afa01e83be6b79f5a) (ReplayFast.packedGroup 6 0xb2c07e4ac42c357f84d2072404b528804a37f42bf868875d0acc84a25685dd0a8c3a60eb8005053c14e147429f053857903cc14e03c429b05389f10a5c14e72f429305382d109ec14e261426f053891509ac14e72442670538279098c14e1fb409b0538099097c14e3eb424305392d9041c14e0414193053819108ec14e3fb422f053838908ac14e1a741ef053866d07ac14e3f141e30538cb9075c14e1c541cb053a13906fc14e1bb41bb05385ad06bc14e6d841970538ee505fc14e7fb41770539f3505cc14e1b641670539725058c14e1f641470538edd04ec14e5f741370538e6504cc14e396412b0538e61049c14e61c4123053987d03dc14e3be40e705397f9038c14e5ae40d30539755033c14e61240c305397a902dc14e1ad40b305386a502bc14e5b240a7053980901cc14e688404f0539881012d4a201f92b900dc07e532401b0539fc5001c14e00687a23fb80060128efa062817e7e789f20ec8035006c14e006800601287a23be818a3f88d1233d804e01c80a501ed6ce23a864501cc2da4f4836a03180725e4a03e74d4073298896608a8319013c14e1e88efa7e78549007cb222ce8865006c14e00687a2149873a0018efa062817e7e7801e00dd17a1c38361007d18e45e807e3e7401b05387a2149873a00180360128efa7e78886383801e006804e01c865e19b83b20e24073152801e521917a051807e07a90f9013c14e013401b0538ae61e88e6200180360128efa7e78886383801a013c78266198ea02c9a8d006c14e383854a0078e5a3be804e645801a66d8b7a8028072424909a3b69bd27bba2120f09882162a09617d9f2e688806276a8671013c01e19783cd007c14e64699be69c9ad20139b19001c07a001814e0ce8389001c14e2b987a201e8e6237c8e5a1ce80363be818a05f9f9e00184fe28d8cde1d58b222d08cfa0d1841226d9d3a2988549001c14e1e8807a1498efa7e7800613e8161001c14e01e873a00d875600180134fe807e4a64007053807a1ce80361d487561e88efa00488ce012818a7e7888638380ae03084ba12b80b6007897a18880ce001982e66c9851001c14e343801e0908f9e569861203480065d140d30d098cd033cd0e131995e65582425ba87f211640b70538efa03480ce02d87ae61140cf64880cd034da421eb989d033c14e2dea00a4269bd20f0861282540c305388ce1ce87a22218e0e0309b1e67a9b366c4994205c8881030c8ce06287a22218e0e25e8d0e03099c267699e22208c1e424909a3b69be630f97060a792de610829a65940c3053801e38380ce0309b31033e00a4269bd273499326478e9a0ef96e610692de63440af053804a1e88886383878202b98e66609a8a02cdcd23d48ef226540af05387821e88efa233873a012818a2218e0e02b897a34380b265e997265f8b623068c5e4269be630f96ee0a792de13140b338380b26a180c33e795a601f9f6a22e40b32de8c1a31799b242698e26369bd20ef8e9a10696da4b798c102bd98663a9a766a39cd22dd8c1a77340130538ae61e8807a3988dee37c873a00d804a3be9f9e221841279e80123f88d161d5966a02b80b202da12a03098ea6a49a8e16995f9030c0ce6cd994230780c1033cc2212b98d669080c316985d502dd9ea65a84ae66140b34fe91fa01f894e4a740af3e7807e181918e1b740130539e7a38380b23f88d161d4966a17e8012672997602b9959004c14e0078e0e0049a7a6c99a3202bc4ae55e40132de80ae424909a7058eda6f49cd263798ca649843a3a28bc200440b30539a826bd99d26ca804e64b40af8028a7a31740834c586c249a407b053803601287a23be8d1233d8a3e01e840e70e8e3655c814e1039c3a0ce9fc63f887527e786121949b6a23a8766403828e5a9860501ec14e7f180361e88fe21d48efa7e786cd00dc14e1e8803610d85c650b833201e404f59f9cd100dcdf61e88ae6013899e0cd9c760538efa7e7803645e404f0538436020814e37d83321ac404b05380ae1e88efa012818a0b29bf629781d60ce804e191867223a8ede33d9571013c14e29781d60ce87a23968fae191809201340af05380a601287a23be85ea02a814e3eb87a23968d121048fee10d8fe27f1818a05f870e1d9826e0d880d21d4863e88589ba0b040ab14a918d029c14e020c7a201eca0a3be403700d8079012c14e7f1804901ed66201d9e11016c9ce4a8404b05380361e88efa05f9f9e01e917a0ff814e2b987a23be9f9e01e8036099826245e804a267805a21a9c760e2896a7a88e36342840a15282a2103814e11f89ea08984da05a405b0978262267804a00d80a6016966225e9e121ca896501ec14e1e88efa7e7917a01dd66213e9df5013c60a16e8ed100fdc4a01f88c24fe8702521400339b801a013800201d814e3428cf6344803e110983e66b8b02240812265b403f053807a00f97625b297563068bba2c089025cb8caa11c90aa10c96b900fc14e1088e9a3d4904e00f987e61c87f6)) (q (ReplayFast.packedGroup 6 0x1e4083043833a040807a73a8fe203b8201010c03a01096ce2cc80822a08aa204d408300e830600e808a01096ce1ec9c2e2ca8b2211e835621d863e36d404300e80422cc830a6d040430ce803a022823a01080820438102777805203d899e023813679f810e04686460c2856d046cb2611984e213986c5023c23a2a28a9637d8fe20fa40830208039010c03a010808309590b5010c03a0c2808a010803a6d09c2e2ca840e06e858215f861237d81bd00ec6520e88082022803a1ed90b60268df602287b62c9811a04788a608f403b11e8082022882e204803a2a08ae279f8d72193808e1589e6e7e3811100ec64e02280820e8882e204803a70b8d7204d8aa211e808e1589f8e79b939d023c61e186403b0e885da271899220b847a7e3808a00e81c61938db2182403b00e939d020c08a2eb9e7e74681fa096405f8438a15015d2be25692c9011dc52112402b16a83ed004c01200a9f8e286402b7e3821e3838012195831216286d23f09bd200a8eba0b488de065818e1128a423e783422118d3e2f3902a72d88522a181e2017804653c83de27a917a1528fe28439b8255e9f0253287261d8804a05da0be01583c60ab8d620ee98ad017c02a3ae821e0048196017821e0048eba2148a862a08162211893600a844a0f783120b48196063867e7a881267e3917a074854a0dd82da1f18a622478a31011c02a112826a3e7402b0049f8e087960645e401300a801256189360878eba0e8812a04c83121128f9e0f786c21038046063805e1c99f8e074405f7e381a1011c3a204a8ae60d488f100ac0123ae821e006805e0ac833d004c21e3ae822e37a802a3f8805e0e8816a006844a04a813238383120048baa0118a4617c9106326832610381861b092c24b192ca4af929a140804a023897606d89ea02083660af408f37a802a0e881322ea812a29185f244183261038c9a05a93be3f8805e0a58a821129dda40490366e8827e02382ea29881f60c38645061c312521820e4ac408f103859233e9865011c46a004c21e3ae822e078804610a821e3ae8dea3f8805e0069f8e27a808e6d991067d781861bf8d922308a120048302225885a06c84ce3e48f8a3bd934681d8909023cdea00a8fe205a83a204c8cbe3318cfa4ec8126010840e1bd925e0a3404737a802a3f8805e05a801a0e8812a04c8a4603d9f8e509915e0118cc633e812610386f6023828d011cfe2441818628b835d00ac04600a83a60eb8265017c3a204a8e06333908e36b9b660178fe21d3422f08b833f7e389e909acec601f940d08bceba08783a20c48f9e56186c210382d2237844a0f7812a0e394f23f893fa09a8a8a569833e063822e53286ae012885e25e835312183510cfcd963ae821e04c8d3e04a83e653287260cf804909ac3123e795861b0840e0878eba11283de0e38fe24fe94f236582d223783a204c8d3e04a826a06383e65328726012933640d8ff240195a50e3c38e3e743e72168ca63a181b273743df4698ec646343db07f91790f4ca62012421f7e395060c4854a1ff917a084dc9e01f8889080c3b645e40b716f80b5049c7121f940c3084821e03040e70348126084820203943cf13e874d0f2c60a2b981350f0c97a01241fb17981f90efc5f23b443b70b683a90eccbfa11243ab598876d0e7c36e23b438b1f180490ddcc9645e43670aa9e5241042eb0ba836601f90410d9da0217b42ab0aa92d10bad0420afc00219180aa0af864d021c0865a091622c8847a0f6423f08f80f5009df3200983da16f82ea6d2864d0d6c6164c0417f05f9b2d0d4c146001847206742f70ea9f220bd80d9002c9920028f2d0d3d2d601f94f10d1d4ba22587490cdc10e012432b28e9c8d0b4d5063e782d256186c21038d761f943270f288750c3de521e28cdd078ceba0e881e104aca862aa81290beda9e000417b05e834d0b4d5063ae8ae221442c721a9d4a012400306a9a02017804a0be88c2000807e2b088ba1ff8bfa558895e251895222f83022e08895000c8ba680864e0b18656017888a0c482fa4b28ada377804a2949a0223081aa2fe8fe64348e5238a8c4617f94da3668e2634f82d2720a1a62b790be7e380010b4da02230805e0be81aa0b18656012805a005831222e8bfa3e88d4e19292c9075ccce858419b4198801017c8ba017816b0ce81d5017c2d201f82c6012816a01792c505ac01a225405f01f9c62794865600f801a230805e016853a2b2902a3e98a12180405f01f91323b3805e3268cc632f8cce1c483021ae8131017c07e44c9e52230877a066805e34f9f1a6dd90d27a381690b4c04a79482c60068ece463946652e81d64b294da77994361f98d3e4cd9b764349e8e4da42c70b182d258182f90c0c0364b042fb29294ed0b4d2b201f94850b3c1aa28484250b1dcfa521807e4ac82c60cc873e4f485490b1cac201f8e0e01282ca72787fe0b49e960b1905a72d87c2251807e2ba92ce87f8c9a2418d8e29b81a60b393aa23042d31cf961601f92c1) (ReplayFast.packedGroup 6 0x10381261e88e0e22180060cf89320648262704815e0428a9e2a4886e21c8656268807e3468d220ce81aa0e683d20bd824a01482520b5823a0a7864657485fa239806e156866a265412706a812634f80020f081c625a801211289e24b041db0f48a5e06341cf0c2821103ccd1203c414300092c1049c7a2344813102ac0aa049400711c8486001413708d88360aa40df727823501dc0760b681da49b805207384ee03380920374127033805103fcc9608d40033f88001038ca862aa8135000c00205040af624984210896d100dcd0a11c8036004989d00dc0ae1268d0a24d80fe0388af624b9d9200d822e0048a0228a8a26255895e61780da50284ae61540ff306894a25080fe00496d655f9846560820a0e584160478126615845e4c640ff03f8012082d8460939889038cd0a4fd801261784ae12d98564f9988502bcd0a00498a1020c0e208280ad00ac02a8658081023c08e012425723282fd093cb7a22683f1092c0921298049091c50e248408758c82e202140b302c823508fc38a05d9d85060c7a6067403b060803a01241ff21a81fd08ec4a628c811604842375218a9a0b2931506ec1ba0ea42332e9818d08bc38a24b421f02681622724043023804107fc38a249411707f8115044c1fe04441f307f81f1084c1fe2e241f707f81f5083c24e27a413b04e89e9035c0d627a42030cd89e9078df9e27a41d314889e9071c98227a41c309189e906fc23627a41bb07089e903ec0fa27a41b708c89e9019c33201941a31e883c9065caba0ca403f00f8705007c01e75741931e88df9045c7e2045418f1f887b9061c7e21ec404b2138049060c83e012417b210804905dc9720124173208804905ac82601241631e48049057c79a012413b25f8049049c82a01241232048049047c80e012411b2028049043cc0a012410b1e58049040cc0e01240ff20c804903bc81e01240d703f8049033c10201240ab0428049026ca5a01240931f38049023c7ca012407f0ce8b59016c24a09c84221e740030009041013c09237d8572026867e2d640372839f49000c07e000804e53281d60009f8e1b3807e00d807e01686c2064404f00084a223f80127e389ea06c808e03380d61bf804e07da11e2bf807e0d3872e32994863788e7e1dc910a44391122258e52414901285587a601280aa0aa888a112854a05e84b253640ab0048ae604d891a1128d3e5368a42760404f03586fe033808e7e389ea06c8012000904201f80aa0d3872e32994863788e7e1dc910a44391122259b76414901285587a6012804e33d8122626888a1b28ae604d891a265844a34f94da4268d962908dbe2b49be626c89aa2d8828a1e1404f0048146222804d035df8e45e80d68788001035c08e1289f8e23f81f60d38ca601f80020bc89ea06c80128338c962388aae52180d607c8de239f877244291122259b76404a1561e9804a25e883a04380c5033cab22aa8dd62a2808e7e389ea06c801223f800212880ce1bf80ee07d807e0d38ca67ab877244291122259b76404a1561e9804a25e885e20e8412784810f53687760a09d5a49540ef00082ee41040cf7e380028339179023df8e45e9a0200040373259485006c34e50340037e3800201f9179000dcda049801200d80ee128918e4cb800253c871e043910e44490523e381aa0a189ea1129d26012875e191400303b918e1129cda4cb80022bf811a05e94da290801a0aa808e03381263668012128a0da40e912e43394863e082c1046c0ce00d9cda4cb82be27a81b204988fe03b84a222582b2771901a3e581aa8179c9e00f40cf3269cda4cb82be27a80ee049811a225815e00d81b200488fe128a0da0338ece86297e65099855033dcda4cb82be27a84a283680ee049811a225815e00d88fe0ac81b20008a621128afe0aa811e53689927c8816222280ce5098139058c4a257f98625098d125f8411f366801244b9c9e521411b463844a36680022bf8012006817a25e808e0aa94da2b6881610382ba744912e1dd82765219dfa380873e42881be41c410f329a19900dc11e01280360469cda049904206a83e20d39f8e367871e27a810e0588449043c012259810e3269c85058c0ee02a9f8e27a834e0b6807e0fe8af6298889605883a205a8c0a1b7899a3db9516342813105ace3200e9dc1058c15e06a871e0f8801203b84a20aa8ed218c8182451910e10394da414934626482b618090967c8853627997e634f8486158403703b811e0128a621288afa00d89721f19fde6a7908e2a18a9e06a9f2273681260f890420af80aa22589ea82d8172057821204e4127230931100dd4ca00d82ea45e411f41088c27e389ea00484a20b38449046d4ca00d837a4c940ef0cf80ee0df408f34f808e40c94d9043c1a606c9b720c040ef01f8386495408f34f8d4a7ea82a9020d80e809988501edd1a0288bae79f81fa70440432be8daa28c403b022803a0108bae7469e7e5b38405010c03a02280422e99c1a70b8826204833a02087d6))) (q (q (ReplayFast.packedGroup 6 0x3bc8b208d40d7195888900fc65600f40cf3578235005c65600540cb195a08502fc1ca08d40b71959e5d029db8208d40a35898235027d0a208d409b1958465025c39a84383d9008c1aa00883c101cca120f6402325a833e03a80220aa89361128bfa01c402300880f101ec22e62540730048142084819a7a440630188071002c00a0e740771148235019d9d268d841a6c8405702f82da044402300881a9014cd2235e403315096ee1789979008c02205c816a00280320048d120164033004802205c811a05a80ee0028fe2344852e00c969226b951900cc45e7c84023004844a00c802223288ce23181c67fc8d0e3f88d1201081aa0098bfa625820660740230cf8022343808a1128012010cd127ce81a9008c032008805600282fe2e9829a0cf8052157868a72683d900cc0220028032025814d00cc04203d81c22339ee5008c0220108032004800a01d88ce07180f63438d1205281aa04584aa03a82065b540570048936002877609d809e0c88042019805600c807a23380f611381c63438d1206a811604c822a004888a00581960648392720814501ec066015809e01dc0320cf82fe2c89742004800a3f88d1206a81161028059019c09e23189be061405702780420c8806606b82aa015833d019c09e010800a0cf805223380f60eb806613884e618d83d9019c00a027833e010805223380f61198b260eb83222cd81a20aa805734481aa03a81ce0a440530bf9ee60538fe210b40432e7825500acba608c82fe35d801d009c14a02e81f1002dc120288bae00283a611e802a74682fe0268026121836e11a8012010863e0149e827ac820203390420b680760ed823a029887a1d881f20198752238405318f83a64e9888e0b782da16f81fa029805208d933e0f38055019cda27c98d15010c46a0db802a0099d1a2eb80a20bf809a01e800a0e98ed233d8fe281485be07e80a64308a862a2834a0198eb62d6a10601040a716f827a07e408707a8235009c39a009406717c8e8e310402700a9d1a2eb80a20bf809a11e800a07e864e2a380260e9837e0bc8362019835e18a854e014402b00a833d019c03206e402b0e6848600a806605a80860e987a623c816e21c80aa16f862d019cbae02881da02d402b2eb80a207680b600a80a22eb81da0f0806633a80f9019c3c2019802a02887a62eb81da11a8d0a55c80a5019c0a21e98bae076806500ac0a21e98bae076802a019c0d606383c2121819d00ac0a21e980120218bae07680660cf84863f89ff2032802a0b6888d032c08602887a61218bae076847a0028cfa33b816e30b80b6029c3a6012808e28980a5021cbae02881da0198a862a288c623688d62b78ae6063833e11a80860328cee03ec04a28a888d032cfe20048bae02881da08d847a00283a655c80ca345875a047810e2488b5a00a82da28c871a34c8752015402b07d8029032c3a634283be02380a72d6a05230040873f8846a0198a8a23188da2358ade2b9833e0aa8bae028818e2a38a86076823611e800a0e99e9a0488086029957234580fa0ef815628c82d602a40a70048cf6032822202940fb55c8d160ef892228c82da07d40872eb80a20768fe200280862b7818e048846a0198a8a23188da2358ae60cf82aa06a80122a38a8608d847a0e9888a064812603e810604e81f605082da253823a43580ca364905a33d8f3655c9d9a17c801904ec1de0e080b1041c0ce02a81f218b9ea268b8cc215a40fb05581fe02a814208b9576253824661340cb05f85d211a8165019c46a01985be09e40670199b82060847a0029cc62eb80a207683a601482de22380aa02dc0d606340670e680b6060847a0288bae002806604e88c622d818e2ad8332032837d035e0527cc9075032c5e67204067078806608340b7019818203580ca078836e11a816e02d40cb6e08bae02881da0e9813a231818e03282b60c640d7060847a00280d623188b62ad83320df40d707881ee060846a02d406706d818211e81be0938066078818211e80a22eb800a0e982026e080fa063810601481d22b781521a5406711e818203581e206f824e0288bae0e9806678a81d309ba01e159406702883a600c80660df41bf028800a0e988c622d81be7318219035c18211e80a200283a60358ade73181d222d81be086cab6086869203e837d074c24e0288182074424f07881ef0db816d035c1820288bae0e9818e0358692074c1e20e981d206d846a142a01e086418307b848606041ef0f08a8a0288bae06381ee1799c820e641ef07881c6060405701b81ed000c002015424b0008ac9091c00227f422f0008975084c0024b2420b00092ad064c0024b141470009239049c0024a640b3000926901bc06e02c407f797824501bc2e6197865a694401f0cf8126001806e1e88192038839a007864501bc1261e8806e0978006067406f10381262b987a20ce806e001893206491f22e9832221b89a21908232028828e49f833d01bc33a01b81021828d0a051406f3f88ae6) (ReplayFast.packedGroup 5 0x9833d007c0220cf80060f687a600a839a0b68afe00581aa00280f605b82c60f4801e0128027009835d007c022005800a1e988ee00a8a26283812203684d9001c33e0f687a6005802205b88ee0cf801e7ff927e05780324fe8006015835d001c33e0089ffe53281b200581aa002802a001804203580ce53c8ca602b401f008801606a80061e9800a03d802a0cf801e03280b62c98b3623c93c22b7802e0b180260a780d600cc94e050402f008801606a800a1e988ee00a80060cf895e06380d600b401f00880061e9802a345801e6f38a260278ed100bc08a0a7401f1e98016008800a03d807600a8d160eb88ee001833e49f810a00740170cf839a0058cf6001833e3b4803200b83d900cc1aa0058cf6112803601480063b48fe211c8486191904200c80bd014c02a008833e28083d26f3927e87a40330b681aa00a80220cf87220c6829e1368032170822601c86625c5403700580063b48cf63f88496062833e0f5831604b83da2be80220cf836a0d78e922a9823a031401711c8496121802a0088d1606a8fe20048016016822a0d6a00601b4017410802a0088d1606a8fe200180126eb830a018803603f863e0054037004833e221864601c858a65a9a4267e98d630785d500ac0f23428cee014833e00a802208582224108afe0c183160048cfe3f8803655588ee2f2998900dc33e0f58035014c02a0c183160018012008833e0f68afe0148ed25a18bca6628cee33f8fe223b80c60f58095014c33e0f680528388cea858405300a8022004833e2878fe2342807268d402b342802900bc63e1d18372811402b004802e33f80520cf81aa03a83d241082da2bf80223f8802a089831a5a199d217a889e1059a35014c33e00182aa0048022089817d00bc0060aa802e33f829100bc02e0f48102043801254690420b68afe008805205e809233f810200888ee10480c601e8ade1ea821e04f82a6165407b0019b9e3608d7a18b8b561d940530018162014868d00bc00600480225e382aa0cf927e4998cfe00b8b8e0a4404303980c2020402b008849a002401f3b483be02740070088ae61e8800623c812a342802200782a21e88ae600188f221c80e221b871200280f63f8809a00a80f20f480a602a808d00ac7a20088ae600188f203891f224c833e00a808a06a927e0ec977d008c02200481aa062833e01083c204580ba25a8d123f88d0e0ec8079010c0120cf83c2343804211240f30e6833d01fc65601f404f0138235)) (q (ReplayFast.packedGroup 4 0x782aa00880270b38209008c00600482120d183f64179b760ce804e028824a103401f001801a1128d9608483460fd905e6dd905a3cd82da0498e0e7dca09e70f8f463b4819208284ca13096866238a5e68d87d20798409005c0060d182122af8fe2049800e00680120e28022790905a3cd844a714801600782aa8278209008c00a084401f0cf80fe0f6401700180f20f483460848abe003801a004803a1128bee3658b45003c33e0e68006007800e0828012410844a0848a4e0d1833e3f88002790905a3e98abe2ba81262be80de0f4801600f81760e28cce0be823e01f8a9e21581aa7c88a1209086765738665007c00e0828012410844a0cf8fe20b34017001800e0828012410844a0848a4e0d1833e3f880027908d9a4169cb63e9812608b81426ef89ee06a8a12056860e14d803e021400f00180120d1833e3f88002410844a0848a4e790905a72d81d608b81427718c9a858400b2938449001cfe241080f2008801606a800633d800a1e9816e004802a0cfa10e1468066088832d001c0061e980220cf81aa0f6839a00780ea0039cf2045928e009400f1e9801600888864eb96be03497865e0800e01a8c1a163878d009c2da1e98016008800a03d816e) (ReplayFast.packedGroup 3 0x18346003801a004833e0028142005820a1008126367885a0008af20849cda2af80b200780223ec870a44291120e49e0240489da2778ee26ef831e069805d008c006003801a0d180120cf800a050801608284020499cda03b80b1007cde23768135002c012000800a05d82120cf8fe20e080b21128026005c33e084838202c80fe0018fe204980020d182122af800e0118019000c006000833d002c006003801a0d180120cf8fe20498016050822e329890e41682120029edd005c00608480160d18abe0cf83da3f8812603c800e00680121129c52)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z639:=zl 12 0 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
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
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  intro h16 h22 h32 h78 h84 h88 h92 h96 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27388 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 37 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z983 u84 84),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1862,(zp false [5,29,53] [] 0 0 (by decide)),Z1862,Z1862⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56)⟩,⟨⟨Z176,(zb 62 0 (by decide)),Z176,Z176⟩,⟨(R u88 Z1184 88),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2006,(zp false [9,29,33] [] 0 0 (by decide)),Z2006,Z2006⟩,(R u120 (R u88 (zu 55 1 [53,63,23] (by decide)) 88) 120)⟩,⟨⟨Z354,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z354,Z354⟩,⟨(R Z1381 u28 28),(zp false [20,57] [40] 1 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,24,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u92 Z594 92),(zp true [14,22,61] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1583,(zp false [3,17,53] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u16 Z2455 16),(zp false [29,51,63] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1067 u22 22),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1885,(zp false [6,17,54] [] 0 0 (by decide)),Z1885,Z1885⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [21,25] [16] 1 0 (by decide)) u22 22),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1266,(zp false [5,33] [40] 1 0 (by decide)),Z1266,Z1266⟩,⟨Z2053,(zp false [9,54,63] [] 0 0 (by decide)),Z2053,Z2053⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨Z392,(R (R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u32 32) u96 96),Z392,Z392⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [29,57] [46] 0 1 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,53,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R u16 Z683 16),(R (R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u32 32) u84 84) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1615,(zp false [3,24,39] [] 0 0 (by decide)),Z1615,Z1615⟩,bk113.1.1.2.1.1,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u88 Z1132 88),(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1939,(zp false [6,29,63] [] 0 0 (by decide)),Z1939,Z1939⟩,(R u120 (zu 53 1 [55,61,21] (by decide)) 120)⟩,⟨⟨Z286,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),Z286,Z286⟩,⟨Z1305,(zp false [6,63] [46] 0 1 (by decide)),Z1305,Z1305⟩,⟨(R u120 Z2091 120),(zp false [17,20,54] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨Z472,(R (R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u22 22) u32 32) u78 78) u96 96),Z472,Z472⟩,⟨Z1498,(zp false [39,54] [46] 0 1 (by decide)),Z1498,Z1498⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,39,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1749,(zp false [3,39,53] [] 0 0 (by decide)),Z1749,Z1749⟩,bk49.1.2.2.2.2.1,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1166,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96),Z1166,Z1166⟩,⟨Z1979,(zp false [9,18,20] [] 0 0 (by decide)),Z1979,Z1979⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z328,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z328,Z328⟩,⟨(R u92 Z1336 92),(zp false [18,20] [40] 1 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2201,(zp false [17,33,54] [] 0 0 (by decide)),Z2201,Z2201⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28)⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1525,(zp false [3,5,57] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk45.2.2.1.1.2.2,(zp false [24,57,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨(R Z908 u22 22),(R (R (R (zp true [21,31,41] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk49.2.1.1.1.2.1,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z988,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z988,Z988⟩,⟨Z1867,(zp false [5,33,63] [] 0 0 (by decide)),Z1867,Z1867⟩,(R (R (zl 51 1 [50,49,59,35,19] (by decide)) u84 84) u124 124)⟩,⟨⟨(R Z188 u84 84),(zb 62 3 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1191,(zp false [3,39] [40] 1 0 (by decide)),Z1191,Z1191⟩,⟨Z2021,(zp false [9,29,57] [] 0 0 (by decide)),Z2021,Z2021⟩,(R u120 (R u88 (zu 55 1 [63,39,23] (by decide)) 88) 120)⟩,⟨⟨Z360,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z360,Z360⟩,⟨(R u92 Z1387 92),(zp false [24,63] [40] 1 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1587,(zp false [3,18,20] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.1.1.2.2.1,(zp false [29,54,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 44 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1077,Z1077⟩,⟨Z1889,(zp false [6,18,53] [] 0 0 (by decide)),Z1889,Z1889⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u22 22) u56 56)⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1278,(zp false [5,57] [40] 1 0 (by decide)),Z1278,Z1278⟩,⟨Z2060,(zp false [17,18,30] [] 0 0 (by decide)),Z2060,Z2060⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z406,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z406,Z406⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(zp false [29,63] [46] 0 1 (by decide)),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,24,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z724,Z724⟩,⟨(R Z1620 u96 96),(zp false [3,29,33] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,bk113.1.2.1.1.2.2,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 53 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u88 Z1136 88),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1947,(zp false [6,51,54] [] 0 0 (by decide)),Z1947,Z1947⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨(R Z295 u78 78),(R (R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1313,(zp false [9,30] [46] 0 1 (by decide)),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,24,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z480,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z480,Z480⟩,⟨Z1505,(zp false [51,63] [40] 1 0 (by decide)),Z1505,Z1505⟩,⟨bk109.2.1.1.2.1,(zp false [20,54,63] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1768,(zp false [3,51,54] [] 0 0 (by decide)),Z1768,Z1768⟩,bk113.1.2.1.2.2.2,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 59 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1171 u24 24),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1985,(zp false [9,18,54] [] 0 0 (by decide)),Z1985,Z1985⟩,(R u120 (zu 54 1 [55,62,22] (by decide)) 120)⟩,⟨⟨Z334,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z334,Z334⟩,⟨Z1342,(zp false [18,53] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨Z2205,(zp false [17,39,63] [] 0 0 (by decide)),Z2205,Z2205⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R (R Z1541 u22 22) u32 32),(zp false [3,6,54] [] 0 0 (by decide)),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨bk45.2.1.2.1.2.2,(zp false [29,30,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) u124 124)⟩,⟨⟨(R Z931 u84 84),(R (R (R (zp true [21,31,62] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.2.1.2.1.1,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 39 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1005,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1875,(zp false [5,53,63] [] 0 0 (by decide)),Z1875,Z1875⟩,bk49.2.2.1.2.1⟩,⟨⟨(R Z193 u84 84),(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1230 88),(zp false [5,9] [40] 1 0 (by decide)),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2043,(zp false [9,33,63] [] 0 0 (by decide)),Z2043,Z2043⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u16 Z368 16),(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1391 92),(zp false [29,39] [40] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1591,(zp false [3,18,39] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.2.1,(zp false [39,51,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1093,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1093,Z1093⟩,⟨bk45.1.1.2.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(R (R (zl 53 0 [55,49,61,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨(R Z268 u22 22),(zp true [25,37] [32] 0 1 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1283,(zp false [6,20] [40] 1 0 (by decide)),Z1283,Z1283⟩,⟨(R Z2072 u56 56),(zp false [17,18,53] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1471,(zp false [30,54] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,29,54] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk49.1.2.1.2.2.2,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1148,(R (R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1148,Z1148⟩,⟨Z1959,(zp false [6,54,63] [] 0 0 (by decide)),Z1959,Z1959⟩,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1317,(zp false [9,63] [46] 0 1 (by decide)),Z1317,Z1317⟩,⟨Z2155,(zp false [17,29,39] [] 0 0 (by decide)),Z2155,Z2155⟩,bk107.2.2.2.1.1⟩,⟨⟨Z488,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z488,Z488⟩,⟨Z1510,(zp false [53,57] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.2.1.1,(zp false [24,29,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [21,22,62] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1772,(zp false [3,54,63] [] 0 0 (by decide)),Z1772,Z1772⟩,bk113.1.2.2.1.2.2,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 59 4 (by decide)),Z141,Z141⟩,⟨(R u88 Z1176 88),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1989,(zp false [9,20,51] [] 0 0 (by decide)),Z1989,Z1989⟩,(R u120 (zu 55 1 [54,53,63] (by decide)) 120)⟩,⟨⟨Z343,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z343,Z343⟩,⟨(R u92 Z1347 92),(zp false [20,29] [40] 1 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk43.2.1.1.1.1,(zp false [17,53,54] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1554,(zp false [3,9,39] [] 0 0 (by decide)),Z1554,Z1554⟩,⟨bk109.2.1.2.2.2.1,(zp false [29,33,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 0 2 (by decide))⟩,⟨⟨Z941,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z941,Z941⟩,⟨Z1837,(zp false [5,18,39] [] 0 0 (by decide)),Z1837,Z1837⟩,bk113.2.1.1.2.2.2,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1057,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1057,Z1057⟩,⟨Z1879,(zp false [6,9,63] [] 0 0 (by decide)),Z1879,Z1879⟩,bk113.2.2.1.2.2.2⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(zp false [5,24] [40] 1 0 (by decide)),(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z2048,(zp false [9,51,54] [] 0 0 (by decide)),Z2048,Z2048⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u88 Z385 88),(zp true [7,35,37] [] 0 0 (by decide)),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u92 Z1395 92),(zp false [29,54] [46] 0 1 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2241 107),(zp false [18,39,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1611,(zp false [3,20,39] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.1.1.2.1,(zp false [51,53,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 12 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u88 Z1124 88),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨bk109.1.1.2.1.2,(zp false [6,29,39] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨(R Z272 u22 22),(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1293,(zp false [6,51] [46] 0 1 (by decide)),Z1293,Z1293⟩,⟨(R u120 Z2081 120),(zp false [17,20,33] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z455,(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),Z455,Z455⟩,⟨Z1489,(zp false [33,53] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,30,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u16 Z778 16),(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,30,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk49.1.2.2.2.1,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1162,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),Z1162,Z1162⟩,⟨Z1967,(zp false [9,17,39] [] 0 0 (by decide)),Z1967,Z1967⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z310,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),Z310,Z310⟩,⟨Z1327,(zp false [17,53] [46] 0 1 (by decide)),Z1327,Z1327⟩,⟨Z2178,(zp false [17,29,57] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z500,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z500,Z500⟩,⟨Z1516,(zp false [3,5,17] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk109.2.1.2.1.1,(zp false [24,39,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1779,(zp false [5,9,18] [] 0 0 (by decide)),Z1779,Z1779⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 61 1 (by decide)),Z164,Z164⟩,⟨(R u88 Z1180 88),(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1993,(zp false [9,24,39] [] 0 0 (by decide)),Z1993,Z1993⟩,(R u120 (zu 55 1 [54,63,39] (by decide)) 120)⟩,⟨⟨Z349,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u22 22) u32 32) u96 96),Z349,Z349⟩,⟨Z1353,(zp false [20,39] [40] 1 0 (by decide)),Z1353,Z1353⟩,⟨bk43.2.1.1.2.1.2,(zp false [18,20,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk109.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u32 32) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1569 u78 78) u96 96),(zp false [3,17,24] [] 0 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z959,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z959,Z959⟩,⟨Z1853,(zp false [5,24,63] [] 0 0 (by decide)),Z1853,Z1853⟩,(zu 51 0 [50,59,19] (by decide)),(zb 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 38 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z984 u84 84),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1863,(zp false [5,29,54] [] 0 0 (by decide)),Z1863,Z1863⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56)⟩,⟨⟨Z178,(m.conC 6 (by decide)),Z178,Z178⟩,⟨Z1186,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z1186,Z1186⟩,⟨Z2017,(zp false [9,29,39] [] 0 0 (by decide)),Z2017,Z2017⟩,(R u120 (R u88 (zu 55 1 [53,39,23] (by decide)) 88) 120)⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1382 u28 28),(zp false [20,63] [40] 1 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.2.1.1.1.1,(zp false [18,29,30] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u92 Z599 92),(zp true [14,22,62] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1584,(zp false [3,17,54] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2456,(zp false [29,53,54] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 42 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1068,(zp true [25,37,41] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1886,(zp false [6,17,63] [] 0 0 (by decide)),Z1886,Z1886⟩,(m.sepC 53 (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [21,31] [16] 1 0 (by decide)) u22 22) u32 32) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1267,(zp false [5,53] [40] 1 0 (by decide)),Z1267,Z1267⟩,⟨Z2054,(zp false [9,57,63] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R u88 Z395 88),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(zp false [29,63] [40] 0 0 (by decide)),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.1,(zp false [18,54,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [19,21,62] [] 0 0 (by decide)) u22 22) u84 84),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1617,(zp false [3,24,51] [] 0 0 (by decide)),Z1617,Z1617⟩,bk113.1.2.1.1.1,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u88 Z1133 88),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1943,(zp false [6,30,63] [] 0 0 (by decide)),Z1943,Z1943⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨Z289,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),Z289,Z289⟩,⟨Z1306,(zp false [9,20] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨(R u120 Z2094 120),(zp false [17,20,63] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z475,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z475,Z475⟩,⟨Z1499,(zp false [39,63] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk109.1.2.2.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112) u124 124),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1754,(zp false [3,39,54] [] 0 0 (by decide)),Z1754,Z1754⟩,bk49.1.2.1.1.2.2,(zb 22 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 57 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1167,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z1167,Z1167⟩,⟨Z1980,(zp false [9,18,29] [] 0 0 (by decide)),Z1980,Z1980⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨Z330,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z330,Z330⟩,⟨(R u92 Z1337 92),(zp false [18,29] [46] 0 1 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2202,(zp false [17,39,51] [] 0 0 (by decide)),Z2202,Z2202⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28)⟩,⟨⟨Z509,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z509,Z509⟩,⟨Z1526,(zp false [3,5,63] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk45.2.1.2.2.2.2,(zp false [29,30,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z926,(R (R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u32 32) u96 96) u112 112),Z926,Z926⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.2.1.2.2,(zb 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 38 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z992,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z992,Z992⟩,⟨Z1870,(zp false [5,39,51] [] 0 0 (by decide)),Z1870,Z1870⟩,(m.sepC 52 (by decide))⟩,⟨⟨(R Z190 u84 84),(zb 62 4 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1192,(zp false [3,39] [46] 0 1 (by decide)),Z1192,Z1192⟩,⟨Z2022,(zp false [9,29,63] [] 0 0 (by decide)),Z2022,Z2022⟩,(R u120 (zl 55 1 [54,53,51,63,39] (by decide)) 120)⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1388 92),(zp false [24,63] [46] 0 1 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.1.2.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1588,(zp false [3,18,24] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.2.1.2.1,(zp false [29,57,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z35,(m.conC 4 (by decide)),Z35,Z35⟩,⟨Z1089,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1089,Z1089⟩,⟨Z1890,(zp false [6,18,63] [] 0 0 (by decide)),Z1890,Z1890⟩,(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨Z244,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96),Z244,Z244⟩,⟨Z1279,(zp false [5,63] [40] 1 0 (by decide)),Z1279,Z1279⟩,⟨Z2062,(zp false [17,18,33] [] 0 0 (by decide)),Z2062,Z2062⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1466,(zp false [30,39] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨bk43.2.2.1.1.1,(zp false [20,29,30] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1622 u96 96),(zp false [3,29,39] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,bk113.1.2.1.1.2.1,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u88 Z1137 88),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1953,(zp false [6,51,63] [] 0 0 (by decide)),Z1953,Z1953⟩,(zl 53 1 [52,49,61,37,21] (by decide))⟩,⟨⟨Z296,(R (R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96) u112 112),Z296,Z296⟩,⟨Z1314,(zp false [9,53] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z483,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z483,Z483⟩,⟨Z1506,(zp false [51,63] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk109.2.1.1.2.2.2,(zp false [24,29,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1769,(zp false [3,51,63] [] 0 0 (by decide)),Z1769,Z1769⟩,bk113.1.2.1.2.2.1,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 59 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1173 u24 24),(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1986,(zp false [9,18,63] [] 0 0 (by decide)),Z1986,Z1986⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨Z335,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z335,Z335⟩,⟨(R u92 Z1344 92),(zp false [18,54] [46] 0 1 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2206,(zp false [17,51,53] [] 0 0 (by decide)),Z2206,Z2206⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1544 u22 22),(zp false [3,6,63] [] 0 0 (by decide)),(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨bk45.2.1.2.1.1,(zp false [29,33,39] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R Z932 u84 84),(R (zp true [21,35,37] [] 0 0 (by decide)) u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,17,63] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.2.1.1.2.2.1,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 39 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z1014 u24 24) u28 28),(zp true [22,61,62] [] 0 0 (by decide)),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1876,(zp false [5,54,63] [] 0 0 (by decide)),Z1876,Z1876⟩,bk113.2.2.1.2.1⟩,⟨⟨Z194,(R (R (zp true [7,31] [32] 0 0 (by decide)) u32 32) u96 96),Z194,Z194⟩,⟨(R u120 (R u88 Z1231 88) 120),(zp false [5,17] [40] 1 0 (by decide)),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2044,(zp false [9,39,54] [] 0 0 (by decide)),Z2044,Z2044⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 Z371 16),(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1392 92),(zp false [29,51] [46] 0 1 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,30,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z639,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z639,Z639⟩,⟨Z1592,(zp false [3,18,54] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.1,(zp false [39,53,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 47 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1094,(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1094,Z1094⟩,⟨bk45.1.2.1.1.1,(zp false [6,24,39] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(R u120 (zu 53 1 [52,55,61] (by decide)) 120)⟩,⟨⟨Z269,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),Z269,Z269⟩,⟨Z1286,(zp false [6,20] [46] 0 1 (by decide)),Z1286,Z1286⟩,⟨Z2076,(zp false [17,18,54] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,35,41] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1472,(zp false [30,57] [46] 0 1 (by decide)),Z1472,Z1472⟩,⟨bk45.1.2.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,29,57] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,bk49.1.2.2.1.1,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 54 0 (by decide)),Z87,Z87⟩,⟨Z1159,(R (R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1159,Z1159⟩,⟨Z1962,(zp false [9,17,24] [] 0 0 (by decide)),Z1962,Z1962⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z300,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),Z300,Z300⟩,⟨Z1324,(zp false [17,20] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨Z2175,(zp false [17,29,51] [] 0 0 (by decide)),Z2175,Z2175⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z489,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1513,(zp false [53,63] [46] 0 1 (by decide)),Z1513,Z1513⟩,⟨bk109.1.2.1.2.2.1,(zp false [24,29,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 62 1 [63,60,58,54,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1774,(zp false [3,57,63] [] 0 0 (by decide)),Z1774,Z1774⟩,bk113.2.1.1.1.1,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z147,(m.conC 0 (by decide)),Z147,Z147⟩,⟨(R u88 Z1177 88),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1990,(zp false [9,20,54] [] 0 0 (by decide)),Z1990,Z1990⟩,(R u120 (R u88 (zu 55 1 [54,53,23] (by decide)) 88) 120)⟩,⟨⟨Z344,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z344,Z344⟩,⟨(R u92 Z1348 92),(zp false [20,30] [40] 1 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk45.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1563,(zp false [3,9,54] [] 0 0 (by decide)),Z1563,Z1563⟩,⟨bk109.2.1.2.1.2,(zp false [29,33,63] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z944,(zp true [22,26,61] [] 0 0 (by decide)),Z944,Z944⟩,⟨Z1847,(zp false [5,18,63] [] 0 0 (by decide)),Z1847,Z1847⟩,bk113.2.1.1.1.2.1,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1063 u22 22),(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1881,(zp false [6,17,18] [] 0 0 (by decide)),Z1881,Z1881⟩,bk113.2.2.1.2.2.1⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1254,(zp false [5,29] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨Z2049,(zp false [9,51,57] [] 0 0 (by decide)),Z2049,Z2049⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z386,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z386,Z386⟩,⟨Z1397,(zp false [29,57] [40] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2242,(zp false [18,39,63] [] 0 0 (by decide)),Z2242,Z2242⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1612,(zp false [3,20,51] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.2.1.2.2,(zp false [53,54,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u88 Z1125 88),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u120 (zu 53 1 [55,49,61] (by decide)) 120)⟩,⟨⟨(R Z273 u22 22),(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1301,(zp false [6,53] [46] 0 1 (by decide)),Z1301,Z1301⟩,⟨(R u120 Z2085 120),(zp false [17,20,39] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z459,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z459,Z459⟩,⟨Z1490,(zp false [33,57] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,33,63] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u16 Z779 16),(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1731,(zp false [3,30,63] [] 0 0 (by decide)),Z1731,Z1731⟩,bk49.1.2.2.1.2.2,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 54 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1163,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z1163,Z1163⟩,⟨Z1970,(zp false [9,17,53] [] 0 0 (by decide)),Z1970,Z1970⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z320,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z320,Z320⟩,⟨(R Z1330 u28 28),(zp false [17,54] [46] 0 1 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2195,(zp false [17,29,63] [] 0 0 (by decide)),Z2195,Z2195⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z501,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨Z1517,(zp false [3,5,24] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨(R u109 Z2328 109),(zp false [24,39,63] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z883,(R (R (R (zp true [21,31,35] [] 0 0 (by decide)) u22 22) u32 32) u96 96),Z883,Z883⟩,⟨Z1780,(zp false [5,9,29] [] 0 0 (by decide)),Z1780,Z1780⟩,(m.sepC 50 (by decide)),(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z165,(m.conC 7 (by decide)),Z165,Z165⟩,⟨(R u88 Z1181 88),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1994,(zp false [9,24,53] [] 0 0 (by decide)),Z1994,Z1994⟩,(R u120 (R u88 (zu 55 1 [54,63,23] (by decide)) 88) 120)⟩,⟨⟨Z350,(zp true [7,22,28] [] 0 0 (by decide)),Z350,Z350⟩,⟨Z1358,(zp false [20,51] [40] 1 0 (by decide)),Z1358,Z1358⟩,⟨(R u43 Z2225 43),(zp false [18,20,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,22,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1570 u78 78),(zp false [3,17,29] [] 0 0 (by decide)),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,39,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 10 (by decide))⟩,⟨⟨Z960,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z960,Z960⟩,⟨Z1856,(zp false [5,29,33] [] 0 0 (by decide)),Z1856,Z1856⟩,(zu 51 0 [49,59,19] (by decide)),(zb 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 38 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z985 u84 84),(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1864,(zp false [5,29,63] [] 0 0 (by decide)),Z1864,Z1864⟩,(R u120 (zu 51 1 [50,55,35] (by decide)) 120)⟩,⟨⟨Z182,(zb 62 1 (by decide)),Z182,Z182⟩,⟨Z1187,(zp false [3,20] [40] 1 0 (by decide)),Z1187,Z1187⟩,⟨Z2018,(zp false [9,29,51] [] 0 0 (by decide)),Z2018,Z2018⟩,(R u120 (R u88 (zu 55 1 [51,63,23] (by decide)) 88) 120)⟩,⟨⟨Z357,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z357,Z357⟩,⟨(R Z1384 u28 28),(zp false [24,29] [46] 0 1 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,29,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1585,(zp false [3,17,57] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.1.1.2.2,(zp false [29,53,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1070,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1070,Z1070⟩,⟨Z1887,(zp false [6,18,29] [] 0 0 (by decide)),Z1887,Z1887⟩,(zu 53 0 [52,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (R (zp true [21,31] [32] 0 1 (by decide)) u22 22) u32 32) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1275,(zp false [5,53] [46] 0 1 (by decide)),Z1275,Z1275⟩,⟨Z2056,(zp false [17,18,20] [] 0 0 (by decide)),Z2056,Z2056⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(zp false [29,63] [40] 1 0 (by decide)),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨Z688,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z688,Z688⟩,⟨Z1618,(zp false [3,24,57] [] 0 0 (by decide)),Z1618,Z1618⟩,bk113.1.1.2.2.2.2,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u88 Z1134 88),(R (R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1944,(zp false [6,33,63] [] 0 0 (by decide)),Z1944,Z1944⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z292,(R (R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96) u112 112),Z292,Z292⟩,⟨Z1307,(zp false [9,29] [40] 1 0 (by decide)),Z1307,Z1307⟩,⟨(R Z2097 u112 112),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z477,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Z477,Z477⟩,⟨Z1503,(zp false [51,53] [46] 0 1 (by decide)),Z1503,Z1503⟩,⟨bk109.2.1.1.1.1,(zp false [20,53,54] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u16 Z790 16),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1755,(zp false [3,39,57] [] 0 0 (by decide)),Z1755,Z1755⟩,bk113.1.2.2.1.1,(zb 22 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1168,(R (R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1168,Z1168⟩,⟨Z1981,(zp false [9,18,39] [] 0 0 (by decide)),Z1981,Z1981⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨Z331,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z331,Z331⟩,⟨Z1340,(zp false [18,30] [46] 0 1 (by decide)),Z1340,Z1340⟩,⟨Z2203,(zp false [17,39,54] [] 0 0 (by decide)),Z2203,Z2203⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z510 u78 78),(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1529,(zp false [3,6,29] [] 0 0 (by decide)),Z1529,Z1529⟩,⟨bk45.2.1.2.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z929,(R (R (R (R (zp true [21,31,59] [] 0 0 (by decide)) u22 22) u32 32) u96 96) u124 124),Z929,Z929⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,17,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.1.2.2.1,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 38 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z993,Z993⟩,⟨Z1873,(zp false [5,39,63] [] 0 0 (by decide)),Z1873,Z1873⟩,bk49.2.2.1.1.2.2⟩,⟨⟨(R Z191 u84 84),(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1193,(zp false [3,63] [40] 1 0 (by decide)),Z1193,Z1193⟩,⟨Z2035,(zp false [9,30,63] [] 0 0 (by decide)),Z2035,Z2035⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1389 92),(zp false [29,30] [46] 0 1 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R Z613 u80 80),(zp true [14,28,62] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1589,(zp false [3,18,29] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.2.2.2.2,(zp false [30,53,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1090,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1090,Z1090⟩,⟨bk45.1.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (R (zl 53 0 [52,55,61,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨Z247,(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),Z247,Z247⟩,⟨Z1280,(zp false [6,17] [46] 0 1 (by decide)),Z1280,Z1280⟩,⟨Z2064,(zp false [17,18,39] [] 0 0 (by decide)),Z2064,Z2064⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk1.2.2.2.1.2.2,(R (R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨Z1467,(zp false [30,51] [46] 0 1 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z764,(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z764,Z764⟩,⟨(R Z1623 u96 96),(zp false [3,29,51] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1140,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z1140,Z1140⟩,⟨Z1955,(zp false [6,53,54] [] 0 0 (by decide)),Z1955,Z1955⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z297 u78 78),(R (R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u96 96) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,(zp false [9,57] [40] 1 0 (by decide)),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,24,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z484,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z484,Z484⟩,⟨Z1507,(zp false [53,54] [46] 0 1 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.1.1.2,(zp false [24,29,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1770,(zp false [3,53,57] [] 0 0 (by decide)),Z1770,Z1770⟩,bk113.1.2.2.2.2.1,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 8 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1174,(R (R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1174,Z1174⟩,⟨Z1987,(zp false [9,20,33] [] 0 0 (by decide)),Z1987,Z1987⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z340,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z340,Z340⟩,⟨(R u92 Z1345 92),(zp false [18,63] [46] 0 1 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1550,(zp false [3,9,20] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk45.2.2.1.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z933 u84 84),(zp true [22,25,61] [] 0 0 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨bk107.1.2.1.1.1,(zp false [5,18,24] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk113.2.1.1.2.1,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1042,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1042,Z1042⟩,⟨Z1877,(zp false [5,57,63] [] 0 0 (by decide)),Z1877,Z1877⟩,bk113.2.2.1.1.1⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u120 (R u88 Z1237 88) 120),(zp false [5,18] [40] 0 0 (by decide)),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2046,(zp false [9,39,57] [] 0 0 (by decide)),Z2046,Z2046⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z380,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z380,Z380⟩,⟨(R u92 Z1393 92),(zp false [29,53] [40] 1 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,33,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1593 u32 32),(zp false [3,18,63] [] 0 0 (by decide)),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk113.1.1.1.2.2.2,(zp false [39,53,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u88 Z1122 88),(R (R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨bk109.1.1.2.1.1,(zp false [6,24,63] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨(R Z270 u22 22),(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1290,(zp false [6,29] [46] 0 1 (by decide)),Z1290,Z1290⟩,⟨(R u120 Z2078 120),(zp false [17,18,63] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1473,(zp false [30,63] [46] 0 1 (by decide)),Z1473,Z1473⟩,⟨bk45.2.1.1.1.1,(zp false [20,29,63] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,29,63] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.1.2.1.2.2.1,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 54 1 (by decide)),Z88,Z88⟩,⟨Z1160,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96),Z1160,Z1160⟩,⟨Z1964,(zp false [9,17,29] [] 0 0 (by decide)),Z1964,Z1964⟩,(R (zl 54 0 [55,52,50,62,38] (by decide)) u56 56)⟩,⟨⟨Z308,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),Z308,Z308⟩,⟨Z1325,(zp false [17,29] [46] 0 1 (by decide)),Z1325,Z1325⟩,⟨Z2176,(zp false [17,29,53] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z495,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z495,Z495⟩,⟨Z1514,(zp false [57,63] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk109.1.2.1.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [21,25,61] [] 0 0 (by decide)) u22 22),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1775,(zp false [5,6,29] [] 0 0 (by decide)),Z1775,Z1775⟩,bk113.1.2.2.2.2.2,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 1 (by decide)),Z160,Z160⟩,⟨(R u88 Z1178 88),(R (R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u96 96) u112 112) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1991,(zp false [9,20,63] [] 0 0 (by decide)),Z1991,Z1991⟩,(R u120 (zu 55 1 [54,51,63] (by decide)) 120)⟩,⟨⟨Z346,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z346,Z346⟩,⟨(R u92 Z1349 92),(zp false [20,30] [46] 0 1 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,54,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1566 u78 78) u96 96),(zp false [3,17,18] [] 0 0 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [29,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z953,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z953,Z953⟩,⟨Z1849,(zp false [5,20,63] [] 0 0 (by decide)),Z1849,Z1849⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1064 u22 22),(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1882,(zp false [6,17,20] [] 0 0 (by decide)),Z1882,Z1882⟩,bk113.2.1.2.2.2.2⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1255,(zp false [5,30] [40] 1 0 (by decide)),Z1255,Z1255⟩,⟨Z2050,(zp false [9,53,57] [] 0 0 (by decide)),Z2050,Z2050⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u88 Z389 88),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1412,(zp false [29,57] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1613,(zp false [3,20,63] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.1.2.2.1,(zp false [54,57,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1128,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1128,Z1128⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨Z277,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),Z277,Z277⟩,⟨Z1302,(zp false [6,54] [46] 0 1 (by decide)),Z1302,Z1302⟩,⟨(R u120 Z2087 120),(zp false [17,20,51] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨Z466,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z466,Z466⟩,⟨Z1493,(zp false [33,63] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨(R u45 Z2312 45),(zp false [20,39,53] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u16 Z781 16),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1742,(zp false [3,33,39] [] 0 0 (by decide)),Z1742,Z1742⟩,bk49.1.2.2.1.2.1,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 9 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1164,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1164,Z1164⟩,⟨Z1975,(zp false [9,17,57] [] 0 0 (by decide)),Z1975,Z1975⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z321,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z321,Z321⟩,⟨(R u92 Z1334 92),(zp false [17,63] [40] 1 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2196,(zp false [17,30,51] [] 0 0 (by decide)),Z2196,Z2196⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨Z505,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z505,Z505⟩,⟨Z1518,(zp false [3,5,29] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.2.2.1.1.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R Z904 u22 22),(R (R (R (zp true [21,31,37] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1781,(zp false [5,9,57] [] 0 0 (by decide)),Z1781,Z1781⟩,bk49.2.1.2.1.2.1,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 61 2 (by decide)),Z172,Z172⟩,⟨(R u88 Z1182 88),(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1995,(zp false [9,24,57] [] 0 0 (by decide)),Z1995,Z1995⟩,(R u120 (R u88 (zu 55 1 [54,39,23] (by decide)) 88) 120)⟩,⟨⟨Z351,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z351,Z351⟩,⟨Z1360,(zp false [20,53] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z565,(zp true [14,22,28] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [3,17,30] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [29,51,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 3 0 (by decide))⟩,⟨⟨Z962,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z962,Z962⟩,⟨Z1858,(zp false [5,29,39] [] 0 0 (by decide)),Z1858,Z1858⟩,(zu 51 0 [59,35,19] (by decide)),(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 38 2 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R Z986 u84 84),(zp true [22,38,62] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1866,(zp false [5,30,63] [] 0 0 (by decide)),Z1866,Z1866⟩,(R u120 (zu 51 1 [49,55,35] (by decide)) 120)⟩,⟨⟨Z185,(zb 62 2 (by decide)),Z185,Z185⟩,⟨Z1190,(zp false [3,29] [46] 0 1 (by decide)),Z1190,Z1190⟩,⟨Z2020,(zp false [9,29,53] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u120 (R u88 (zu 55 1 [51,39,23] (by decide)) 88) 120)⟩,⟨⟨(R u16 Z358 16),(zp true [7,28,62] [] 0 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1385 u28 28),(zp false [24,30] [46] 0 1 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z606,(zp true [14,26,28] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1586,(zp false [3,17,63] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.1.2.1,(zp false [29,53,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1076,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1076,Z1076⟩,⟨Z1888,(zp false [6,18,39] [] 0 0 (by decide)),Z1888,Z1888⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.2.1.1,(zp true [22,28] [32] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1276,(zp false [5,54] [46] 0 1 (by decide)),Z1276,Z1276⟩,⟨Z2058,(zp false [17,18,29] [] 0 0 (by decide)),Z2058,Z2058⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(zp false [29,63] [46] 0 0 (by decide)),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z696,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u112 112),Z696,Z696⟩,⟨(R Z1619 u96 96),(zp false [3,29,30] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,bk113.1.1.2.2.2.1,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 51 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u88 Z1135 88),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1946,(zp false [6,39,63] [] 0 0 (by decide)),Z1946,Z1946⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨(R Z294 u78 78),(R (R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1312,(zp false [9,29] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,24,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z478,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z478,Z478⟩,⟨Z1504,(zp false [51,54] [46] 0 1 (by decide)),Z1504,Z1504⟩,⟨bk109.1.2.2.1.2,(zp false [20,53,63] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R u16 Z792 16),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1756,(zp false [3,39,63] [] 0 0 (by decide)),Z1756,Z1756⟩,bk113.1.2.2.1.2.1,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 59 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1169 u24 24),(R (R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1982,(zp false [9,18,51] [] 0 0 (by decide)),Z1982,Z1982⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨Z333,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z333,Z333⟩,⟨Z1341,(zp false [18,39] [40] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2204,(zp false [17,39,57] [] 0 0 (by decide)),Z2204,Z2204⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1538,(zp false [3,6,39] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk45.2.1.2.2.2.1,(zp false [29,30,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩,⟨⟨(R Z930 u84 84),(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,17,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.2.1.2.1.2.1,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 39 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z999,(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),Z999,Z999⟩,⟨Z1874,(zp false [5,51,63] [] 0 0 (by decide)),Z1874,Z1874⟩,bk49.2.1.2.2.2.2⟩,⟨⟨(R Z192 u84 84),(R (R (zp true [7,31] [16] 0 0 (by decide)) u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1200,(zp false [3,63] [46] 0 1 (by decide)),Z1200,Z1200⟩,⟨Z2041,(zp false [9,33,54] [] 0 0 (by decide)),Z2041,Z2041⟩,bk49.2.2.2.1.1⟩,⟨⟨Z366,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z366,Z366⟩,⟨(R u92 Z1390 92),(zp false [29,33] [40] 1 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [18,29,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z618,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z618,Z618⟩,⟨Z1590,(zp false [3,18,30] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u49 Z2505 49),(zp false [33,54,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1091,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1091,Z1091⟩,⟨bk45.1.1.2.2.2.2,(zp false [6,20,63] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22)⟩,⟨⟨Z262,(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),Z262,Z262⟩,⟨Z1281,(zp false [6,18] [46] 0 1 (by decide)),Z1281,Z1281⟩,⟨Z2067,(zp false [17,18,51] [] 0 0 (by decide)),Z2067,Z2067⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1468,(zp false [30,53] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.2.1.1,(zp false [20,29,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1624,(zp false [3,29,53] [] 0 0 (by decide)),Z1624,Z1624⟩,(m.sepC 49 (by decide)),(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1146,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1146,Z1146⟩,⟨Z1956,(zp false [6,53,63] [] 0 0 (by decide)),Z1956,Z1956⟩,(zu 54 0 [52,62,22] (by decide))⟩,⟨⟨(R Z298 u78 78),(R (R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u96 96) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(zp false [9,63] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,29,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z485,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z485,Z485⟩,⟨Z1509,(zp false [53,57] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.1.2.2.2,(zp false [24,29,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1771,(zp false [3,53,63] [] 0 0 (by decide)),Z1771,Z1771⟩,bk113.1.2.2.2.1,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 59 3 (by decide)),Z139,Z139⟩,⟨(R u88 Z1175 88),(R (R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1988,(zp false [9,20,39] [] 0 0 (by decide)),Z1988,Z1988⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z341,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z341,Z341⟩,⟨(R u92 Z1346 92),(zp false [20,24] [40] 1 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,51,63] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk45.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1552,(zp false [3,9,29] [] 0 0 (by decide)),Z1552,Z1552⟩,⟨bk109.2.1.2.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z936,(zp true [22,26,28] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1833,(zp false [5,18,29] [] 0 0 (by decide)),Z1833,Z1833⟩,bk113.2.1.1.1.2.2,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1056,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1056,Z1056⟩,⟨Z1878,(zp false [6,9,18] [] 0 0 (by decide)),Z1878,Z1878⟩,bk113.2.2.2.1.1⟩,⟨⟨bk1.2.2.1.1.2.1,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R u120 (R u88 Z1243 88) 120),(zp false [5,20] [40] 1 0 (by decide)),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2047,(zp false [9,39,63] [] 0 0 (by decide)),Z2047,Z2047⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R u88 Z382 88),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u92 Z1394 92),(zp false [29,53] [46] 0 1 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,39,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1610,(zp false [3,20,29] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.1.1.2.2,(zp false [39,57,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 10 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u88 Z1123 88),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨bk109.1.1.2.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨(R Z271 u22 22),(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1292,(zp false [6,30] [46] 0 1 (by decide)),Z1292,Z1292⟩,⟨Z2079,(zp false [17,20,29] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1477,(zp false [33,39] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.2.1.1,(zp false [20,30,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z776,(R (R (R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u124 124),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,30,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk49.1.2.1.2.1,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 54 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1161,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z1161,Z1161⟩,⟨Z1965,(zp false [9,17,33] [] 0 0 (by decide)),Z1965,Z1965⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z309,(zp true [35,37] [16] 0 0 (by decide)),Z309,Z309⟩,⟨Z1326,(zp false [17,30] [46] 0 1 (by decide)),Z1326,Z1326⟩,⟨Z2177,(zp false [17,29,54] [] 0 0 (by decide)),Z2177,Z2177⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z499,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z499,Z499⟩,⟨Z1515,(zp false [57,63] [46] 0 1 (by decide)),Z1515,Z1515⟩,⟨bk109.1.2.1.1.2,(zp false [24,30,63] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [21,26,31] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1778,(zp false [5,6,63] [] 0 0 (by decide)),Z1778,Z1778⟩,bk113.1.2.1.2.1,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 61 0 (by decide)),Z162,Z162⟩,⟨(R u88 Z1179 88),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1992,(zp false [9,24,29] [] 0 0 (by decide)),Z1992,Z1992⟩,(R u120 (R u88 (zu 55 1 [54,51,23] (by decide)) 88) 120)⟩,⟨⟨Z347,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z347,Z347⟩,⟨Z1352,(zp false [20,33] [40] 1 0 (by decide)),Z1352,Z1352⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [3,17,20] [] 0 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,39,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(m.conC 4 (by decide))⟩,⟨⟨Z958,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z958,Z958⟩,⟨Z1850,(zp false [5,24,57] [] 0 0 (by decide)),Z1850,Z1850⟩,(m.sepC 51 (by decide)),(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 41 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1065 u22 22),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1884,(zp false [6,17,29] [] 0 0 (by decide)),Z1884,Z1884⟩,bk113.2.1.2.2.2.1⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1261,(zp false [5,30] [46] 0 1 (by decide)),Z1261,Z1261⟩,⟨Z2051,(zp false [9,54,57] [] 0 0 (by decide)),Z2051,Z2051⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u88 Z391 88),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u92 Z1442 92),(zp false [29,57] [46] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R u16 Z682 16),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1614,(zp false [3,24,29] [] 0 0 (by decide)),Z1614,Z1614⟩,bk113.1.1.2.1.2.1,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 51 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1131,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1131,Z1131⟩,⟨bk109.1.2.1.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(R u120 (zu 53 1 [55,61,37] (by decide)) 120)⟩,⟨⟨Z283,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),Z283,Z283⟩,⟨Z1304,(zp false [6,63] [40] 1 0 (by decide)),Z1304,Z1304⟩,⟨Z2088,(zp false [17,20,53] [] 0 0 (by decide)),Z2088,Z2088⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨Z471,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z471,Z471⟩,⟨Z1497,(zp false [39,53] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨bk109.1.2.2.2.2.2,(zp false [20,39,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1748,(zp false [3,39,51] [] 0 0 (by decide)),Z1748,Z1748⟩,bk49.1.2.2.2.2.2,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 57 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1165,(R (R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1165,Z1165⟩,⟨Z1976,(zp false [9,17,63] [] 0 0 (by decide)),Z1976,Z1976⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨Z323,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z323,Z323⟩,⟨(R u92 Z1335 92),(zp false [17,63] [46] 0 1 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2199,(zp false [17,30,63] [] 0 0 (by decide)),Z2199,Z2199⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1519,(zp false [3,5,39] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.2.1.1.1,(zp false [24,53,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨(R Z906 u22 22),(R (R (R (zp true [21,31,38] [] 0 0 (by decide)) u22 22) u32 32) u96 96),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1782,(zp false [5,9,63] [] 0 0 (by decide)),Z1782,Z1782⟩,bk49.2.1.1.2.2.2,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 61 4 (by decide)),Z174,Z174⟩,⟨(R u88 Z1183 88),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1996,(zp false [9,24,63] [] 0 0 (by decide)),Z1996,Z1996⟩,(R u120 (R u88 (zu 55 1 [53,51,23] (by decide)) 88) 120)⟩,⟨⟨Z353,(zp true [7,22,62] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1371,(zp false [20,54] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1572,(zp false [3,17,39] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [29,51,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 3 4 (by decide))⟩,⟨⟨Z982,(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z982,Z982⟩,⟨Z1859,(zp false [5,29,51] [] 0 0 (by decide)),Z1859,Z1859⟩,(R (zl 51 0 [50,49,55,59,35] (by decide)) u56 56),(zb 37 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
