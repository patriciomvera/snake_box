import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846266557) (lf 57349) (lf 57349)) (node (lf 3959676955) (lf 810731499300290584) (lf 3959676955) (lf 3959676955)) (node (lf 33538661720085) (lf 1004406080526581774) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 792711602964299790) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 92369580261406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102816351084699) (lf 1004399485335765034) (lf 102816351084699) (lf 102816351084699)) (node (lf 614427) (lf 129753110380580) (lf 614427) (lf 614427))) (node (node (lf 43432789811215) (lf 3457359) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403964941) (lf 6862972516317008347180) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613893) (lf 8781289765007005958152) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 855775192826560548) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422724115) (lf 123157517459510) (lf 3422724115) (lf 3422724115)) (node (lf 131404458746027) (lf 15033909306) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388921925) (lf 7010429357724455305228) (lf 44535388921925) (lf 44535388921925)) (node (lf 909391) (lf 9002803834970951778346) (lf 909391) (lf 909391)))) (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 1288046537603203086) (lf 1008906382290108440) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 11437512784544503578662) (lf 1062972117538930708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632900) (lf 792721505279934484) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 7379454317793767399558) (lf 3506477) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112241189) (lf 864793393640194078) (lf 57727112241189) (lf 57727112241189)) (node (lf 1423171020843745308) (lf 1004400585250062384) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 9224371956932425629850) (lf 846770199171924010) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 113811198828687) (lf 3473755) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915460059277) (lf 6863008546213539004462) (lf 103915460059277) (lf 103915460059277)) (node (lf 1630279) (lf 1098966279136378888) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 882802288551657508) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840616371656237060) (lf 7600743184681767469072) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 116561923440716) (lf 3288719401) (lf 3288719401)) (node (lf 114912724033677) (lf 846753699786424332) (lf 114912724033677) (lf 114912724033677)) (node (lf 909417) (lf 8707664940288851722288) (lf 909417) (lf 909417)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954577) (lf 105563719712796) (lf 123705863954577) (lf 123705863954577)) (node (lf 12282405017) (lf 129757338665068) (lf 12282405017) (lf 12282405017)) (node (lf 581655) (lf 1098959680723779604) (lf 581655) (lf 581655))) (node (node (lf 7453250302387237781643) (lf 3506487) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104984289417) (lf 7379481348182792060968) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638307647519) (lf 1004410481660166204) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714764496) (lf 846774597218435122) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44533509398541) (lf 3178869) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026184060971) (lf 100067638165556) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877828) (lf 7010528434717234380808) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542600) (lf 1062953972912341028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268893331) (lf 7600815242275805528080) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912544936) (lf 1004417075240370184) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12322785372643846045710) (lf 8707628891700623392780) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13577299093589848621104) (lf 8707709977384637136946) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 12482723868) (lf 1368227) (lf 1368227)) (node (lf 34638710399019) (lf 127558314950692) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002143725928598) (lf 9002857866071852417044) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 112709673787531) (lf 3260741) (lf 112709673787531) (lf 112709673787531)) (node (lf 129205167055019) (lf 1008908582387138600) (lf 129205167055019) (lf 129205167055019)) (node (lf 864796144299262110) (lf 5460866824533992112136) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876163) (lf 1071961175657136190) (lf 1876163) (lf 1876163))) (node (node (lf 97316510998665) (lf 837759151089598488) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123585039) (lf 12886392886) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443769540) (lf 8560145008904202862600) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 7010609516003201613862) (lf 16040943787) (lf 16040943787))) (node (node (lf 1261056275853246472) (lf 918839886764146704) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 133603213615283) (lf 950362884863918092) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523156041) (lf 8707709956493916209164) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547829) (lf 8781713136357328388164) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 90119) (lf 15906611389) (lf 90119) (lf 90119)) (node (lf 12550627475) (lf 1008893188150378520) (lf 12550627475) (lf 12550627475)) (node (lf 11363464594523139899412) (lf 1062972117136277518) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1008921229322191048) (lf 6936741461720796839950) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 110510650499207) (lf 3162407) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005338443943) (lf 6862963501421172195358) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224227824150620029082) (lf 950363986388828202) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810635) (lf 792724804620124198) (lf 1810635) (lf 1810635))) (node (node (lf 81605370723245044522893318) (lf 3424597) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538393350157) (lf 98967589650476) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115941660810297348) (lf 8559955857719852957704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 792726996127137828) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 1572899) (lf 12013723795) (lf 12013723795)) (node (lf 131403384938639) (lf 123159530963028) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 765699906978791436) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411798191) (lf 7010609518202224869418) (lf 131407411798191) (lf 131407411798191)))) (node (node (node (lf 1335435) (lf 3260675) (lf 1335435) (lf 1335435)) (node (lf 10551816850382935736334) (lf 1008908581313396760) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12282388647) (lf 122606687879206) (lf 12282388647) (lf 12282388647)) (node (lf 134704738771093) (lf 936836693356052500) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 2885787659) (lf 3211569) (lf 2885787659) (lf 2885787659)) (node (lf 26940786647049) (lf 954868684722700318) (lf 26940786647049) (lf 26940786647049)) (node (lf 12685107381) (lf 1004407182319927344) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 1044928582776586282) (lf 6241755165) (lf 6241755165))) (node (node (lf 7600842271574581174410) (lf 3514795) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 130304812916909) (lf 864793394713935918) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512007) (lf 846751500763168776) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 1071953475719790628) (lf 16577798375) (lf 16577798375))) (node (node (lf 810731505810817156) (lf 756683904920027152) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3288702993) (lf 15034122324) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 1044912086343516172) (lf 121509793800333) (lf 121509793800333)) (node (lf 909361) (lf 8707709976285125509168) (lf 909361) (lf 909361)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 900812289282998300) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953493673) (lf 134155385176180) (lf 12953493673) (lf 12953493673)) (node (lf 1827033) (lf 8707628896098669903892) (lf 1827033) (lf 1827033))) (node (node (lf 42333143932939) (lf 3440955) (lf 42333143932939) (lf 42333143932939)) (node (lf 32438747504683) (lf 95668786282536) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691405495) (lf 1071972722408276028) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976446263456) (lf 1062947379332612146) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10035389090457605750792) (lf 3449251) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34637904994319) (lf 123158188687412) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595147973) (lf 6936768480020026228744) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541313192) (lf 1071984262045827108) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10671546515) (lf 864785696119160848) (lf 10671546515) (lf 10671546515)) (node (lf 864788446778294416) (lf 1004380791624548364) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858300559) (lf 6936768482219049484300) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846348531) (lf 8560145037491505184828) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 10134610055) (lf 3440925) (lf 10134610055) (lf 10134610055)) (node (lf 24741763391493) (lf 13690830876) (lf 24741763391493) (lf 24741763391493)) (node (lf 94905178124558541550600218) (lf 134155384815652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 8560226080294565445652) (lf 5973286937) (lf 5973286937))) (node (node (lf 112711552868493) (lf 3408201) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 12886278184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115691421873) (lf 7674476113383164837896) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892547) (lf 1098986071956291652) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559501) (lf 102265520603164) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524510351) (lf 1008919578443104310) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769480) (lf 8707800026287440527368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 8781496947082539794470) (lf 1941613) (lf 1941613))) (node (node (lf 10268893321) (lf 7822320286348798918672) (lf 10268893321) (lf 10268893321)) (node (lf 6863008549520194945170) (lf 1004410478438940684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523123217) (lf 8781713105571002810380) (lf 44535523123217) (lf 44535523123217)) (lf 16577880247)))) (node (node (node (node (lf 548883) (lf 137454792966332) (lf 548883) (lf 548883)) (node (lf 33537050976269) (lf 1008898685708599320) (lf 33537050976269) (lf 33537050976269)) (node (lf 16443154611) (lf 122606285127700) (lf 16443154611) (lf 16443154611)) (node (lf 1008921229187940496) (lf 7674692289463813898254) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 92919001391241) (lf 3326247) (lf 92919001391241) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 864786796570329118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548349) (lf 1004417077522071594) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 882796797167697958) (lf 2056415) (lf 2056415))) (node (node (lf 96216999387271) (lf 3359063) (lf 96216999387271) (lf 96216999387271)) (node (lf 59927477723173) (lf 109962706092076) (lf 59927477723173) (lf 59927477723173)) (node (lf 117111478853765) (lf 792721504474628104) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 936842186350477348) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 13423370312) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 1008918480139419720) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 936836692819181580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1076488969238724782) (lf 8781496949281563050026) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 7822320290746845429784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292311) (lf 122607358967856) (lf 12819292311) (lf 12819292311)) (node (lf 8117540287063797563540) (lf 1098966279941685268) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 10403029131) (lf 3227955) (lf 10403029131) (lf 10403029131)) (node (lf 11879653543) (lf 112160789856286) (lf 11879653543) (lf 11879653543)) (node (lf 12953559213) (lf 1062972119417978928) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 801737501433020464) (lf 14832804045) (lf 14832804045))) (node (node (lf 9346855575561) (lf 3309923) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062952877965025450) (lf 109962840309806) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8486430125394151096454) (lf 1071931485487136776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 1098976173398310948) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087049461892) (lf 9663905808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751783085) (lf 122604673597448) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 6494001588452941152268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726385) (lf 8707718983484380266544) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 13221601413) (lf 13221601413)) (node (lf 1008911880453079192) (lf 954857684640038940) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 864791196094234776) (lf 116010288283684) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1728711) (lf 8560081965106489327636) (lf 1728711) (lf 1728711))) (node (node (lf 42333143965709) (lf 3178813) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884532266470469812234) (lf 1008905283852206120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115691372703) (lf 1062972120357503038) (lf 106115691372703) (lf 106115691372703)) (node (lf 827459) (lf 936852087324147772) (lf 827459) (lf 827459))) (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (node (lf 25841409253391) (lf 112162266251316) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 8707655911099364409352) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 6936741474914936373286) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159239) (lf 95667175669776) (lf 12282159239) (lf 12282159239)) (node (lf 32439284424723) (lf 122606285062156) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717199) (lf 8560081960708442816524) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 8707746011679214305340) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 13356032135) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 6420223629252828135454) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399648923) (lf 1004406082137194534) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272265) (lf 93469226123300) (lf 15101272265) (lf 15101272265))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538393350187) (lf 1008918477991936040) (lf 33538393350187) (lf 33538393350187)) (node (lf 12953559217) (lf 720654014831771656) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 1062977066146562152) (lf 1925283) (lf 1925283))) (node (node (lf 114910844690577) (lf 13087522846) (lf 114910844690577) (lf 114910844690577)) (node (lf 131403519221927) (lf 900825491073204282) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893214411) (lf 8781695088973470040072) (lf 13893214411) (lf 13893214411)) (node (lf 15906726061) (lf 8707908129171172032550) (lf 15906726061) (lf 15906726061))) (node (node (lf 14563877013) (lf 1008918476381323280) (lf 14563877013) (lf 14563877013)) (node (lf 8929061901273685835922) (lf 1099000914021089292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436448785) (lf 765699907113009166) (lf 5436448785) (lf 5436448785)) (lf 1007675)))) (node (node (node (node (lf 1204357) (lf 909375) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606860) (lf 1008901984243531800) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16443154581) (lf 950352989795991572) (lf 16443154581) (lf 16443154581)) (node (lf 1990867) (lf 8781587005880947834894) (lf 1990867) (lf 1990867))) (node (node (lf 6198790635083801870468) (lf 3260715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 864791194616905758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 33538661785629) (lf 1062972119015325738) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728667) (lf 1071947981517602854) (lf 1728667) (lf 1728667))) (node (node (lf 96217938911371) (lf 3490135) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307602444) (lf 15033794604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7822338331541218279556) (lf 936836692550746120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1098971775351734308) (lf 16443547845) (lf 16443547845))) (node (node (lf 83417800140907063963435012) (lf 1835171) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 1098966279404814348) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976937) (lf 8781713122063677227050) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015642841255) (lf 122608298491966) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 846758097832935444) (lf 974937) (lf 974937))) (node (node (lf 11476787339) (lf 3506485) (lf 11476787339) (lf 11476787339)) (node (lf 15637749927) (lf 94569274638376) (lf 15637749927) (lf 15637749927)) (node (lf 34638576148511) (lf 1004407182454145074) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 1044931881311469616) (lf 1827023) (lf 1827023))) (node (node (lf 44531361898505) (lf 3342701) (lf 44531361898505) (lf 44531361898505)) (node (lf 1433647) (lf 1008919577906233390) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 8560036922513145774088) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1062952873400696868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691192343) (lf 6420223621556246741008) (lf 3691192343) (lf 3691192343)) (node (lf 106114751766697) (lf 1004399483054063624) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898083468) (lf 6936741460621285212172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860241) (lf 8707908134668730171440) (lf 860241) (lf 860241)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1006706695) (lf 1006706695)) (node (lf 303139) (lf 900818886352863260) (lf 303139) (lf 303139)) (node (lf 105565331456152) (lf 116011093688356) (lf 105565331456152) (lf 105565331456152)) (node (lf 1826967) (lf 7010564470111323176980) (lf 1826967) (lf 1826967))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 100066832859176) (lf 129204361732267) (lf 129204361732267)) (node (lf 105015911243935) (lf 1062977070374420584) (lf 105015911243935) (lf 105015911243935)) (node (lf 106994141370981130044981282) (lf 1098981673909780540) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97317584773263) (lf 3506559) (lf 97317584773263) (lf 97317584773263)) (node (lf 61026049810447) (lf 864793395250806838) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668971721) (lf 8560136001704948105224) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 7674638259462424887334) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573011789929414664) (lf 1008906381753237520) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 92487031301390908245950482) (lf 950352989259120652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297806) (lf 6936777489418304241676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724904574675183108148) (lf 8707908141265799938108) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 22541666230281) (lf 22541666230281)) (node (lf 88255274414894044026257412) (lf 7379454321087469649950) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911276715) (lf 1062972118746890278) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 104464342564900) (lf 761931) (lf 761931))) (node (node (lf 1171471) (lf 3539277) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 116559507521576) (lf 24741897609229) (lf 24741897609229)) (node (lf 565315) (lf 6493893499862860808200) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1099009161700474990) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674638256168252850316) (lf 12080021539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015105904807) (lf 109963645616186) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197963) (lf 720657313635139596) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 7010555475006696325162) (lf 15906480301) (lf 15906480301))) (node (node (lf 7969714099905612644488) (lf 116557896908816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 64325524299827) (lf 950352989393338382) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858316945) (lf 855771899660582926) (lf 114912858316945) (lf 114912858316945)) (lf 16846315707))))) (node (node (node (node (node (lf 90117) (lf 16443613405) (lf 90117) (lf 90117)) (node (lf 10671579283) (lf 819738698689249304) (lf 10671579283) (lf 10671579283)) (node (lf 64325524299813) (lf 1004407180038225934) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912724066449) (lf 846754799298052110) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 79791760605864921497911300) (lf 3260709) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 6420241643651337650206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138001260109995) (lf 950357389318963242) (lf 138001260109995) (lf 138001260109995)) (node (lf 12765696388744587329562) (lf 130852622024740) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 43433863553039) (lf 3539279) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538393350181) (lf 7527055302971760164908) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734412161093) (lf 720657313366704136) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 936839987327189028) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 107215270133818) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971407) (lf 13423345736) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 7231790286609372577804) (lf 59928551710789) (lf 59928551710789)) (node (lf 909359) (lf 6936777505910978658346) (lf 909359) (lf 909359)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1288063580369010710) (lf 100065759117336) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 11437512784544503578646) (lf 14161281060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762089264516544363790356) (lf 801728704534691860) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 7379454317793767399556) (lf 3522861) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786663433) (lf 7822257243650597011486) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557187757) (lf 950362887279837232) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810525) (lf 855777398426681386) (lf 1810525) (lf 1810525))) (node (node (lf 6420178585566483398790) (lf 3490139) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884139) (lf 864791195690647598) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302198343) (lf 747672307484622856) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 936845484885409828) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235091) (lf 7822104113566684741648) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719377) (lf 15034056780) (lf 3288719377) (lf 3288719377)) (node (lf 130306960662733) (lf 855760899175383052) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449944145) (lf 7010609521500759752752) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 10603446300) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953510057) (lf 130852622024787) (lf 12953510057) (lf 12953510057)) (node (lf 974871) (lf 6494001592850987663380) (lf 974871) (lf 974871))) (node (node (lf 1155085) (lf 3522871) (lf 1155085) (lf 1155085)) (node (lf 15637749897) (lf 7600842277067709333544) (lf 15637749897) (lf 15637749897)) (node (lf 4228309039) (lf 1044951124644003900) (lf 4228309039) (lf 4228309039)) (node (lf 8302034753247350751392) (lf 855781796473192498) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 44533509398537) (lf 3277173) (lf 44533509398537) (lf 44533509398537)) (node (lf 34637904994343) (lf 864793395116589108) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135164195684672269221896) (lf 7674611221371986198536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541542568) (lf 1044949469739221028) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10671562903) (lf 7822176171160722800656) (lf 10671562903) (lf 10671562903)) (node (lf 797232803100295312) (lf 1044957718224109576) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12322920481182758551566) (lf 8781415867995595816972) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1990771) (lf 9002857882564526833714) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 10134560903) (lf 10134560903)) (node (lf 1400995) (lf 15033958428) (lf 1400995) (lf 1400995)) (node (lf 33539064487979) (lf 129757338239012) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 8781505944386189901844) (lf 1777753) (lf 1777753))) (node (node (lf 112711552835723) (lf 3293509) (lf 112711552835723) (lf 112711552835723)) (node (lf 6862972516324592599178) (lf 102265856147496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 864796144030826654) (lf 720652915320127496) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876131) (lf 1098982773421408318) (lf 1876131) (lf 1876131))) (node (node (lf 114908697043081) (lf 10200834072) (lf 114908697043081) (lf 114908697043081)) (node (lf 91277957943850287122169870) (lf 109963377180726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7969930299079227113608) (lf 8781505937789120135176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 7674692302657953431590) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122774184073) (lf 12886081552) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816619585683) (lf 1004406080392364044) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465229) (lf 8781496932788888633356) (lf 5436465229) (lf 5436465229)) (node (lf 16443416757) (lf 8781713156148537688168) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 155655) (lf 137455329968348) (lf 155655) (lf 155655)) (node (lf 12550627467) (lf 86871619387416) (lf 12550627467) (lf 12550627467)) (node (lf 11363716799950764785684) (lf 1071979316391034894) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 941365585509941392) (lf 6936768483318561112078) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 110511187370119) (lf 3211559) (lf 110511187370119) (lf 110511187370119)) (node (lf 100616656707719) (lf 94568603549726) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224227824150619963546) (lf 1004407181917274154) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056413) (lf 801732003874881574) (lf 2056413) (lf 2056413))) (node (node (lf 87420906365067) (lf 3473749) (lf 87420906365067) (lf 87420906365067)) (node (lf 59927477755949) (lf 100067101294636) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681115943859833552900) (lf 87970057322504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 801734195516096548) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013756563) (lf 1573027) (lf 12013756563) (lf 12013756563)) (node (lf 131404458745999) (lf 14228652116) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 792721504743063564) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407143362735) (lf 7674692304856976687146) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 1597579) (lf 3293443) (lf 1597579) (lf 1597579)) (node (lf 88521357615247) (lf 102264782405656) (lf 88521357615247) (lf 88521357615247)) (node (lf 12282388631) (lf 116009886548010) (lf 12282388631) (lf 12282388631)) (node (lf 121510330671253) (lf 1044923084413141012) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 5033271307) (lf 3244337) (lf 5033271307) (lf 5033271307)) (node (lf 57727649128485) (lf 123158188507166) (lf 57727649128485) (lf 57727649128485)) (node (lf 12685107373) (lf 950367285326413872) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 1062942981286101034) (lf 15101305045) (lf 15101305045))) (node (node (lf 7600842271574581174406) (lf 3162467) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130304007577741) (lf 102266258800686) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503843527) (lf 936823494652755976) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1098975073886666788) (lf 15638257863) (lf 15638257863))) (node (node (lf 954846693886673028) (lf 810727101253779472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3288670225) (lf 630578720192692232) (lf 3288670225) (lf 3288670225)) (node (lf 130305886822541) (lf 1062926485121433612) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449747505) (lf 8781496952580097933360) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 10000343173) (lf 3440913) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 918826688060915740) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953493657) (lf 122606686879780) (lf 12953493657) (lf 12953493657)) (node (lf 1777863) (lf 9002776801278559600660) (lf 1777863) (lf 1777863))) (node (node (lf 42334217674763) (lf 3473723) (lf 42334217674763) (lf 42334217674763)) (node (lf 90067113590792198824411146) (lf 6862999535715749363752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691405487) (lf 1071979319478042684) (lf 106115691405487) (lf 106115691405487)) (node (lf 843877) (lf 1071954578587369522) (lf 843877) (lf 843877))) (node (node (lf 10035389090457605734408) (lf 3187075) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 61027123601455) (lf 12886376500) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035271) (lf 7010555456314998652936) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108407095464) (lf 1071986461069115428) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 950340894631034892) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 7010555458514021908492) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880243) (lf 8707718990081450033212) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 11208351879) (lf 11208351879)) (node (lf 55528357437477) (lf 13825064988) (lf 55528357437477) (lf 55528357437477)) (node (lf 105016045559987) (lf 950352991003951142) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272277) (lf 8781587009179482718228) (lf 15101272277) (lf 15101272277))) (node (node (lf 112711552835717) (lf 3424585) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 7822320299542938452008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12953575601) (lf 8559919828922833928200) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 1062963872007028816) (lf 1892515) (lf 1892515))) (node (node (lf 97317584773257) (lf 15033720860) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403519221931) (lf 113261912113206) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443753096) (lf 8781587002582412951560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315497005) (lf 8781505954281794551846) (lf 7315497005) (lf 7315497005))) (node (node (lf 88520954912905) (lf 1008916277358034960) (lf 88520954912905) (lf 88520954912905)) (node (lf 8929061901273753084066) (lf 1044957718492545036) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465169) (lf 720657313769357326) (lf 5436465169) (lf 5436465169)) (lf 16577781943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1126034063100707004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478020865789331144716) (lf 92369177608216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 134702322573461) (lf 116008409137172) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 8560136005003482988558) (lf 696403) (lf 696403))) (node (node (lf 110511187435657) (lf 3162411) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707362447522) (lf 95668115193886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 33539064504365) (lf 1044951123436044330) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826971) (lf 936839992696242214) (lf 1826971) (lf 1826971))) (node (node (lf 96217938927759) (lf 3408215) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 112161729380396) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 801728703729385480) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1044928579017981988) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190542357) (lf 13691805772) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651726) (lf 112163608428616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 1044923083876270092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344681134) (lf 8707718980185845383210) (lf 131407344681134) (lf 131407344681134)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16577454263) (lf 116010423418930) (lf 16577454263) (lf 16577454263)) (node (lf 9003002018649834406036) (lf 765693303332306964) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 11476770955) (lf 3277107) (lf 11476770955) (lf 11476770955)) (node (lf 97318121824393) (lf 113260301500446) (lf 97318121824393) (lf 97318121824393)) (node (lf 12685058221) (lf 1071979318672736304) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 846773497706807344) (lf 1810645) (lf 1810645))) (node (node (lf 26939175854093) (lf 3342691) (lf 26939175854093) (lf 26939175854093)) (node (lf 1062946280693907596) (lf 1008918478394589230) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1646665) (lf 6494001586253917896712) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 855787287454646308) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087250813060) (lf 6198817656675055681552) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97318524526737) (lf 1004393985495842824) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707800064226900869260) (lf 6936723446222775697420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893009) (lf 8781505959779352690736) (lf 893009) (lf 893009)))) (node (node (node (lf 13221666949) (lf 3227925) (lf 13221666949) (lf 13221666949)) (node (lf 1008911880453079184) (lf 11543085084) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105565331554472) (lf 122607358050340) (lf 105565331554472) (lf 105565331554472)) (node (lf 1728663) (lf 8707655917696434176020) (lf 1728663) (lf 1728663))) (node (node (lf 42334217707533) (lf 3244349) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532267569981440010) (lf 98967321215016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115691307167) (lf 1071979319612260414) (lf 106115691307167) (lf 106115691307167)) (node (lf 876647) (lf 1044938478381236284) (lf 876647) (lf 876647))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049810471) (lf 113261777895476) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 7674647250169005228040) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960523) (lf 6567833615037838524454) (lf 7449960523) (lf 7449960523))) (node (node (lf 6715326495144419672198) (lf 1008905282241593360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 63225878470707) (lf 116007872266252) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532684431) (lf 8707655913298387664908) (lf 131405532684431) (lf 131405532684431)) (node (lf 64329148440629) (lf 8560226102284798001212) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 6641584558137745408030) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 138001394393267) (lf 1004407181648838694) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272217) (lf 96767761055780) (lf 15101272217) (lf 15101272217))) (node (node (lf 918828891648401546) (lf 3391821) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131661) (lf 112161460944936) (lf 26941055131661) (lf 26941055131661)) (node (lf 12953559201) (lf 639585916293333000) (lf 12953559201) (lf 12953559201)) (node (lf 1990851) (lf 1071984265401319528) (lf 1990851) (lf 1990851))) (node (node (lf 6493974569610265067656) (lf 837761900606865448) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015240155279) (lf 954868686601748538) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772262603) (lf 8781713103371979554824) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 8781695105466144456742) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10805780617) (lf 112159850332176) (lf 10805780617) (lf 10805780617)) (node (lf 1482805) (lf 122606285078542) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 792721504877281294) (lf 5436416017) (lf 5436416017)) (lf 2056435)))) (node (node (node (node (lf 1335429) (lf 1720442135784570942) (lf 1335429) (lf 1335429)) (node (lf 85837127663780156267462668) (lf 95667712540696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1098981675319574676) (lf 1004399483859370004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728659) (lf 87970862628884) (lf 1728659) (lf 1728659))) (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 7527091324072197799966) (lf 1384489) (lf 1384489)) (node (lf 11658617006051033448476) (lf 1071972721200316458) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 2056395) (lf 1098969579281874982) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955787) (lf 3539287) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915728511147) (lf 7822230230848925761582) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412634141899923931268) (lf 1044923083607834632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008067021611204) (lf 801737494051029028) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 83418980732527781374738436) (lf 1835203) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941189365801) (lf 15034024008) (lf 26941189365801) (lf 26941189365801)) (node (lf 112713566560397) (lf 765688905285795852) (lf 112713566560397) (lf 112713566560397)) (node (lf 909421) (lf 6936777509209513541680) (lf 909421) (lf 909421)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 15033630744) (lf 106113677910169) (lf 106113677910169)) (node (lf 9076653868811560468630) (lf 122609506451536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 855765297221894164) (lf 729111) (lf 729111))) (node (node (lf 13624270987) (lf 3359031) (lf 13624270987) (lf 13624270987)) (node (lf 128104447402121) (lf 6641611585233067819048) (lf 128104447402121) (lf 128104447402121)) (node (lf 4228341815) (lf 1062972119552196658) (lf 4228341815) (lf 4228341815)) (node (lf 1826975) (lf 1062946279820984368) (lf 1826975) (lf 1826975))) (node (node (lf 44533509398543) (lf 3285391) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189349415) (lf 113261375242286) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 8707610875103090622472) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 1071960072789655588) (lf 7047028777) (lf 7047028777))) (node (node (lf 3691175955) (lf 6862945479326081286160) (lf 3691175955) (lf 3691175955)) (node (lf 97318390276241) (lf 1004406080123928584) (lf 97318390276241) (lf 97318390276241)) (node (lf 1695823) (lf 7010528436916257636364) (lf 1695823) (lf 1695823)) (node (lf 860209) (lf 8781695110963702595632) (lf 860209) (lf 860209)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 12080021532) (lf 319523) (lf 319523)) (node (lf 105565197238424) (lf 122608163455012) (lf 105565197238424) (lf 105565197238424)) (node (lf 2023623) (lf 9002812830075578630164) (lf 2023623) (lf 2023623))) (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102815948431499) (lf 864793394311282728) (lf 102815948431499) (lf 102815948431499)) (node (lf 105015642808479) (lf 1071984269629177960) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892581) (lf 882809991307231294) (lf 1892581) (lf 1892581))) (node (node (lf 114909770817679) (lf 3539327) (lf 114909770817679) (lf 114909770817679)) (node (lf 34637770711055) (lf 1008908583326662710) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013001) (lf 8707709954294892953608) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 8560081975002093977638) (lf 15906726059) (lf 15906726059))) (node (node (lf 1261056275853262868) (lf 100065222246416) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 92487031319405306755432466) (lf 1004396184787566604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125265038) (lf 7010609501709550452748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662549) (lf 8781695117560772362300) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724216359) (lf 7527028273677414498334) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911276699) (lf 1071979318001647654) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 107762877497380) (lf 1007709) (lf 1007709))) (node (node (lf 17043571204107) (lf 3359055) (lf 17043571204107) (lf 17043571204107)) (node (lf 59926403964965) (lf 15033761832) (lf 59926403964965) (lf 59926403964965)) (node (lf 1614019) (lf 6936615357632695353352) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 765703198936973348) (lf 1876069) (lf 1876069))) (node (node (lf 7674638256168252850312) (lf 12080930868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 96218744414351) (lf 112162668904506) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 666609713080860684) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 7674638261661448142890) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 15033565200) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 1004396184921784334) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573321) (lf 1062937482520002574) (lf 123709085573321) (lf 123709085573321)) (lf 16846250171))))) (node (node (node (node (node (lf 155653) (lf 16443613373) (lf 155653) (lf 155653)) (node (lf 10671579275) (lf 10200776728) (lf 10671579275) (lf 10671579275)) (node (lf 64325524299797) (lf 1004417075643023374) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085556881) (lf 855761998687010830) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 6641602572536254922782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7010609527555859234970) (lf 950362886877184042) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827037) (lf 134151156957220) (lf 1827037) (lf 1827037))) (node (node (lf 43433863667727) (lf 3375445) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941055082509) (lf 7600842279266732589100) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734143692805) (lf 6936642379230459625480) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 1044926379994693668) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 123157785894970) (lf 10403094675) (lf 10403094675)) (node (lf 105015105872015) (lf 13691781196) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 87970325757964) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 7010564482205951082538) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1597575) (lf 3227907) (lf 1597575) (lf 1597575)) (node (lf 1288063580369010702) (lf 864793393237540888) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11437512784544503480342) (lf 14966587428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632852) (lf 846764700808478740) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1138699) (lf 3457327) (lf 1138699) (lf 1138699)) (node (lf 57727649128487) (lf 1008908581716049950) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953559227) (lf 1004406082808283184) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 882798996190953514) (lf 6241820749) (lf 6241820749))) (node (node (lf 7600770206283894702214) (lf 3539291) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130303739125901) (lf 1008906383766503470) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893181639) (lf 765686706262540296) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 1044931877552914468) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 1008889889078575120) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941055115281) (lf 116562057658446) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306155323533) (lf 882782497342259212) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944113) (lf 7674692308155511570480) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 783718697226534940) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953510041) (lf 130856850292846) (lf 12953510041) (lf 12953510041)) (node (lf 12618104419557378146326) (lf 6494019607249497178132) (lf 12618104419557378146326) (lf 12618104419557378146326))) (node (node (lf 15944059559947) (lf 3359035) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044931881915957384) (lf 7822203205952626606120) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4228309023) (lf 1044957721713770556) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764448) (lf 882803394237464626) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10035389073414974177288) (lf 3309941) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941189316623) (lf 102266661453876) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 8707628889501600137224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 1062963868517138468) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268893319) (lf 1008898685171728400) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544912) (lf 1062972116733624328) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12322920481182758518798) (lf 9002776796880513089548) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7852679219) (lf 8707718984583891894322) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 1572892) (lf 1466531) (lf 1466531)) (node (lf 34638576115755) (lf 130856849883172) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 9002866873271107174420) (lf 5973385289) (lf 5973385289))) (node (node (lf 95117487743109) (lf 3342661) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913991695816810658) (lf 927847087629516840) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 860289795624386718) (lf 6493884492663606050824) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925351) (lf 1062957274937262148) (lf 1925351) (lf 1925351))) (node (node (lf 97317584773261) (lf 10201096216) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524510375) (lf 1008918478931460150) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 7674728314962298044424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 8560136018197622521894) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893333) (lf 7527172381168909221904) (lf 10268893333) (lf 10268893333)) (node (lf 133603213631667) (lf 950363984375562252) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523155985) (lf 9002857861673805905932) (lf 44535523155985) (lf 44535523155985)) (lf 1103514964915290292)))) (node (node (node (node (lf 155659) (lf 137455329968316) (lf 155659) (lf 155659)) (node (lf 837756402512576650) (lf 6420223625954293252120) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685058227) (lf 87970863013908) (lf 12685058227) (lf 12685058227)) (node (lf 1008921229322190992) (lf 7010555459613533536270) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 84122371432581) (lf 3227943) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875364007) (lf 6715398556030482104350) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224218816401005428890) (lf 950367284923760682) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810587) (lf 846768000148668454) (lf 1810587) (lf 1810587))) (node (node (lf 96216999387275) (lf 3490133) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926672416781) (lf 102266124582956) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747322053) (lf 747685508200841224) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 846770192460890148) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 1572931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010555477762724118670) (lf 1835200) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 846764700271607820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877774) (lf 8560136020396645777450) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 88521357582479) (lf 12886147096) (lf 88521357582479) (lf 88521357582479)) (node (lf 16577388723) (lf 122606956314666) (lf 16577388723) (lf 16577388723)) (node (lf 134704470204565) (lf 1062937482922655764) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 2885804043) (lf 3162419) (lf 2885804043) (lf 2885804043)) (node (lf 57727112224777) (lf 12886196254) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557138605) (lf 1004410480854859824) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305037) (lf 1071950180540858410) (lf 15101305037) (lf 15101305037))) (node (node (lf 7600842271574514024582) (lf 3195235) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130304812884109) (lf 123158188638254) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893165191) (lf 1044909887320260616) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 846774590507466788) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087250813074) (lf 918813493921284112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11215841098488869093392) (lf 1004379691844468744) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130306960629901) (lf 1071933684510392332) (lf 130306960629901) (lf 130306960629901)) (node (lf 893033) (lf 9002857881465015205936) (lf 893033) (lf 893033)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 13221568645) (lf 13221568645)) (node (lf 864779649745617040) (lf 927833887449874460) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12148088985) (lf 116009885581348) (lf 12148088985) (lf 12148088985)) (node (lf 2023641) (lf 6936768486617095995412) (lf 2023641) (lf 2023641))) (node (node (lf 15944059559941) (lf 3506491) (lf 15944059559941) (lf 15944059559941)) (node (lf 90068884532267570048622626) (lf 864790095776350248) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691405471) (lf 1099000917242314812) (lf 106115691405471) (lf 106115691405471)) (node (lf 876645) (lf 1098976176351641650) (lf 876645) (lf 876645))) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026184060943) (lf 1008916279773954100) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 7674638242969750470664) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 6494019617145101828134) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 7600842263873569800208) (lf 10671546503) (lf 10671546503)) (node (lf 32439284441139) (lf 1004384090159480844) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 7231916387398939181068) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 8781505966376422457404) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 13355835527) (lf 13355835527)) (node (lf 55528894308389) (lf 14227767324) (lf 55528894308389) (lf 55528894308389)) (node (lf 105016045559979) (lf 1004396186532397094) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368585) (lf 8781713109969049321492) (lf 14564368585) (lf 14564368585))) (node (node (lf 774698310208405636) (lf 3457353) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 1008916278968647720) (lf 1417261) (lf 1417261)) (node (lf 12953575585) (lf 8707493781512778776584) (lf 12953575585) (lf 12953575585)) (node (lf 1990891) (lf 1071971071261786192) (lf 1990891) (lf 1990891))) (node (node (lf 114909770817673) (lf 1597468) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015240155303) (lf 116560447045686) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 9002947931467330224136) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 9002866883166711824422) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10805780629) (lf 109960827043856) (lf 10805780629) (lf 10805780629)) (node (lf 8929043885775664726162) (lf 1062972117002059788) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 87970459975694) (lf 5436448841) (lf 5436448841)) (lf 135805928259766)))) (node (node (node (node (lf 1106053) (lf 134156258083004) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 1008900884731887640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058197) (lf 122605478903828) (lf 12685058197) (lf 12685058197)) (node (lf 1745107) (lf 8707709957593427836942) (lf 1745107) (lf 1745107))) (node (node (lf 110512261177481) (lf 3195179) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 98966650126366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 33539064504349) (lf 1044957720505810986) (lf 33539064504349) (lf 33539064504349)) (node (lf 1728715) (lf 1044926383753330726) (lf 1728715) (lf 1728715))) (node (node (lf 113810124972175) (lf 3424599) (lf 113810124972175) (lf 113810124972175)) (node (lf 59927477723149) (lf 113261241024556) (lf 59927477723149) (lf 59927477723149)) (node (lf 125908377182341) (lf 846764700003172360) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 1062942977795899428) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801155093) (lf 13826023502) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 1008919579651063880) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 1062937482385784844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407076245678) (lf 8707800044979138199594) (lf 131407076245678) (lf 131407076245678)))) (node (node (node (lf 872488965) (lf 3293449) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104910) (lf 112160387203096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12282290327) (lf 122607493185586) (lf 12282290327) (lf 12282290327)) (node (lf 9003002017000365523092) (lf 792714901499183124) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13624254603) (lf 3309875) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289447) (lf 116558836432926) (lf 128104984289447) (lf 128104984289447)) (node (lf 864795044787683500) (lf 1099000916437008432) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1810637) (lf 855780696961564720) (lf 1810637) (lf 1810637))) (node (node (lf 44531361898509) (lf 3178861) (lf 44531361898509) (lf 44531361898509)) (node (lf 1062952877763674252) (lf 112161863598126) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 40136939708425) (lf 6936723444023752441864) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 936852081955274788) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 6715326490739862650896) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 950352988990685192) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707854109071898132620) (lf 6494019602851450667020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 892977) (lf 9002866888664269963312) (lf 892977) (lf 892977)))) (node (node (node (lf 882786900221427845) (lf 3277077) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8265006124671624741008) (lf 123156979630108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105565331554456) (lf 116010422517796) (lf 105565331554456) (lf 105565331554456)) (node (lf 1827015) (lf 9002803822876323872788) (lf 1827015) (lf 1827015))) (node (node (lf 42334217805837) (lf 3277117) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 6863008542915004121128) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911309487) (lf 1062972120760156228) (lf 105015911309487) (lf 105015911309487)) (node (lf 942183) (lf 1062952876890751036) (lf 942183) (lf 942183))) (node (node (lf 88520417992841) (lf 3408255) (lf 88520417992841) (lf 88520417992841)) (node (lf 34637770743823) (lf 116560312827956) (lf 34637770743823) (lf 34637770743823)) (node (lf 119310502109321) (lf 7010609499510527197192) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 6936768496512700645414) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 98965710602256) (lf 1253401) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 122604942032908) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297862) (lf 8781442889593360089100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 64328208916533) (lf 8707800054874742849596) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1122313) (lf 3440927) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 6715371534432717832222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399583387) (lf 1004417077253636134) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 97867272699940) (lf 14564270233) (lf 14564270233))) (node (node (lf 918828891447050372) (lf 3440973) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416811) (lf 1008919577503580200) (lf 59926672416811) (lf 59926672416811)) (node (lf 12953460897) (lf 6124958618387998687240) (lf 12953460897) (lf 12953460897)) (node (lf 1990819) (lf 1071986464424575084) (lf 1990819) (lf 1990819))) (node (node (lf 7674566190327676371080) (lf 123156577935400) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 131404458762415) (lf 123158188736570) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 720654015100207116) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 6567833617236861780010) (lf 15906676941) (lf 15906676941))) (node (node (lf 119307817394313) (lf 1008919575892967440) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661834789) (lf 122605076250638) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858317001) (lf 801728704132038670) (lf 114912858317001) (lf 114912858317001)) (lf 2056427)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 10478164998020038557708) (lf 6862999526919656341528) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1499191) (lf 1004406080929234964) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 747685509006147604) (lf 1744981) (lf 1744981))) (node (node (lf 7379454313395251101828) (lf 3326251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 1008906382692761630) (lf 26940786663461) (lf 26940786663461)) (node (lf 1423171021246464044) (lf 1071979318270083114) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1663131) (lf 792727003643379754) (lf 1663131) (lf 1663131))) (node (node (lf 96217938911367) (lf 3359067) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390292621) (lf 1008905284254859310) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 1062937482117349384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 846773490995822628) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840614172431630340) (lf 6198790635077291409424) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288719405) (lf 1008919579919499340) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871693) (lf 792710503452672012) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976913) (lf 7010564485504485965872) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954585) (lf 756691601501437980) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953510069) (lf 127558315409512) (lf 12953510069) (lf 12953510069)) (node (lf 680007) (lf 882786895388770324) (lf 680007) (lf 680007))) (node (node (lf 11476885643) (lf 3408183) (lf 11476885643) (lf 11476885643)) (node (lf 11879653513) (lf 6715398561528040243240) (lf 11879653513) (lf 11879653513)) (node (lf 4228341807) (lf 1099000916571226162) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961617) (lf 1071953479075741744) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 26939175837705) (lf 3457393) (lf 26939175837705) (lf 26939175837705)) (node (lf 34637904994347) (lf 116559910174766) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259970569) (lf 8781397851398063046664) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 1098981670956531748) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3691241495) (lf 864783497095872528) (lf 3691241495) (lf 3691241495)) (node (lf 106114751766673) (lf 1004407179635572744) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028331806735) (lf 7674611223571009454092) (lf 61028331806735) (lf 61028331806735)) (node (lf 7047094321) (lf 8781713125362212110384) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 2617368583) (lf 2617368583)) (node (lf 352291) (lf 12214255644) (lf 352291) (lf 352291)) (node (lf 1531963) (lf 122608297689124) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 7010609506107596963860) (lf 1630359) (lf 1630359))) (node (node (lf 81000834017453136398098436) (lf 3195205) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129205167038635) (lf 7379535391378320605224) (lf 129205167038635) (lf 129205167038635)) (node (lf 7084410014100092207262) (lf 1071986468652433516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1925349) (lf 1044939577892864062) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559503) (lf 837759150552727568) (lf 114910844559503) (lf 114910844559503)) (node (lf 61027123585063) (lf 102266795671606) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 8781496930589865377800) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 6936777503711955402790) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573011789929414664) (lf 1008908580776525840) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816619602099) (lf 950356287794053132) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 7674692288364302270476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662517) (lf 8781713131959281877052) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 40134926016521) (lf 3178789) (lf 40134926016521) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 7600815249972386922526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911211163) (lf 1099000915765919782) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 114359947362340) (lf 761883) (lf 761883))) (node (node (lf 17043571204103) (lf 3408207) (lf 17043571204103) (lf 17043571204103)) (node (lf 33538124898317) (lf 6641611587432091074604) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630403) (lf 7010402333927667777544) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 792724797103849508) (lf 7315726437) (lf 7315726437))) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131403384971431) (lf 113262180548666) (lf 131403384971431) (lf 131403384971431)) (node (lf 8634004080183119200394) (lf 6493920523659648335884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 8560081977201117233194) (lf 1957999) (lf 1957999))) (node (node (lf 2080612379) (lf 711652306021744664) (lf 2080612379) (lf 2080612379)) (node (lf 64324987412517) (lf 1004399483456716814) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858284177) (lf 1071944681774759950) (lf 114912858284177) (lf 114912858284177)) (lf 16846332141))))) (node (node (node (node (node (lf 548869) (lf 16443482301) (lf 548869) (lf 548869)) (node (lf 12550660251) (lf 864778000074522648) (lf 12550660251) (lf 12550660251)) (node (lf 64324987297813) (lf 1044957718626762766) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085524113) (lf 6936723447322287325198) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 84122371432583) (lf 3326245) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218610196615) (lf 6715389548831227346974) (lf 96218610196615) (lf 96218610196615)) (node (lf 9224227824150620029098) (lf 1004406082405629994) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810643) (lf 765703206855852070) (lf 1810643) (lf 1810643))) (node (node (lf 81605370723237347941498886) (lf 3391829) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 59926672416805) (lf 864790096044785708) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 7674512142180183867400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1071947978161569828) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 13087752250) (lf 12013707411) (lf 12013707411)) (node (lf 131404458746023) (lf 13825998926) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 747685508469276684) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 8707664936990316838954) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 1288063580368977934) (lf 7822257240352062128152) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819292339) (lf 116009618112550) (lf 12819292339) (lf 12819292339)) (node (lf 119311307415701) (lf 855771900063236116) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 1006739467) (lf 3178801) (lf 1006739467) (lf 1006739467)) (node (lf 57727112241161) (lf 102265185058846) (lf 57727112241161) (lf 57727112241161)) (node (lf 103916399665325) (lf 950363986791481392) (lf 103916399665325) (lf 103916399665325)) (node (lf 6241820701) (lf 936842191719497770) (lf 6241820701) (lf 6241820701))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915728511117) (lf 100067235512366) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503794375) (lf 792708304429416456) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 1062946276330831908) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 83572547584016) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703017) (lf 15034073166) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 936825693676011532) (lf 130306960629957) (lf 130306960629957)) (node (lf 909393) (lf 8560136023695180660784) (lf 909393) (lf 909393)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 810740295393411100) (lf 123705863905425) (lf 123705863905425)) (node (lf 12282306713) (lf 134154579869812) (lf 12282306713) (lf 12282306713)) (node (lf 1777875) (lf 6936741465019331723284) (lf 1777875) (lf 1777875))) (node (node (lf 24740957888523) (lf 3391803) (lf 24740957888523) (lf 24740957888523)) (node (lf 1400875) (lf 1008901985317273640) (lf 1400875) (lf 1400875)) (node (lf 4228243487) (lf 1062972120223285308) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714698912) (lf 936846589766008882) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10035389090457605750796) (lf 3252619) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 61026184060967) (lf 954868686199095348) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 8781415865796572561416) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1049465172316979368) (lf 1062977062656868388) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282175639) (lf 92368640737296) (lf 12282175639) (lf 12282175639)) (node (lf 864788446912512144) (lf 1071979315988381704) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 131405666967755) (lf 6567833600744187363340) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 7674701321951836094524) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 13355786375) (lf 13355786375)) (node (lf 29140078370853) (lf 13422362652) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558541550665754) (lf 134154579509284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 7674728321559367811092) (lf 5973385241) (lf 5973385241))) (node (node (lf 112709673787525) (lf 3375433) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 123158188589096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953575613) (lf 6936606350433440595976) (lf 12953575613) (lf 12953575613)) (node (lf 1990887) (lf 1071964474192019524) (lf 1990887) (lf 1990887))) (node (node (lf 114909770817677) (lf 13087473688) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015240155307) (lf 112162400469046) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560262138234951729288) (lf 8560226073697495678984) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 8707709970787567370278) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520954929289) (lf 7600959357463881646096) (lf 88520954929289) (lf 88520954929289)) (node (lf 133603213598867) (lf 1004407179904008204) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465225) (lf 8707908114877520871436) (lf 5436465225) (lf 5436465225)) (lf 974903)))) (node (node (node (node (lf 548875) (lf 137455329837244) (lf 548875) (lf 548875)) (node (lf 15944730714125) (lf 7822176175558769311768) (lf 15944730714125) (lf 15944730714125)) (node (lf 12148170901) (lf 116009215361044) (lf 12148170901) (lf 12148170901)) (node (lf 1008921229322158224) (lf 7010609502809062080526) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 110510650499205) (lf 3260711) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005338427527) (lf 6862972508620426952734) (lf 127005338427527) (lf 127005338427527)) (node (lf 9224227823600260169882) (lf 950373881993625642) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827019) (lf 855775199403425830) (lf 1827019) (lf 1827019))) (node (node (lf 87420906365063) (lf 3539285) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538124849165) (lf 12886310956) (lf 33538124849165) (lf 33538124849165)) (node (lf 125908377215173) (lf 765699906710355976) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 855777391849848868) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 1597632) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 7600977402648716738632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 882793497290637324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 8707709972986590625834) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 105014166282383) (lf 7600959361861928157208) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819292327) (lf 116010289201200) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406084) (lf 1071944682177413140) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 9597722763) (lf 3195187) (lf 9597722763) (lf 9597722763)) (node (lf 57727649128457) (lf 109961766567966) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953559221) (lf 1044957720908464176) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 1098971778305130538) (lf 1843421) (lf 1843421))) (node (node (lf 1187857) (lf 3228003) (lf 1187857) (lf 1187857)) (node (lf 846773498580123788) (lf 12886327342) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15503777927) (lf 1062924286098178056) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 1062947375842476068) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230218758660702340) (lf 123154966216720) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 1004380791356112904) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132676) (lf 1098955282677268492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 8560145030894435418160) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837821472912) (lf 11274616860) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953395353) (lf 122606955348004) (lf 12953395353) (lf 12953395353)) (node (lf 1777815) (lf 7674638249566820237332) (lf 1777815) (lf 1777815))) (node (node (lf 24740957921293) (lf 3522875) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 7379508369780556333096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691372719) (lf 1044957721847988286) (lf 106115691372719) (lf 106115691372719)) (node (lf 942181) (lf 882808891795603516) (lf 942181) (lf 942181))) (node (node (lf 88520417992845) (lf 3416479) (lf 88520417992845) (lf 88520417992845)) (node (lf 34637770743847) (lf 109963242962996) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035269) (lf 8560081958509419560968) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 6567806593440074252326) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282224791) (lf 1008901983706660880) (lf 12282224791) (lf 12282224791)) (node (lf 32439150206995) (lf 116009215295500) (lf 32439150206995) (lf 32439150206995)) (node (lf 113813078204559) (lf 7674638245168773726220) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 8560172059089269456956) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 11208417415) (lf 11208417415)) (node (lf 55528088969221) (lf 1835036) (lf 55528088969221) (lf 55528088969221)) (node (lf 103916399648939) (lf 1004399485067329574) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368537) (lf 91270202834980) (lf 14564368537) (lf 14564368537))) (node (node (lf 918813498284261508) (lf 3539273) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 109962437656616) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691323553) (lf 8781280757807751200776) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925315) (lf 1098992669026058320) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559497) (lf 107215269904414) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318524477583) (lf 15033876534) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302231115) (lf 8707908112678497615880) (lf 5302231115) (lf 5302231115)) (node (lf 15906726093) (lf 8560226090190170095654) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268876937) (lf 7600977371862391160848) (lf 10268876937) (lf 10268876937)) (node (lf 8929061900174174208146) (lf 1071979316256817164) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535388905489) (lf 747685508603494414) (lf 44535388905489) (lf 44535388905489)) (lf 2056315)))) (node (node (node (node (lf 1138821) (lf 974911) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606868) (lf 94568200896536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16443220149) (lf 1004393986301149204) (lf 16443220149) (lf 16443220149)) (node (lf 1728707) (lf 8781496933888400261134) (lf 1728707) (lf 1728707))) (node (node (lf 110512261243017) (lf 3244331) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 6863008537417445982238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 33539064438813) (lf 1062965521945559082) (lf 33539064438813) (lf 33539064438813)) (node (lf 2056403) (lf 1062940782262845478) (lf 2056403) (lf 2056403))) (node (node (lf 113811198713999) (lf 3473751) (lf 113811198713999) (lf 113811198713999)) (node (lf 90673421238059478307651596) (lf 116559775957036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 855771899257929736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1071950177184858148) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 113263120072776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 1071944681640542220) (lf 130306155323595) (lf 130306155323595)) (node (lf 1076488969238724782) (lf 8707908131370195288106) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 113259898847256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16577388711) (lf 122608164274236) (lf 16577388711) (lf 16577388711)) (node (lf 729159) (lf 801722100888141844) (lf 729159) (lf 729159))) (node (node (lf 10403045515) (lf 3424565) (lf 10403045515) (lf 10403045515)) (node (lf 11342766217) (lf 15033679902) (lf 11342766217) (lf 11342766217)) (node (lf 1564735) (lf 1004406082942500914) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 882802294725836848) (lf 1843423) (lf 1843423))) (node (node (lf 26939175854089) (lf 3244397) (lf 26939175854089) (lf 26939175854089)) (node (lf 1062952877965025420) (lf 7822347324439237607470) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535120453641) (lf 7674593206973476683784) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1044938474622779428) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080579607) (lf 86871082516496) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783057) (lf 1004396184519131144) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854107422429315212) (lf 6567806579146423091212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315529777) (lf 8560226095687728234544) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1105927) (lf 3293461) (lf 1105927) (lf 1105927)) (node (lf 1008911880453030032) (lf 11677319196) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 100067639099544) (lf 122607492284452) (lf 100067639099544) (lf 100067639099544)) (node (lf 2023647) (lf 6936777493816350752788) (lf 2023647) (lf 2023647))) (node (node (lf 80999653353768227677749252) (lf 3350935) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218878664843) (lf 1008906383363850280) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911309471) (lf 1071979320820219984) (lf 105015911309471) (lf 105015911309471)) (node (lf 942187) (lf 1071960076145508412) (lf 942187) (lf 942187))) (node (node (lf 97316511015049) (lf 3441023) (lf 97316511015049) (lf 97316511015049)) (node (lf 61027123585067) (lf 15033860148) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595131529) (lf 7674692286165279014920) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 7010555472807673069606) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261021641035644936) (lf 6863008529720864587792) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 92487031319406406334308386) (lf 1004393985764278284) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8191291231262545068174) (lf 9002803818478277361676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675403390463279156) (lf 8781587031169715273788) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 40133315338245) (lf 3473695) (lf 40133315338245) (lf 40133315338245)) (node (lf 88255274414891845003001860) (lf 6862945487022662680606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138001394393259) (lf 1044957720237375526) (lf 138001394393259) (lf 138001394393259)) (node (lf 1008925627771322520) (lf 103364830920740) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 918828891648401540) (lf 3457357) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538124898341) (lf 113260972589096) (lf 33538124898341) (lf 33538124898341)) (node (lf 869299194305052832) (lf 6272532570977943535624) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1597603) (lf 1099008062188847212) (lf 1597603) (lf 1597603))) (node (node (lf 7674638247921714299016) (lf 837765199141748782) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403519221903) (lf 12886425658) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772278987) (lf 6936615359831718608908) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 6936768498711723900970) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877001) (lf 113259361976336) (lf 14563877001) (lf 14563877001)) (node (lf 33538661834773) (lf 1004393985898496014) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573325) (lf 846764700405825550) (lf 123709085573325) (lf 123709085573325)) (lf 2056379)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (node (lf 34638307680295) (lf 1004407180440879124) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 765699907515662356) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 7379454317793297612932) (lf 3457325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 100066161770526) (lf 22542605918217) (lf 22542605918217)) (node (lf 11658617006051033448476) (lf 1098994318964588586) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 2056347) (lf 801734202898137130) (lf 2056347) (lf 2056347))) (node (node (lf 113811198697607) (lf 3391835) (lf 113811198697607) (lf 113811198697607)) (node (lf 130304007577771) (lf 98967723868206) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 1071944681372106760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 855780690384781348) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840616371454885892) (lf 7379382255796850196496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189333009) (lf 113263388508236) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306155323589) (lf 801717702841630732) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976881) (lf 7674647272159237783600) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910161) (lf 819741997224149020) (lf 106113677910161) (lf 106113677910161)) (node (lf 12282405033) (lf 129756533358700) (lf 12282405033) (lf 12282405033)) (node (lf 974919) (lf 1062930883167944724) (lf 974919) (lf 974919))) (node (node (lf 13624500363) (lf 3424567) (lf 13624500363) (lf 13624500363)) (node (lf 15637815465) (lf 6862972514117985091624) (lf 15637815465) (lf 15637815465)) (node (lf 4228341791) (lf 1004407183125233724) (lf 4228341791) (lf 4228341791)) (node (lf 123709622460577) (lf 1098975076840013872) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189349391) (lf 15033810990) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 6936741458422261956616) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 1044939574134423588) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3691175943) (lf 7379454313390888255504) (lf 3691175943) (lf 3691175943)) (node (lf 106114751733905) (lf 950373879711924232) (lf 106114751733905) (lf 106114751733905)) (node (lf 12322920481182758551622) (lf 8560054939110678544396) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 663601) (lf 7010609522600271380530) (lf 663601) (lf 663601)))) (node (node (node (lf 4765048839) (lf 3473689) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 105565598990364) (lf 417827) (lf 417827)) (node (lf 34638710399027) (lf 122609505796132) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 8781496937186935144468) (lf 2023575) (lf 2023575))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816082649227) (lf 7600896320263237877800) (lf 102816082649227) (lf 102816082649227)) (node (lf 864796144299327646) (lf 1099008066416705644) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990885) (lf 1062953976402378814) (lf 1990885) (lf 1990885))) (node (node (lf 88520417976457) (lf 13087408144) (lf 88520417976457) (lf 88520417976457)) (node (lf 61026049777679) (lf 123158188703798) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 7674701293364533772296) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 7010564480006927826982) (lf 16040943819) (lf 16040943819))) (node (node (lf 1261056275853262856) (lf 102264245534736) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 102816485367955) (lf 1004399483322499084) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 8560136003903971360780) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 8707908142365311565886) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 40134926082057) (lf 3195173) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 1008898686111252510) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138001528610987) (lf 950356289807319082) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 127554087092260) (lf 680011) (lf 680011))) (node (node (lf 25840603766799) (lf 3440975) (lf 25840603766799) (lf 25840603766799)) (node (lf 59927477723179) (lf 6715398563727063498796) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663171) (lf 7674485120582419595272) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 846767993437601828) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 837769597188259894) (lf 1204243) (lf 1204243)) (node (lf 105015105904783) (lf 116560715481146) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 6936642381429482881036) (lf 1679437) (lf 1679437)) (node (lf 909419) (lf 8707655929791062081578) (lf 909419) (lf 909419))) (node (node (lf 3959660571) (lf 756688302966538264) (lf 3959660571) (lf 3959660571)) (node (lf 64324987412501) (lf 950362884998135822) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573265) (lf 1098966279539032078) (lf 123709085573265) (lf 123709085573265)) (lf 16846332093))))))
set_option maxRecDepth 524288 in
private def p31536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96420e84291a6e0a7413f4823815234ac01f8d5f04b221f441182cf05961b343a8845d08c211947f382791ad2355c6a9829b07e60ca41328d4d05560a746b38d370e5a10a414b802107d1208e43e8d2b007e357c12c8bbf1782225c41388b1217e34dc411827904e21b3c37d87070e161c04386829b053a35a46b68d671aca353419487490e86355c2a485530dce1bac39484610cc224d46a9841f07ad24d6208842b03120fb2411d0bf1a6e2254411888b126a21f41638d2b007e030c6af8bbf17820fcc8628d6906660cd43a887071fce0a6c1508d6709e2432c6b683fd080e41cc6a98d071aca4346389845308b610ac21681f1219b4094330872b0e8d432e69b8d2b10fa00fc3838fe70542359c14d83f3177e2f04388845308b6071c8658d5308760fec3f587e91a0e43443f2862d1ac9432e0e387110f8e10b43f2866f0cc21cac3a150c587e634ac12c90c51ada432c7f386cb04fe107420f8d5304ca1f1c7f483eb095627ba865c71507e634ac5df8bc105360a741508d4d1ace0ca46ab89ef0e861d241fa86e70dd61cac3948d531fd21f9421590c98cda1982862cd2b0e16100c7f38d57053a0ca46a650bf90fa0b1c695803f0186098485f8d670e5a43146a990c9219a3f9c14d90cb1aca43446b4829b21ab1c3c3a150d189f234ac43e803f1fce0a6c49a88db0ea2162c83985071ada14cc3888744a1970fcc865833321a20cd2869c62d0361434621484f108a5432e38983f30e5a09846958bbf1782432c6b684071a0e10a414b8fe900de1f2c867d0250e89433669587070e161c346b48d6d1aca432e3e384fb1fed43263968d2b04b24322862d0bf1ace1cb443e8d2b007e096486290c984f209c437d90c785361d0a862d0bf1ace1cb469583fd1ada0ae4861c7110e8542fe130887d107202a4695803f04b21c047f3827905360aac6a690bb065213c46b487991ad61ccc1b883c7052604bc21480d91aa615fc2c590bf1ac943060388296a17f34ac1fd83fd1a0e35b485ec053203942ee1f982611a56355c4f783f50806354c6b684290f8e3fa2007c2cf001e1b6285cc20b041200c285bc25d1112224c1408009059d42d63da8d68a16740fc6b350b18d66147a857c7f7091942b63aa8d6aa1571bb43c7481d903a004a854c1330759429e1048488a14b1f1c6b650a3893a355a850c22f1a31250612d833904fe0a0420f805d1abe0dfc67f481f915a207c4a087d8a13f202440080b4a13b187430f8d65213713ec84cc5ab0a3d425e27c87090c3e142a84ac4f31a31169e33686328b33169c2cc86a0a127252c456486383be20ce4198862928b20b44a250919162251c44b508b8fb215fc8454815870e357a406c80d0d162052847c1ed08a142361c28cfea117187430f851f1ac942260368660a10f13ec28f50858e4e1d12841c7270e85420627c850b0fb2238483fc93b128541f6449894b11b541ee0358294a0f325344544831906224e283bc94b111141d682982d0a0e71c0c2c5876ca0e335a43da8d4ca0df0a0402e8cfea0db20146b4506b904e2232834c8051ad9419e0f68d18a08341046a150658ea20b32831c7bb1acd41863ac86a0a0bf22244a588a6a0bb1ec46b3485788de215a82dc88b20b3253444a505783020f5281ec34f1a860ce41ae835b2079415682988d090af1d6c174482d905a215a829c94b112541463ad877aa09f222c4a688ae8b73059468c45b38b721a242d941af804214a40d786750ad14136493883c91bf20ec4a388dea0971f1c1f75049928e2202823c1591a314116383804304f1410e3b280bf05d141062378d56a07f1e946b5503d99fe35ac05c903b8ec20b9a81cc6ab0cd61b0a81bc25d00ba0d441405035908e358e4a98870971f1c9c7fd412b8e2e202a094c129003e04aa4f7cd2b1aae100468349e793ce17cc2f689ee93cf2e3c4f785e313cd2e3e2f885eb171d351e4ea8a1f00f62d3a4f7c9ef0bce27926a0c05b0e420a02680cab90e762c4267ec0b90eb60baa67bccfd19ee34041aa8d4699ef0d841ab8cf699fb350467e83591ac540ce39987570f2d1d2e3a58aae91db24fc47650319a6e353419d8d42a05f1adc33886070d851d2e39d8a808e931d2c36d8748a05b1adc30a866b0cc134b6152829d1a5940ae35b85f70ae2175a805c6b9201540a612d825904ba3bea813c0b3063a03b2656c37d195940962a985490cc132b63b08790995732b46558660a0472f945f38660a043138c62e501f8eba1e323e4c6610d421f243f647fb8ff61fe437c456b840a00c22b2c56b0c96159280ec4fb0c5a1c6428f475d8ebe1d74350501b929e241a80cc6a70c46085480bc909202b252443450138ade163a2bcc5790bb9402633886b70bf6402434486c0a0231c9c3c7500f8d7214942b885f50bad40363fb82d50956122a805c5250bb5402629286b70bf6175a803c6b70c021ab436050058fee204a3cac76105d51e4e3ca86e50f25400e0ef900190e2254c42c495990f224a44ac448783fe1254233447588ea02f41744485890e1a7c2424fff8392080c11c4ffd87120a627fdc7110e813fe63b787750df13fde3b887770df13fd610382329fe70f342114ff1837206540ee4fef837a088a7f6cd6b1ad21e7c6a640b5816202d43504feb84ba0d5c23082cc9fd3061c1f64fe784b209d27f2c04f01dd) (ReplayFast.packedGroup 6 0x21f4056894b11260b2a1a4cd2b0dce1ccc3968d6b1ace1c0442b428788ba2efc5e08015004201c4037806b069233fc3e587c707c219841438d6ca0c7353436a810909ba40c61be89358f5235aa26ec42904ca13741a4909890af0994695825905de0d043aa82cd112e251c440827304ea0fcc0218fe91a0d0d2622e842904ca34ac00a801f004201ac1f68cff07e610346ab893510fa21fc440894b129a251c44988a911a60d246a18841867e20560568a72869334ac18184791abe0d2456683ad1ad204bc0998ce9064a03b226ec42904ca1b9c8318292850f34ac3858259067e0bbc05682cb112e251c4408273080e341c0f881a882131b542148d4d04ca34ac12c885720620a1c40a90bf05d6350c85186e70f861f1c14c82931ada008402b806b05721c2c1f48cff1ace0fcc2068449015a09cc6ab887d1296224c420892b14e6003c2308d6b1abe13743c8821f0b760422851c26508520fc4010909985220a6415c87332165205613286e50dda0a6401083f0850f353436a842910ae099486290a3004201ac14383e907e233fc20686df1aae24d443e894b112620546a18743213143166a686d50e661cb48594815815a2052851cd4d0daa10a4132829720c70ae4831400f8eaa1c7c0074ffd9a560bbc2148265126a21f44a58893102a02b467f8ffd070a35ac6af8feb8eaa3faa84ccd671a9a1b5481fc37d207d40c6214885704ca34ac00f8027014a0fa41f8840f081a1b9c6838d570532010c181893510fa22044a58947112620ec40a8d4306f602cc67f8ce90422428a40acd2b060609641678a730eaa118440a8d6a90af099419c8857003e009c14c86e707e1215e19c826510ae0a64010806b07e233fc376833f21ad215e19c86e50e660bac6b583411a851b566a682651a6e1b5419c834520620d1c1a18cff1ad6357c05c876108f20baa36acd371a9a09946958259177e2f0436a894b10fa24d46ab840d10ae41c413a80330002000c0238043007e35946838ce909f6061c0d481b103e207940f6862b21321b7c3e687cb016a1984018852900da146c2cd86a108e208341f48427046d42660c382651a5609647f483ef083a1174237827d1a86222c82c82caa0e334ac38590711ad9215e1328d2b05da0c14177830719d2350c6b480b310ad41c6695870720d92c6e0c381b0926b34ac12c849106061d346b68411126a35a4383827304ea27bc0198047030e434c6b2493584ca1f1c49a84111a5609645df8bc10e2a209c138827513de1c343808fe91aca359c21684fb00a618b4812851c904f1c546958033008e010c01f8d651a0e33a427d862d21311d3612c870b080609ca36acd371a9a099469588891126209c3a683f3081e10342088d071aae35b41818b1b218a350c8388d2b04b2010c13888831276250c38586d5059e1b5c3eb46d59a561c2c12c800901520a0467486d50e421f646b3861f0e1e3594028909ca18b43143b0875b1fd9431669582591a9a355c181804304e222044a388d31076436c6748211214633fc05c82e9218a0cda86dcd2b04b23534181804304e2220c49d89431102251c49b887f129a22a438580b305d20bac1928d691fda0e0c67f805d075a0a0409786d30daa1db43ec857f0c3e03bc0288d64a147029c09980d6963734ac12c8d4d0606341c02182711102251c469905c904f224c4448d2b04b21074413827d0e3a1b4c391800900ba35ac67f8b1b059e350c3b083830f1d2c6e1328d2b05da0c1418182ef19d2355c6a180b308de0e0c171474d9a6e35341328d2b0e9a0fa41f687c71ada2c6c695870b08ba09648458d4308de355c2018acb04e5422e4498889059a0b2c36980090501417622e849c959b1174695825920ca2a166a1846f21451d364498d371a9a09946958259004e0064017817f031606240c38d0700861d3456683eb0dbe1bb43e187cd0f961f1c6b6870b080e09dc4408883128e24ec49b8855128642fc54282e92116355c1918d690fb22efc5e0861d0c3e359428e902520b9422e69584070e16436c6b4908b0ed9436e695840700862efc5e0832519d208440cf861d0c3e43666b290b58b32147a542cd2b00860964203870b04ee220c49d8943112622246a68d43216e0b341678723001202a40568d6b04fa33a467f8a85216a0cc484e87d8a16b0cb485a4a8597822bf41c58d5f08c212e46ab8b0721b22a1285fcd2b05da0bbc1748d42959b34ac5668b1b86060bbc8204acd88ba34ac683804304b20b346a1846f1aae27bc138887f110225344a388a911a60eb424d812f042233a4076832521691d3669581871a0e010c44988891a6e353412c86cd0da609fc140800900ba33fc3a6845d14e6350c2378d5713de0c0c13b8acb9102251c55dc8d3093929ce12c82ef05951d36366874d1a56061c68380430312062c0138d4d04ca09645e083eb0dbe1b9c3e587c71ada101c13b8881128e234c85f8d6916360b1455d8acb218a350c3aa8d6b0716357c23084b91aae2b3453990d989e608ca85fc74d0ea242fc86bc2eb1a852c6e69584070e9a2efc5e090d705d6350c3aa8d6b0f22174c3308741204a19b46b2861f1635435e695804304b21b3413b8881128e234c3a690c51a861d541778d6b05960e2c25d8d5ea18b0ba419282ed064633a46ab8211094142fe3a8874f1a860e0c6b548279a56)) (q (ReplayFast.packedGroup 6 0x34ac12c90d9091613ac5288d3721c621f44a5889321ca0f041e2829b21160d448238cfea1cb34ac12c833906ea42b416650e3801e15ec6b382bf21bf1c3c3bd90dd8dca1d0a837cd6d0e1609e2528c4eb05620db41e0434990a6099486b83488af734ac380825921b90d26695906f1aae350c17b800f0332122c27590df19d200fc052802b10a611741328bbf1a3243840ac80c10d1215ec3bd86df0e2a1c5c1f68d6d081e341c31a834904222942870cd2b04b20f241e2829b057e0ce46b382cb0e02225c8248274a1bf003c85ac5b901ed41be6a1800f20de33a42dc80f0a0df34ac01f90d91aae0bdc429800f04ca2efc5e090b50ef61bb4377875907da1a8420784110d66341c6b6834920de294285ac8530332117400782651a56096436f86fb07da0fcc20782791a0e220483790b4a1bb09e413a90bb12554366429826521af10341f690c58dbe1bb43bd4853833234ac5df8bc1004e00640c5885305da43146ab846f08e6350c17c82fb19d23ff46b450c585da06646958bbf17820c3c17b831119d2350c6b484831ffb03d4566c59d0b5a1a82429cd2b030e341c0218199031605fc0178019004e11740078259177e2f045668d5713de3ff46b4906f218a35b438a87f7093e234c4a3888110a609e40cf870d0c3a4362862cd2b008609643858279110242d64a388d3093541be1088d1919d2059419580ec9ffb061c56689ef1aae341c00c8027033211740078d2b04b21c1c8228881128e24dc469849f042234646748165204e03bc6a1857f1ff92b3669581871a0e010c0cc83df00421174007826504b241c4237846b09e2350c6af831b0f96101c6b688051ad2419444b8947110209d414d845292570a8469b47cb9a56096413c887d1296224c83282cd059635a43aa80ad065235ac67f837715f90d265df8bc10c3a187c6b2871721690c6e19c834f1a6e0ac41484199801e0994695825906921f2c49583eb07d21b7c37987c30f8e00640c38d6d1a0e1c2c021840704f222044418947127624dc4a181991aae13c425a831b0652350c6b487d90ea2187430f876d159a35920ccc00f21a6003c695834904ca24ac1f587c71ada0fa40c38d07080e1f2c12c870b008609e4441893b10aa062c0bf819908aa08440ea8ce920de0672495c7cb0692003c6958259084e10a46af8d37125613c425a832706360ca46748d431ad20d3c3a880a91046414c167492b885234dc2138d5f085a10ac20e87cb0692003c1328d2b177e2f046ab90d71ada1f1c8258027030e341c4f78043125643146b390d32165431669582590e021c841508279218a252c43e50b3857e116c3f286b32165435e2138d5f0f960d2400790d71aae34ac20187d116862c1c2308d43063e203286dc1ed08b5435e00790d389ea3462866c04f0351431669582591112224c13f909906720d746a187951ad542ce33790cd0c61418e2cd86a0925734ac12c86dd0df61c4413c8d6710fa1c84150894b111224ac13f834f1a8506663e5834904ca34ac12c83eb07d21f1c0bf81871ada341c3858043080e09e4441893b10aa06640ea84548f9734ac132800f06921b546a182f71aae0bb43e546d585da1b546ab87cb89e212d236acd2b061e0c4436a8ce88693003c1328d2b081a355c1a4830f05ee0c446748d430dab35a4059875b0da90d2669584111ada1c2c2078d07008610346ab83f3001e099412c827910fa252c444889306921f2c83183f1083a109c2148d5f1a6e42646a1831d01661b54171903d0ec2428e1b48d6b19fe1c8c84ec05d050942661a78461059a0b2c36980090509418e69582590e160fcc02182791102251c49b8027003234640b2902701da03bc6a1832b20c541be0178019004e2efc5e0861d0c3e359484c906f1a85426618e86d520861b743b1851f0b521a82837c61f1aca34ac12c870b008609e44408947126e41bc38987171ace1eb46b4506f8c3e359430e802f003234ac385851f213a418e2bf8d691ffb1d443b64acd8afe147a495c2651a56096449582eb004e02e41f88cff083a0174141492b9a56096419c836920dd215e27583c68f9733a42078d07081a355c1088d2b04b210446b6870b07e6010c13c8881128e234c2504349882235b41f9840f0692341a36ac31d05d11376294803086931f0c69582590e16010c13c88831276250c3eb41098dce1b7c3a1400f84ca34ac12c8bbf17823534007829b053a0aac69b8d6708521cb414b801f004201bc08483e907e20fcc20784110dbe1bb43e58d071ada42fc021870b04f222143a389270a6640944718d65050f13e430f850882133534695800f053a34dc14d842904ca0aac6b3872d052e01ac67f806f00e200940108293067209645df8bc108ba04241f683f3081e10342088d071aae35b4021870b050e0c0c6a1827905c221f444086f91296251c387889311a62b346b4428784b20bbc05682cb112e251c440827882131b7c3e583e10cc2115c33a8746801f35341328d2b04b21b54214810908ba137419c90631a860bbc14383491ffa0a5c6ab82b9081a41c42398d6710ae1bcc3e183e70f8e35b484c887d1296224c4958a73001e02b46b5838919fd42666958259177e2f041398275080e00cc023803f1a0e00c46b28ce9016a18ac0d848579a560bbc19c826504b23fa442b8d071ad6010c1c4827519fe) (ReplayFast.packedGroup 6 0x120c06d903d01ba35942d9858b16060dac6b5874f0ed9037644e904081b734ac132819906360f74215842707c610a469b846b1ad2214c43e894b111211ec674803f04b210746ab83111126357c84c8d43110a249c4718707085a2efc5e082db12720d6c67f80db0c3a1f2c6b284fb00a6189c844803081b734ac12c831b083a11ac6ab831110a621f44a58893085234dc2138d5f111242646a1819905aa0b6c132800f07ba0f8c23d8ce91102251c41d8abb01b615fc2c58d6509f6014c28f851900621c4c0d740db9a5600fc12c80db01ba0024097906705060a6c1e350678e42359c830c2bf078d24e66958259063610742358d571ad20c44429887d1296224c2148d37084e357c44490991a86066424183dd07c611ec674803f110a249c4718881128e20ec49b870712722aec8208d650b16036c004876d208f1b4c142504180a606c249ccd2b007e35a4383861d0f96359444ec62d0c56204a429cd2b063606641f183dd10a600fc23d8ce890a711ac6ab8d2b06221c1c18d819907ca0f7412c8bbf178209e413a857b08060a6c6b38d6d0e224344314c7e50e861d24314872b0ac51f2e27c858b0a1511ee0279067035111ce02790b488d70c6c2148d37084e357c0cc83e307ca10b421583dd08ba003c1328d2b04b22efc5e0907108de11cc23884f11a860d3c235847b1ad21d448328897113a251c46b888112721f2c674832710a6410402780f503621acc05a50419a5609645df8bc11a0e010c822840704ea35b41508d6712871c4485948538afe1db23e5cd2b04b2357c69b834f20ca227446b89391136249c41e8897128e2204449894b0ea213c45df8bc1007e02a441187cb04ea432c1508d6d1ace101c8398d071aca438427d8053204a1c4c097851b0afe036223dc4f11a5609645df8bc1065211ec4298ce9007e411c16588971136251c4938881107a09d41508d670e1e438409780d90afe1dec404906090a72b34228447b9a56341c40280431ada101c3e5446b833211bc6a1800f08e211cc6958bbf17820bb486b82fb19d235a4566909f0b7203ca228c04f0693427c07a431b833234ac1a48d6906360c4417d904086370d246b48d2b10a641d46b6870b03321174007826504b211ec674803f1286355c206846f08d613c46a18d5f0ea202a418d82d10f96225c20389471a0e220413a829b20ce11424a1cd2b08f633a401f885320ea35b4385819908ba099412c90a504f2220444189471276234c4a1849f04222aec683861d081e3fa43e187d888f70d246b48d2b10a641d46b6870b03321174007826504b211ec193831d1aae350c8528751216209e443e88811296251c449893720ca0b443b6833906360294056857f1abe33fc0a880ef002a428409150b1869235a4007847b063a350c3a88853064e355c8528d2b0332117412c800305a2224c847c94b11a2127223dc34910a641d40cc82651a562efc5e0847b0066011c0218d651a0e13ec2078fe90dbe1f3484788130d6a42c2847c40f08e206c43598a858d4202d4847447b90a641d46b682651a562efc5e0847b150a0fcc20383ed1a0e1f3402781b1035207c435986a1016a18bc847c59b01e92a16695885320ea35b4385819908ba096413c8881128e234c542887d1296224c1a48d691a56066422e800f04ca09643a8906505a20ce418d80ad1abe33fc2758151078911ee1a48d691a56214c83a8d6d0e16066422e800f04ca0964238848108f6355c6a18d5f214a1d4418d8279059a20e6829887c869334ac42990751ada1c2c0cc845d001e099412c88390692082c2388481040e11ec6ab8d431abe429417b831b211e09e443e894b11263fac1658d6b015202b46748cff065605441bb80ed002a048a847cd2b0066011c01f8d6519d216ac19580f4a0eb099420887c707d90c6e1aa834f063633fc0358d3690731fdc0cc434990a6066422e800f04ca34ac12c8bbf17820d242bf8599159a3594674870d008e411c86b908f21c6355c206846f09e20ca41f68d430dce1bb440486a121c215c4097878d01b235ac41c875520e9438e0cc90d71a56011c38684f910a609648528abb04f21874442850b21b3249c47150d79a560be41879040a11f11741328d2b04b2036c41d8839128e252c440889304ea09e414d83f3214a0fb46ab86e708de11ac6a18d5f05960ce41a782931a6d411e05280a9014e350c67f831f0eb634661b482e6957708446838d19081e07b40d6434990a6066422e800f1a5609641a482ed06520c7c1958d570916350c67484eb007e02a482390e505960b443aa8d6b211e359c2bd8881128e20ec4698abb05620eec69b835119fe429424f82111a0e346411781ed049942961328d2b07e6100c85283ec957734ac01f800f15760f1c09780d6a11f003c15f906f8e1e420a823cd2b007e096444b8947110215ec6b3904707e610448375047801e0afc429826502120fb255dc2111a0e3464207908e869306641328d2b177e2f041a4846f0eb6355c82382e7016602fc67486a1061e00fc6ab819908ba34ac8718803110235b44a384031575411e3ad8853001e0994695825906720d941b583691a6e35ac67f872300ba1dec36f86fb0e2e1c3c1f68d651ace0fcc02382a104ee0a04528d07710f90d2642982651a56350c1a482f721ae355a1a4c3490066350c0cc845d001e))) (q (q (ReplayFast.packedGroup 6 0x5440764269904e000c6af8d2b100a355c13482f71a860dac40c8d6a84d3003c6a98d2b07ea000c6af845f0672096413c887d1296222444982cd113a350c69b8369083e427467f4007850a00241694003867234ac12c8003053609bc6a1800705da0bbc17d82f705f209ac6a68d691aae33a41b6837306ea13a469b8cff1ad6017405687550e4609a41698897128e22344978285083a0c6c0078d531a5609646b683490f8a1b62134cd2b04de350c00382fb1ad20bbc6a6800306da34dc1ba8d6b0e461d541b98cff015a017417c8ce905ee355c135826905da0ce40078d5304b220146b687c506921b6449988d7112220bc14283d100250d265df8bc109f235942d58051069109be0018d2b06ce0de46a6829d1a6d001e0018d2b04b2001c4a3889711aa353414e8d37070e0e14314400780060a6c19c800f1aa634ac12c8881111a24bc137845106da0dcc1ba8d3719fe35ac02e87550e460a14275841d000e35b423684531ad20fcc4138278800f09641fe87c5000e09e2236cd2b04b211b2228c26f11622204001829b1a56353414e8d37070e11447f6446d88a60fcc20c90451a0d11460078d531a5609645df8bc108da35b41fe87c504f200140238043007e0f6c6b28d0719d2118c2d58d57065a1142236c42f1a560964413827907e642ec273845284df22c441280030536003c6a98d2b04b21b3c385826d1ada09bc683818107b20f6c20e84631aae139c18dc41708a509be695870b1ada1c1c6b4870d1aca000c13786d10d9a0ce412c80530c5a40742bf85ab19d202a4167889b124e20f406c831b1a9a0db41b98d3719fe0174009841902fe06c218dc0031a560a74099908d1a6d000e0078d531a5609640018d3706da0de41c383851a9a350c6b58cff05de189c44b894711022c0a019c00f1aa634ac57e83fd1ada096413a88271fd9000e19c800f1aa634ac12c846d1a8624b46b487070ea20bec18d83f307f60ff46838d6d00660f340008947112e0b3c001800904ea294413e400184b222044468275000209f2019cd2b05f61c1c12c8bbf1782419484588971296251c43e888d04ea00cc0008047007e0a0413e8d6519d21c74390841d09f61c64316901d0b52359c28e81b30b3606c42a9854903ca06143e4492d928224b46ab494188da350c0078d531a560fd417b831a925b003c6a98d2b125a250418dc46d1a8634ac57e846b10fa33fc4a5838b063635aa496c46d1a86003c6a98d2b04b20bbc6a6837306ea33fc6b587550e4640dc444888b1296253443e892d1a3220146b6870b0f8a09dc003c0070db134660078d531a5625061fe906888db003c6a98d2b04c60d9c1c08d4d1ad61c8c4a08889129621f468c830506060c1c6748d571ad211b455d4d19801e354c6958b0395fa0ff41fa8d6d1aae20147f64afd9a56096413882730066011c021803f0e0e1c2c6b28d0719d235a46b685ab20392aee3ad80b3064a0ba24a1d07910fd24e6399878e926f02f435048e386ce1d6c17248d586ea42b4695825906720dcc16780ad19fd03de38a880e81e703cc00b80f6913b0ce41b281af1a85214e387872d056a1d0a411c26508721cb415a836d052511ce132847286371d5418d46299ad633fc313c75506b202b416745b986de1cb415a907a88d701741a882590b720a0436586d304e620e423545b984b22224445894b129a21f444a82730d9a11aa2d9c12300d2198228fc93b11a911ce0c38413209511ae0568351059d0c6e1a98723216d0666355863281bb01c414a40db81723462007c00f21a611ac6ab831b085234dc2138d5f03320f94216842b07ba107400782651a5609645df8bc101b6341c4f780430a3e350c240848301ba11cc17690d7062240f46748d6901662b343ad82e706d60da46b58cff0e461dec02e870f050a359c44482a1129621f413b44738a3e350c4f78d071aae1174695825908e621f4440894b128e222446985b3207a2bf41b590a28b670c74674857b8422127a06ecd2b177e2f04385870101b911ce6958d07008627bc12c8bbf178211ca28fcd2b1a0e010c4f78d5704b22efc5e082f70b66252c43e847384f215ec38580dd9ace250c6b640db88d6355c18d84291a6e109c6af841d001e34ac12c80db01ba0bb418f832b1a8633a41a785b31296208a06ec0db08d6355c0cc8d2b177e2f0406e8d650a3e350c17b8bc1177e003c0cc846b01b603746b2851f1a860c6c2148d37084e357c6ab83dd083a34ac12c85b3129621f4239857b1ace0afc86844739a5600fc67485ab08e5147e029871709f6120424185990a3e407423dc6b3101d037606d846b1aae0c6c2148d37084e357c0cc83e507ba107469582590a021c3402380dd1a860bdc23d887d129616ce4448893213111ee6ab8d2b04b209e413a857b08060a6c6b38d6d0e1e18a20d7cd2b05ee09647f582cb1ad602b41bb8cfe81bb099418d84291a6e109c06d846b03320f7420e800f177e2f04240848301ba435c6748acd08e503763ad8d5f207a355c6958bbf178203741738afd017e100c35088031ad9037669580470e1a09641b583691ad633fc391805d050a22244a5887d04ea0a6c1e485b921b605d206dc46b1aae0c6c2148d37084e357c0cc83e307ba107400782651a5609646b487070622214c43e88811296251c4448893126e11ec84c8ce91a86) (ReplayFast.packedGroup 6 0xf5e0fe81b707ae088a051d00103b50286050801501452236357880e91131c3c3a246298326184c314488187ba122243cc6bb09a221c60e7823290cf081408582308d9b199c30986cc90c32364461483d8eb60b9a413c95312a120860988214902b081c35d8ff5091207240e783ec8f93135c0e78ff48a8f151c36bc9070dab253c47446d192922422367c94f12a91b3631281db0d97241c4a7885a8c5318942a9c909129221a410b454982020522274c92910f111b64a7886688a31abc36243d7842e09d6438895310c909be35b903881bb011c13a40338d621434318401181660df481d400f8e6e1cd4330400d8ec21e3a003c2610e6e4302002c26108a610dc330873701b900060078d531a5609645df8bc1000e3534008800105da0bbc18383050606350c6b48ce91aae098c3ad8abb016611d423b8acd0006341c02183fb03020014006827710fa252c45683db0f8a41a2006c0071a9a34ac00083071ad20c0c6ab870b20d100165e08bbf000e35346958001060e35a41778d430606355c17682630eb611d41828ce9157611dc56682ab04dd000e02780f4800300440038d4d0672003c6a98d2b04b200cc0018d370002359c1558afd10fa252c44988ad07ae0f6c0068a7300090f5e01980071a9a34ac0008d6705562bf443e894b1126000c69b80110672096436b82cd000b40fc6a14001800e35340008033000a0eac57e4005806600146ab801115950f564948860800b00cc008800f1aa634ac12c83d51ada1c2c3e283d7082a341c021818100090f5e0198011212a2d0c2558b0687ab00cc0018d3705720a1639690c284db02cc0764033801e354c69583f51aae0ff46b680071a9a1ed48364003800e3534695829d001e354c0018d5f083e004419c825915fa21f44a58889115a09f400583d4800b09e41ed909310f9000600880071a9a000c6af8339001e354c695800519fe000469b83891269000620f829d075a22ac4a3826d000100160038d4d0006357c19c800f1aa634ac12c80051a6e107c14e805d075a417c13e40058022001c6a68339001e354c695800507fa35b401988a71296224c40a90311a85001600880071a9a0ce40078d531a5609643d48d6b06fa350c0568a73112e22544a3894d110222c445480331ada1c2c3e28279000a0f6a019c0071a9a0ce469583ad05360a7415587a91a6e359c6b58733218500460018d5f001e354c2328d4300220df41bd8007006605dc6a68d2b19d20c1467f8133050a3fb218dc713219d0a166af800f1aa611946a1845f1aae0c8c84a89c884df359c134c70f0ef500ce0018d5f001e354c2328d4300220df4131845d000e2aec7f640118006357c0078d5308ca350c131845f1aae11740038d4d067234ac12c8d37083e0a740088cff070635ac391827f1112252c43e826919d22aec6b48707060e00ca134cd2b053a003c6a98259060a00fc57e827507fa1c1c8368d6c8023001c6a68d2b1a6e0a740078d530006357c20f845f1aae11946a1845d0672096407c805d072a09f43b088891116252c4a6887d1042004457e83cf035e33a401f80a704ea1b4400941af84c602cc19082e88023098c6958305217e02cc67440078006357c19c800f1aa634ac12c81af1ada0ff438587c5000e1174232845f1a86355c131836906ca0dac67f8d371ad6017420f8723050a2224445894b129a21f445783d9000a060413c8d07082a1b52003c00f1aa606bc6b687c51a561c2c1fe833904b209a46a180071a6e0dc41b7831b1ad633fc05682d3112e251c44088b1125e0f6c002801104f21b6417d871f1ad2214c6b3400784d2350c0078d53035e35b43e28d2b07fa000c6af833904b2107c1eb88b31276223c44c826f19fe0ddc6b587550e46001a137c0ad00ba411c1694269801e354c0d78d6d0f8a34ac1fe80031abe0ce412c836906ca0dac67f8d371ad6107c02e872307ae413c14241af8006357c19c800f1aa634ac12c826f04d21bec365870d0e0e35946b481af06d20d9418f875b19fe34dc3bd841f00ba16ac402828519d2355c444830f08be0fd484741af84de09a40018d5f0672003c6a98d2b1a8611942288cff06de34dc0d7841f112e251c13641af8006357c0078d5308ca34ac13782690e0e35a419c81ae84db1b3c3658259111a22c413f826d07ad114600184511a5609bc13487011ace1c1c6b480f910a60e5a228c26f04d21b2c0018d5f0672003c6a98d2b04b20dac1b883771a8634dc67f8465083e0174056828520b60b4a137c0031abe0ce40078d531a560964369831b1a6e107c2368d6b06d60ddc2288d4319fe35a4232805d050a222c4a68895035f06bc137446d801e354c0018d5f0e9e35a4236845f04dd11b619c8d2b04b20c6c69b86d3001e354c0018d5f083e1d546a1836919fe0174142888b129a22bc3a78d690dae0f5c1fa826e86370d941b890ad1a8509a60018d5f001e354c134871d0636107c69b8371056235ac38f90c31acd0c6e38e80031abe0ce40078d531a56096418d8d6b06d60dc41bb8d431a6e33fc232872100ba02b46b382d30e22225c4a3888d218e09f218dc0031032357a134c2691ad2114418d8d6a88a3000c6af8339001e354c695825906d60dc41bb8d431a6e33fc1a4841f00ba225c83582848693096423282fb20c90c6e134879b1ad109be4028d5684d7)) (q (ReplayFast.packedGroup 6 0x21aa87dc061013543e604d90f7804206a287ac90110ed43ce44c859f1019051607c8144a1e316bc028851ca1df013c07650ed8c8a23b42a250eb804e06a2851c87511fe428a874c6410a851d763ae85d10af9439e29285d6a1cb41c440750e3809a14620e5c1d1039543860db81fd0441436e40086a0a1af358c11050d3842a09d4110458d8a06188c2c690d191ee242a087c6a50a06043c31150cf8cd61142865c1c9006103060608030a18f24544ab881aa18314d431150bf8e32146a840c5710ba934b635786c68daf1b5c2a1482b8d52064c69646d990561b6282bc6710d8141163cc85be8d971b2c0ec50218d5619ac3604851903a214280cc76105d13fc62b785be9edb23ec2df4d4180a6146a696c5030c46243c4198a7292a7165c350494f8d5a1b024a6c7810b7d252e0dc8a729293241c539494780960134318406783a2019c33041cb839600c249fc58d0b7e23ec478493b8eae1dea314c6a70c5124c638490809253184c80c49278fce3db2492c6bb2041248e3338ff081bb1c3406e48e384c6238a3e5c7050f9524861518d2c923b097c82b48d9854e35021edc259208909f612d827c87b3097c1ec42cf84be0f6a140c25b050109fe12d827e84bb097416742cb84ba0b2a168c25d05a10b3612e82cc85a70974169450789f2141a284c4f90a11142e27c850a84e70964139427984b209e2312c6130c491886309862084ef096413b427184b209c2451c8d91145233e46c88ce923724a448e49139252244a436c92910d920964a3882491bb253446e487f929a21fa47bc93f11ed227e49f889e909b24fc42649159292245245bc949116d245e4a7891691e7253c47948e592a6246a462c9531189235e46b88e4908b249c4224835924e20d242ac93b10a920764a5881c8db324c436c4683924a1a0a48fc9210d0524764918682923724743414917923e1a0a322c9170c89246648d8644922b2454322491392321912417c9130c89004e4178012905320a40094825904a004a85dc7210507096c14150b7804e0fba85ac4110f8e062421583ec8a1b19b4358850c8a1f1acc287492f8d6e24ba449c2651125425e02290968c4f097431340db84c6036a83dc26120f50046131801099fb098c67e4cad8e6632b22bcc6b90af11e5613187948a2f13ec28b451d89f614723e7c6190f9d11d61318474831b186c0c6429784c20a5a14cc26105310b8e13182e28d8f1adc36346c58d6e1b12361c6b70d851b0635b86c0852b098414a429384c20a4a148c261052118d630a86348c631854318457d89fe15f228cc4fb0a31146e27d851a8baf1ae42eb46c98d6e1b22298c4fd0a610bae13182ea85cb098c17242e984c60ba2173c26305cd176635c85d88bab1ae42ea45db8d72176a2eec6b90bb90fbe13283ee87e309941f843ed84ca0fb21f4c26507d10fae13283ea9fd309947f442378d7608da118c6bb04613fd635d8ff484671aec11942358d7608d236ac6710da9350e26b8d429577098c55d45b984c216e2821c2632085401e33890069fff1aec7ff50b3838207e2858c117205542b60e784db04731aec11c50a58a4e1982851c22121431a042e0509f8a4a17f42b4509d8ae216d284cc0490131425603a81dc8a1f18543ef850e90cf1aec433508f83721b3236ac6b70d5a180436145418daa23ca087c6d70a81042e085810f0061423644881d6a11715c483cc6ad0bee16ba839c1b7044541c63fa87f30df123ae4a488ea90df2364437506d8922203a463c869120e075a367c6cf118d27263f884bb139141a61cf827b1d1125463378950a0cf039c01846238c26188a832c0d10431417e353904f83261b32728ce511ba208447d3504b8922085a823c5230a89410647d88469a331aa468c503f8a06150281ec875117e1092415c013124e20aa4a8c7e312a140ee38786f8a07306dc0ed46338c2a1acc319503180f2077a80ec4c51fdd40562608fee9fdb19740fc4d3d88da212242fc8ed10bd2436494890c909f23644274d319ae234c41508d3c91f7254c47d483d809203b20f0c2631079075e0f0863b03ad3db62618d529e031abc583c6b7047a2c1a286c6150a1935b606885e5028d00ce30a8032927b24fc49e4d6b9ebe3db41fe8f008c5f1ad4405450f8a1e18ba2d3c6150d661f8c2d34d699a963d5c14f8f1e9acb1ba40184a738cce29ca4a8c6150d6625426afc6b51021354e13d8424914b24fc4524d4d8326085a42ec6a901a2217480a82149a871aec0e78207047134de0ff84950322085a68cc0d10429341e0d1803099ff1a9c0c981b70d9933a6345868d09111f2635d87c897831adc58348718d1a1a144384bbf811a021c01844678846119c45ec8bd1687253c46348bb92a622ea583c6730d8924464a989110c8918ce3378632920324fc4804b0380f6077a57ec4af08f71f8c23d4a738326076a228c6b708a127261e6848692a3069c31949418c321a8246ac4a511a924d603d81d892671aec2668ff4833318540cc487b91b221ea497c6ad0c0a1b0a496c69f101d242643a8423117f252445f490792922172474c6af11ab1fdc40748c38c8a21644a9891091670fe44a988bb084522c62738e24915f013c0d488ad804e03d2453c3591f55227630a86328a1b143431748998c2a18ba44ac40d0969224e0c383e89123085c447c46d10b5) (ReplayFast.packedGroup 6 0x199c0c986a70c4a243c4199039120a406c30981b90a42077229ac5ed0ade41142c64521a32a108441388c50fce20bc29085350efe07fc4e487f109762d3c472881b0a4615b43be8b530bfe175229acaaf00ea14cc29185370a6a2acc2ff88608eff01d4210877f0a66148c29b8535105621860be85191ccd20ae2ff919d16f91dfe228864f0ce224cc5bc475380be110c224844f231602ac5aa81910ea627e41df877e8fab17fc696477f9c62388435791010f761ea47158b8f1c5d1d4e5aa81910d5e44043bf8b9880bf110c224844f231602ac02f8b5503221d4c36a8421173227e43bfc07b232e340c3dd82bd1c411d4e2218449089e462c055805f16da06e45aa819117421aa43a989f901a235e407983b91c421dfc55a87d521a62dfa3eac4cd0fa7128c27b477f83fa085443288691ac6241c110813703ad1d4e69685ff0c0e2e945cc85230cd21f9c46146d9822608d202fc4430892113c8c5805f01551086356919080bf064c35387d10d5e114488088d50c9e017c5b18b5d168207fc24a908d0a0a01ec25e84bf13b62c9c6068a9e80bf1f4435788d522021b1c0c986670d4e06e42108b4512fa25e48c387f10976255c3f3881b0db2017c4ea46d98bfe1e045a945059162389a210c4510c9e1abc46a910103261a9c2058505096e12ec1198b7903f61a7c210880f10d2412a282c1b92202064c3338613037e2de4282882b16f514168808b790fce06e436385f710c22df2210c7e70372199c30989070da224548608922837f1f9c0df440b8fce06e46e281bb154e06fe1e688bc8377064c33381fd014502ae51c8a05144602ac8d08a05143e28e40cb86a708a2193c33189330c4a282c3bf89048157287c5118a2b079a12540ff81970d4e184c4b1896508161f4c3ea86af08a244043318a330fce27243f884bb119e2324466891b12b6243c45f886d1036188c210842304361c8c3a98505037606fc05586d8881728ac1e68495032e1a9c20588b9121a18943318450a34717fc36351a18fa2467e35788d4a33b24cc3278450a33706e40db8a3ea333440435186cc981b134c0898236918706e40c88aff181a230a8cbce2b0586340a8cac6710d93181c36450ed8a4643b2827c6a70372413a8c9c1fd20e5464630286c6a31f15f435044e989d22302310c6a50a0618828c6ce2507ea386a8c5c44f089206b2051c1bd01463fba8c4c12d0bfe048a7c0cdd705f23e0241dd0491075461e5a78a1f0cce241c36881dd0c46351c281860516a1461632786c49b8b12ec2628aa69b6b37148c391851eee0c3c6da518785de0c141818db8a30b0bdc17c8dc89b8b371478e8d9d05fa3c226e2cdc51b360c24786518385de0c1c1818f8ea3030bdc17d8fa89b8b0bcc1788da096430bbc1828dc48307060c0e94a97a2c21d0437387e4951b2a3c54684c7097a2a5a546ca8d097e2c82547c4c309761314547517f836e028c839517d8fe620428bdc053210d45e608b817aa2ef1f9c51151098d4a15bc08787ad0b19431e29190c690c3177c29189190c8a20cc43089012212108c03d83cd13be18143c08ff116f545d60de81b9141545ce35286248a9715642a58660a2e31cac3948660a2df1a942c990d10c4945863889160a2db0f344ec44e58d7613928b5c5030c4532f63fb881122d2123265bc1b7153d315e62b8ccd18b60ff465b4c57a2d632f42018c56a2d70fe41fa8c68a2d30c940f051678996459616a848aa2c70ee419b51038372434e1e684bb0fce22f64e488bd0845416682c88a899e3287c4a58b40961b35d4678813d1be52bfe0c881da904313142638afe836701e40eb41ad836600640d6477f9ac644c2062c0c5162d0f4e00b809a818b2c3c58c82430496294c50b8a8b0cce064c35786a7036e272c39287d111aa2c34062910b16220f4c43a4725836e07f433381930d4e440c3128905121e358c437882104410f4e483893487a319942c640c583fa19c480386c1162617ec06890d31629017e25d87f103fe1f9c0dc81930d4e184c0ed885910b622ec413891108da406c21184251036085431183d107a6017c392877f019a031438486d8a2c31c3c406515f874605228aec5cd0c1d456e3b0837d05cd456687a85c483b3241c0ec515781660b9a8aac8bb10b1454e0329098a2a313fc350514f820a08828a5c4c722954536260914b81fe089a8a4c1b7032a076c36688590cfa40766b1901c8e7f1cf439f86f8a28f1d5c37c479187121e4288ac101222a170a8a2c1010441442e100910aa2871e047f8514184f244fe46b8886a27b227444c880b034a44ee38b851aa273444447e51378a06065c49451358be215bc080822110e621dc47989010b261e6c2e15133840a046c118513183fa4072897c1fd044514c62988660a1a7040486946218c4243442ca512d90ca358c47d9119a23208826b6cd6d0f3e164a895c0af01d944a63958ffaa24f14942ea51258ade239228cc0510a31448e02887190a3944860808224a23f148c7f8511d8a3a1c5c2da511b8472046608c811d00611f3e1f287cea23319042e05117897208047f751158d020882889c6af220144462368214a21f01ec0eb510d8fee20422a3c5030d4a151c311510b897e41ca884c1b903b9441e028851aa147241c8515105815e03c2881c6cb0c49440633886c4a1ff1a6c2db50fd91ee)))) (q (q (q (ReplayFast.packedGroup 6 0x337463c83870872139282cd05907594746399907aa39f00fc13851cd8d721aec05c806b02592a2625e84c71511078e0f18182a39702e41bd82e6a39301c403585d6a38f1d6c18f80da8f231d5c39985cd0f21471601f8fe6a0b3416412e51c387060b9a41bc08311ae20da36cc4d30db147063398247125d1b6611f86d8a37f1f1c1f64e678092053473351bd8bc6179c5c851bb8aae1c4c026851ca373189480b8d18a36f19742a681f88c43199431051b59b923c741898fa8a3670b9417580b3066d46c60af816d0b613e161b582e69eeb18442eb4f4f8d661ad4843433d84c60984132833d1f0a3d3c1a18f749f43006c01486b501e934ce38b87191019348e69982ab054a0abc6914d339f420ab41508d329f433e846934f7d861e0a846d84f0b9e560c3c6eb4e959d2a3e3479b82ef1f4d3a5674a82f106063c4a74acf2505ee3df26ecc76122ad37466e88f371bbe0c147d34dd19bb237441818da89bb30c3c1848f249b6f346c74a829f1cfd367e6cf8dd91f060c3c6db4dd985ee0be46ec4d9f9e163cb417e8d9ea35f46bc79a82f91bb946be17e82f71b4d36f67c58dbd061e3c42888d1af222236e417d8da0a2230c0488851af9bc23ce417c8f8e9b83370417e830f1e2937066e082f71b5546b61a782cca357005c01381aaa3530a841528f1c816f08ac05b8122a34f169430651a583d602628d0c2a1054a3c7a8cdc043008e00fc6c15199847608ca4b4c49912d1465e2fb86c0a3230924228518d8eae462e176877aa30f45843a151739b120bdc6c251499e6a37741828fa4a2230c4c786510f80be115a86bc1cd08ad432e3b081ae82571acc3ef812b113143061b5876105c93cfe1338f1f054a3cfa847c2fb1c593e861538efc9f3b0e9c1338e729ea72d5c5c083cd16dd3cbe7a98f9d1f420bbc7974f9d85ea0bec78d4f5f804e06c27a9cf871eea0c1c785433d9ebe0cf41a78f529ebf3e7419d8f5ea09702d448680eca08b41146cf82ef1b8d411617c82f31e3540766db8f75060a3c2a001c5ab00053e6e02781b0843b1aa406a821a8427084c33e821c96831ca43f649198ac20b0c2b141cd968224620e4c7df0e2e226208dc65d039207342eb811b00613b060288e67815e03ba33fc67f0b7d2d0602f844f0892110c355866b1c4e090c1259021143e2d0452d8a950b1a27540fe8ec1200e17ec7338b5116a6140408086310442063c72c4ec1952a287c5a78d470cd2077c80e88589ccf07f42ef90070bf62d445a980d10d5215bc2c7810121ae23c272cc87301a21aa48884e27a19e017a6e2c66b0d56259644c8965113933c627986c4996f3fdc4084b8f891225f6103824e92f3227444c818712cb014c0d449638d161a34245494d801e0a62019c66d0065248e30a86b30fee1a8248dc5f101a2373a48cc44916ad24561a28e9892271b943a0490d809e0144318410b8406042a467c9010c8915ae38782c48217042c088c203046e08d40e6856a821b04340888030919b08fc26684f69193133410384889187081c11a41bf8c9e19742b3405f8892017c0df8b569087237442148c1860e3c3a45ec6ed0fc922ce459918d07f60fdc73b48b39c463b042008e748407080c0e48232837f06fc02f8a6e8d4744fc283450585de3e6a1eac4cd046906fe22781bf00be110c5b78a3b175213140dd41bf80be462c227844307aa22cc28284f316de12945c084bb037d141602f8ab71166113c1ea805f117a141411f81b9175227ec3538a730d46216c3e8846d11e6203469b87691702235435a8ba301a2085434085f10b251416221918b00be113c1ea88b30a0a13dc1dc8b190932389245ec44300be2dba45cc6b50a431de44084505896e13b426681bf16ba125428241bf83721f9c0df8b7f0d4629cc29085049167113c02f8a3a916317343064861809203ba205c56f0b85017e8c5844f0892110c02f84f509e613b4205482b89d2445a3bfc2d509091d4e3fb84888d9b08241f6440b8496090c2058a1f16aa296c6788a9513aa1634353819310b2216c0fe8d6308da088410a8101026a03440998b5316a217dc727440b8496090c1ea86af081629b452e8a051486466c33387e7098a076c8a48e5d0a4322cc42c440b8a42163436687f70ea61a9c539885b08da34dc2058b5c8ea72db455a8b7f098a06fa366c58d101e20443e887150fca1f1c3518b6d156a131472e8e5907ea38ea351c6a70d9916360dc8cb68a4328e45118a0b134e1a9c8ba81fd226213144398e5d037e11b424c8a2b042a03143fb80d110221de451a43d587aa29b40ca8a0487ab06440cb8a3881570734865405f8886112422780ab00be29b452d8a5d0c26199c0dc85210fa21abc46a86c72202298453383cd0fce12ec21188c107aa244c491852300f629ac2ff89b08a4329b452d81950cce14844d88421232a29a453386a522e6241447d858d1a5a177c2ff810f0a6a29aa2c6d19514ce148c3ea8a6a8a4306e45368a5b032a199c309852114ce01ec0ee885b1066406c31291730d4629a436385f714d6148c3f389188a4329b452d81952331017e2218449089e02ac02f87530a42444c33381930d4e18944878833211e2d8c88789da8a43110c224844f231602ac3a9805f077e4654210866703261a9c312890511f614845b18b670a6e1f545b545378bda15bc291894c8a43) (ReplayFast.packedGroup 6 0xd7c82d428386ce0c7435c86bb017204a409683bd00ae138c3c9841d17de1c8c141400987e60c8413f883110fa414c13e82ed059a002421c82cb08d61394601837719a513961ba837318150b2e19c82cb0da510e6645837519390b2e17680ad04ba0b2c3a8845d20b21394231832b197610e46684009867220c443e905320ee0bb43a787550c4e0974004905b0da71b4c1b9836d17ed1b4e601836f18e50b361f9832104fe20c443e905304fa0bb435c86bb059a2f9c6458add19a6189c5768c02859b0fcc190883110fa414c35c86bb05160ef42778129059a13863c98c44859b0bb4166862717920cac3cd8c08859b2f6c195879b19310a2e35d84e109c509fe13e832105da0fcc35c86bb17be3294654827f0662320438f887d20ee414c1458add1966189c5fe80af025a01ac02b8c6f06a6416a145c28b19660e1c1c58c6f08d62ff2145c3390eaa189c12e8bfd00120e1482d8c6e84ff09f46548bdf06420bb41f9832519621c1c139887d20ee09fc19c837f06f20e045fe8c6f1966017482d427f87e632c438382731106147c0598ca520ba32c43ca879b196509f619082ed07e61a4c34884b704fa1174245848905aa0f7413f8bdf064a32c438382731106147c65283f3093909fe18f831d04fe131c26186bb14ea458c54c427f8d7609fc26286d314e109fe55e9163164509f619083f3059a09fc18f831d106221f483b828b0eda0ce41b2836917ae2f2402e827c8edb26ec3b684c71652458c5e249bb8eda1aec53b916315411db635d84bf097a2f14369d16315210a2e35d8a8f083a0ebc25d829884ff0b3419082ed07e61a443428bdf064a32c4383827310fa41dc14586d318de09fc20f8ca10822204a13fc33904fe09f4391805d19660e0c5fe46d385da0fcc1928cb10e0e09cc43e907705160df440c8cb2877713144eb42998d76477c53b428b81660bac3ca86e519660eec63791cd17fa0d845e2829905162a3214cc43f05310eee35c86bb0e460d74140805700ba04b45fe42cd86420bb41f986b907762f7c65283311902118438f887d20ee414c7f58cb30f260ce416682cb0da60024056828117fa0e24637471f84b2195432b86590c920374138874d1956010c65a85ab217a306a1ddc32105da0fcc35c86bb0e3e1db4418887d20a626ec5f483571fd6189c5e28c01077604a25f4cbe90f3232525f4cbe9057e2f125f4c35d06c231b42dc8bfa978b1aec56dcabf097e29c24ddc2ed20b23fac5ed832b193120c612c82ed01ba09c4139803900861c04385870720d6221c1958be9175a2f344188bf08edb0bb41d783b10e9e1db443e82730e0e2b6c82c4887978a308466f8cd5106318b48dd476d8eaa0ce483b90530c4e3fac12e8c0100120dbc82d8c708e9f0ecc17686b90d6e2f6c1958c990e0e1d3c139888710621db42bf879d0c1a324238fc32107e626ec5fa871f17b60cac8ea4c5f80ba0a0238fc2ed18be03e4235835515ba0dc438f832b17ad1c7e38f875118f1317e35c86bb18be475c19a8c0902a20ddc09451d78d720cac5e491ad86ee1e4a835ccd906562faa82cccc706562f8a62fc2ed0ed21d4456e833906e20ddc38f4bf585da1ae435d8bef193a336c665832b0e02118466e82730ea221f482982cd06720d546058aed82a204a24ddc32105da0fcc4dd8bef193a332c195846119ba1d44383827310fa414c16691ad06aa31ec2dc8c0a93771ae439387930f1a0ebc455c6dd0e851c7e38f8c0918022fdc3838461235a20e4139471f815a11ac12e8c79112e1c1c824827286431a4c3488bd50642313c38f88ab18be31945768c53075e0c9c1d9837506ee316c2458c5d17ea11848eb89ba95db40dc1cc8aeca06f1c9c35c87570f19317e4558c4f0d721a4c3488c5f18ba40dc62983af064e316c24584610f022b7a81bc77d0d721aec1cc8393071e02bc03591e50249317e1768c4f1156317c3d48c5298bf0db481b872318952bb62598330915722ac57691e89157313c35c86bb095a22ac1de83b902521e4c5fa8c6506b247644dc48ab989e0bb435c86b70d76314c1988add18ca1d541a088ab02522fd405690590276469c62f48ab86821d5417686b90d7604bc06f9059075a002405688ab17ea41ac096806b1896416e391828095bb1ae43c944e1a3b6138238fc32117aa1c7c56e844b15ba2bb62208aec95bb1adc35d8add20b52bb634986910d7624942718a8d094e122a546c6bb15192b762248aec8e3f0c846278bd50e3e318c8f6832d08921a44349916715ba316a576cc610caa1adc35d8649184a093c0b3815f18be15a45d8853f15d92b7663086550d6e1aec324844b184a13b41278c5d02ce057c2308c5f0ad22ec429f8adca3db47ac35b86bb089a416a8f5c6b715cd1c7e63087690e3e316c19387b118a547a635b86bb20b70944612471f989e0bb4349869109220cc41d783b10e3e122c62e8adb88c22b6a38fc375206e1c7c632503786da0dd41b98c4b18ca2fd481b905b0c4d479e22082508f2f1ae43cb51e5829e30923cbc7610e661e5a8f1c6b90ec21c9c3cb432197aa0c9419091d4a3c302e43ca51df898a2b528eec6b71389476e349869107ba12328ecc6b90d7629c40808ac2a3af1ae435d8a7702022b7a8eac6910d0a20428e9c0610249139635c86550cae19643248bdf17de408c1ba87928873)) (q (ReplayFast.packedGroup 6 0xa6c21e842f11022c8c62e82ab0552333c3cb8bbc8153138400486bb0152329416884e319522ca41ee8cb306422a3a168c44109c202a453f8c3081531ae43c98b39176e0bb41f986930d22195432b86590d0a1924408880f063e0cac208841909162c8c65f9023183e322c65c80a904221d5423182d120aa127a5dbc6910d0a2eda59cc6910d0a2ce45dbc28b063e204259cc6930d221a146698b230912122c208831f10252c8e59184bd1521138635c8b39176e13d42704bb796721ae43c98cb297671ccc1494b39967230c4276881919512ebe4208ca896731ae435d83bd09d613d40948bf316720d8461c4b398d721adc3c08b388da702e43694bad80d60a421a1c34315212ca665486930d223204245846116471aec54884c715412bd65618c6f17720a7c6294ac395860a741518bb095872ecc1548c4a95231aec2728881151f2a442628b2294ff1adc35d825091031a4c348888093af316c652829d18e11d36396874c9383019414a488789da30c4612829b053a0aac1548c2910630a4c148872d00ca2f0a235c06505210a0e141846a8f2f019421cc72d05290f761ee833123c61e5c1d643dd8d7240dc81983ad875a0f7462582ab18ed0f76152829d18c10eb66298caf054231ba004c00908720f741d687d70d721aec1de84ef0252221c5f9883123b1221e35c87930d7604a44dc89b31382221c0828c0a801310e41ee83ad0fae1ae435d8009025221043c989d7188a056c3df8cd690ff312c1a38c64908313b46184009801210e41ee83ad0fae0bb41f986b910fe275c3c986b90d6e1aec4208a7f020a2bd24ebc6b9110f1e0c3c08ac290ff13b45f943dd8fae11241ee4841908232ca1eec3ad0966002417683f30d261a4443f845d09120f744438cbf18ba26ee56591ce928704c402c8080910f1aec4438a71098a2af2443c4c7098629d243fc3ad0fae1aec43f843d110e2a0435c8ae315b22bdc3f887e7222e1e1c454c9591035221e35b8ac690ff2f1426386bb097a29da418c6b90d76040c07f8a7c875b1f5c259800901860ec4197883105ae1f5c1d8833900120bb41f9887f075a32a243fc4ed070231143d48c30875b1ae435d8c5d239e21fc45490a9075a300c097813d024a01845de484198ca302c8e78943215120c63eb84b30d221a4c8b3843905331aec21e8299097612fc53a443988921f5a1a5d03707290c86190834b08710c861908ca8889b1adc35d844d04a11f5e35b8b8c8f631c2c3e287d68edb1adc35d91e68e9f1adc35d82528e9b0a54391c0250df11c7e3488685101d1c7626284bb1541139635d8b29097e2a4221fc05b20b510e619c836106ba2ff48e68c6e86430ce41a6834718064734639427f8e660a5213ec6b90d76055c094427386aa02b412e400989660c8417683f30d7200241cc827d04e600e4138887d10fe41dc454827f08720cdc5f7903717d61c8c19c879288730bb4004827d04e60fcc190803904e221f483b887f115209fc192843906721ae43c982ed001209f413983f3064200e4138887d20ee21fc454827f064a10fa21cc3ad0d721aec0978137087204a41c1843f8f6a337221cc4e5181509fe03a839904b20bb4198832f04fe10e438f9037058a1d343ab90370d721adc3c6871d087e23643de8c750b4a30a40b3860c8e9b40dc03a86b90caa1adc324874d23ba03a40a781530ad230ec8de8af48e9b04bc0a186bb0d7202bc09280570eae1adc3c6871d050231d42d288b08e3f1ae435b83ad025e050c3a744398d721aec21c80af00d6049409783ac887310e46058137075909fe35c86bb06721c7c057812d025201ac0a78c29067630b2139c27d00120e6419083f304fe0cc4139832e8e3f0ce435c846b20661c7c5fd833b17ed1c7e19f834518d911ae64e833f181509ce1768273193a2f1c38f82ed0596302c2358c7b00921ae435b874d19b61ef43a7d1a719ad1d3603282bb013a157466b813b23b90b2e35c86bb059509ce35c86bb206e09cc64a8bc30e9a0b2c603474da06e11ac21c8c7684e71ae4380827310fa414c3a68bb717761d3c5d7846b10822ecc2309033070e2ef23a7c6b90d6e1ef43c980010b4a054c458474d8d721aec21c874f0e9a0b2e05782ca8e9f1ae435b85a502c618323a6c7bd192230142358c7488731d5c35c87330f1909fe13e800906420bb41f9827f064a2fbc5d6903717d61c04139887d20ee10e4391c72317ae0df43cb47238d721aec390828100ae01745e480b9070604b221cc6b90d760ce48198bd7068a2f2405c843884ff09f4004839906421ae435b833704fe1c8c5e38cdd0f621edc66d8cd70aba058c307472386722b72369c6b90d7610e6030812c84ff0bb41f986d3087209fc43e907709ca2f1c38fc15f18891b4e17683f30d721adc21c827f10fa41dc2728bc719ba1ec43db8cdb19ae157430744e58d721d843c98cad0f1a0e0c38e8727087e1ec46048c5f18f110fe63b8c5f180d10e635c8cc719961ec43b0878d0e4e331213fc25901ba09c4139874d00861c04383827e859b10fc27142cb829a474a141c6b90d760ce41a08347069a31b45fd806b015e04b213fc88719b109f63d4800986420fcc32a86570cb2192413e827f106221f483b8009063e0c745f6902306ce0a0c5eb87970f362fba141c367063a1ae41418bc905961e4c5f742cb80ba) (ReplayFast.packedGroup 6 0x1cb416882f106060c2c1f08297189e318c01282e12075195e22691ea859b0a140048b0f1082113435c8ca518a60bdc1888c81196202cc8b482cd06f20e04659865715ea1e045724657850a002458788410da62362166c28500122c3c4208c53194a0c44658871d09be1a4c3488489081e306c32a86570cb21a143248411113a32d4166861f19562206028871721351c761428009161e21044408ca518a60bdc1888c810e3a32c2440c28500122c3c420888118b60bc41858c4f0e3a318a440c28500122c3c420830305de29fc643871d816645a455d84d51101137e35d84df0e3a297a3a7c009161e0a143a788d8889b00245878285089a236252fcc5d197e0c0c65446d38d6e1aec0f986d290433074666861f19810b3635b8b88850b0b3427582848d1f1a3c342855d14bd0a1614282cd06ea0d9c0048b0f1506208252fc5570b6120866658c9d05ee3192166ca5f059a0a140048b0f10420dac6698a838d721e045c34a5f859a13d461c42cd859a297c35d86b71555297e16684b70d6e12fc52f888116e9297e35b84c516bd26ee20888d4859b0a141db84b70d261a4435b86bb059a2204245836b06d22adc35c86b7098a2da44ec87810202302a166c6b70d760b3455284bb087a2a72166c6b7097e131421e8b5a85171ae435b91a6850b1a4c3488285051612dc2458b23087a2a32145c2cd0d721aec1458c030252056461c42cd850a0b3414588219916297c65f428b850a13ac14542cd80122c3c27582851916002456e882106b2334a142c00907e60b348ea91c70eb62b7417282e708ba220400f80b3050a317465f8c0319a62f9c187882106be31cc148829b1375208656e8cd30d721e045824285859a208400491d50eb60b9c0598a9109ea0a12410c0090d762a1c5418821097e22045804a8780121aec2638a8711022a22543c6bb1506130c5434a91859a00245d78b731bb22bb461c8c4517e60d845484b7396e62ebe004844d07812bb635c86bb15d90b3600482cd09d60f02166c6bb09d60b325b9c009050a2c3a5acc0b322d12ce6349869116530994131848c95871d9c37c48d9986230dc1818c2484b7096c46c4aa982c2454a520c065013128965128c30893f127c52044e18d261a4435d8489091a10bc2704aa184c60ba4377803095330bbc62d4a8f803603d253fccc7194a0c1c62d4a5f85ee3172503c0b305c525be6128c41060e30c2142c28517a1234621788878e5a0a4a43fc7c5059d21063e18bdf17c60c0c5ea47c38f86314c1848c5a8f870c141878ca48edb080483944e186f2138a15dc2bb09c11c8e041883511090d2e372877a850b30dc1878c2481530af41e4400981520024142837507620ecc25986b90d221adc34288110ef218343a78c450f4e30ea16bc6930d224592142c4b30d221a1440882d7050a02a400483b109661a4c3488685063e122c407847b083221fa16bcc39050b02a400483b107661d3a004c00905360d2c4b782d715860a1424f449b97760aa462d42d792de106432c8693082206341a5876d087a12cc054800905360fcc5dc8c531482328460d829f0e2231bc420872d052e01ac00a82610302314c65282ed1952117c39182d70f860b3c849887d11a20f6c24d8cb10422221a391c331206e0e4a16bc2d905ae0a3c3918296893f127c5e182a918c1127e155849e910f0c945ef471f8d22203a1a5c4b30e3e1db421e84b300120a6c1a58ca513ae316c270888686971db4225843d096602a40048a07144a13b414d86b70d76093c0af816d02aa0cbc19b834b075a0df43df87a919ad0d2e270834a944b0a6c612829d055630a42708c3c940f106432c8693082206343b6844b087a1a4425980a922ce00241f98ca118362ebc14d845f140e1384637841f16b9281e629804305360bb41d68caf04c21c04512827917be220c108851f093520c62ae809c8edb1db452f8a071062002435d8a7f0882137c61c4a7f8536116453f842f187129fe614829d1849297e618876d940e20c435d8a5f0eda32a252fca071062002435d8a7f088207cc26f8bbd05523172128c1ed04a11db63b684de851f1ba414780309483314c5dc82ad195d2896024806501320a5c06f8d64940f1a4c34884b301520b5424684110e3d260e396829692df12cc38f492580ca01841c8488785563312418c4b301521a4c34884b722ca1c7425b8831096602a432b86590e3e10443f087dd0876098414686f91fee0b64198487f8e3a110444386bb14822aa443f8a06910f12fc52f8b73144a21fe0c98c1090631aec4c184bf12dd1c7635d871d0d762a6425f8b588f2f189c44b904907b5138639683dd80ca0a5a054c4b301510d0e35d84c7097a2a82190c8eb208d02a6054839900120f741688321087a0d0c14e887f09c11b4e0af825489c31adc5964343801202a41cc8321087a0b4456183dd0d6e31ec3698b2c86430024054839905a2275c17686bb06860a7419084e309c10c86054800905a20d0c14e839913ae0bb419084e08da70d341a08bf70da631b2270c3f30d261a446398a8d08ba122424e8411081e234c63e8c1720921c2c02182788687002405482d10d261a443428c4b06860c8462e8a8d0912104440743438d76138c1a1892486430e6444342d185360b4414982910e5a01941908c61093f0abc5d8432185360aac154883085a3))) (q (q (ReplayFast.packedGroup 6 0x64c31250238186408a832c01b005a06a282ec4b3161d416e24b8f04a0b31c5c843505585f63a823bfc4ab0efd40fe1898ebaa07b18c485f889c8b6b1ad407487790b6940ee0b9817d0bfa04b202ac675034a01527bfc3b31efd40ce1d98172a04705cc0be80f90bbe170280ac7e303313fd60fe819122fd1f3e3ed87ce9fe30a8c21f4fed84ca098c2424a2f8c0628ba7f5c86f0439150e29185e10a85354e0de84c11aa53f2e0de84c1202a09ec81e485f83ba217c8234fc5809e06aa7e0c90310f608827c7c75b08e93e1e0db900304413e1603080309eff0b541974f73a23a16c27adc679043114662d085189e93012c0d54f078c0a09ba782c6a901aa086265dccbb044937660438bf702f117e617084848b6b15c42fc85b49baf1c0413c4a25840228926dec0cf043135960358122894f129c3bf4511921a03ba02ac511128e243402a4d398bc2447a698c6510d4128be074817c9343181c137499f933e17ac2f98a2e933f267c2f389a099fb04042b7912d0431337e0e28c6c99bb15bc65f4cdb8fd6429266cc7170a2d335e3f087dd0df133562f6903e99a319c465c451b99a2146a2bec7650af90666335819899a719c429285fb0ac5137627e84dc99a31c5c1984ccd8fee122c80682e10ef5331e4238146998319ac4868c72996741c46594cbf8be2034c3b58592997740d40a34c078ade04042f28c07044218f448b8872997317ec36047418e1e1d0265ac56f17cd028e0db80a31fde24261fb89088817436428441058bc604142054cb39022203c3ed8ff6923f240448f48e58ade23ec472863d1fe132c6007829697f71ba437987ed17f532be37086e90e812aae37484fd0dde13fc5554cad8dc61bac3a14cab8db645ea507c0610245268e507807d134532866998516993b10443f24c998dba437264ac55d0e9132462fe917899170dfc67e4c87815e048a640c18707dd31f63f587e91fed31ee55d838c98f31b8c378877a98ef45c486a4c7585220a4c037800e98e719ac0cc90bf09c131be05f82ea98db14a45b44c65a0861a82631c75b05d11656131832e8b23164433c859496b712fc2628b5a98c3061c2444c5f863e258a629c0ff0746051a1ddc4bf0775313e0308098989706dc8a246498c921a82622c7150e2e18d261ec75b05c930ee16d848a98731ae42928b68984302e41ca414580ea051260fc06501393076837874e98371214214838e982f17642ee85250c2122f636e88bc981b0b242344c0b928e07e2205c7850815302600a80170245301e2b78101044243d42e04c0587de10ea601c7eb0a5640b25fecf27177a3dfa230c4611f263f142318fca88c311847c7845f1f0d118623284611f812fee27e86170cc12fde06f80e500612fd633781a3216514b6296860897e7375c30f8d7c97e307040c64bef838a01ca5f6c64b1fd92c166aa82af1f912a360498b0515192fae030804901392fa62f885e313e92f9e30986a5122d022e0e2808b03f1230e26c88c297c713647fa4bdf846a08dc346918497b717f487346c38ce217ec3614bd7839e136c11b4bd58bfe1b0c325864f0bae1a741184bc98d4a45aa5e3c6eb04c2098c378878d071d1d36130874c95ff1aa4832465783722bfa2a3c6650a8d043e332810e89cb1d6c32b428f84c20a3a1a1c34309c92f1602591a49787192c8db4003865a000a5dec2ef23012eee0de914c9773128c8b34aa985662aa25dbc6ad232d2ec60e1919883c7018c0f14baf8ec23e125c4c23f1819037612c80dc91c70c7c47147cb80821f2a11dc1c30475138633584e096eb19cc8c8450f8cda143a5b9c7f7095211ea11dc23b12652da630a90c88ebb1a8405d875c927f15bc49f4b5f840e1aec3fb86b50d412ce61038230964701ec8af4b058dd21b843a14b0189f613fc83c4aed8cd61aac44c4ae589f613f437486e10ce2181c2b08563012a1d0a490c9211a620a9c1568f0695571e3c2ee4a998d3e2042548c43d0fc924866b88f73053e3d223a7cd230e9e248478282a91a712a3627d84fd0cea159a544d1af1b792a1e88883111b812a0e23e86a094ff17bc31045058a0a3cb2512c4bf2241236604986750ac51d3e6918d4f1e4a0a7c7ad471d83fe126a10bc49503fe085a369c99b0df1195e18f877a8c53388c1fe8e1a8a6b148c35486690a06064c311810f120a23ec29a44e18d5618c224dc6670c51113605c876123850a0e1418c8119660d645fe42cd859a11346438303189d11361788a98859b329462982f719010b2e059916909962aea14cc2cb059a0a14004844915720a6427688d885331a1434882cb059a112414280091572203c208869314be122414c42cb859a0a14226844b087a0eb457a829b09360b4481b88d910820b2c02482d10d261a44276815f14be0e5404c8a8d003e45a4245449b80120a1422682cd089610f424d8af4889b0a6c142844d093e137e3969186889b0b3421e844b089a0a14004849b8d22289423d80c4889b0b3421e828505a2210414d849b089a0a6c166804900ca112c04c449b850a0b44420829b059a002432a8649093601240b1806505760a5c36d86e50896027c2b085ab0ef5126e14d8285089b127c1f0c72d21a90b4653f82d106060c4465842d198a60c2c63142cd850a002458788410e3a137c2268b39059a195c3a788d902be2bd424f849b09c2) (ReplayFast.packedGroup 6 0x435474b8e990e92157446bc79d1d2520fe39489d31d22435474b812f02ae05840b78def1b0e3a4c05385870e0a1d2429985071cde235c189883f01b1268639490d50e860f1c4d083c299570afc15c8e8893a7155c4e949cd827616f44e6491599563af448a8dfc995732ac1a6835f1d1132ae6f983471bdd322e64587a70f663bd2645ceed0f363baa219c4330e520b0c63bc7430dbe1fb262bc2fb07b52fbe0228e9f05063aba58dc32907912c0e00f8017013920a64148e211c360a7470e4829905239dc1088d8490530fa41088d8b053a361a1f4ceb3053a3a3212cc82904b20fa420183f51cb520a64148b031e7a0ffc7964b0387ee101479848299c6e38e41fc8e4087d3096472b83fd1cc10966203840107f63f0a065c01f002e0262064d1111b820c5417f8d9a818f058402490268027101c30f82590e1213e40648279018e004c41488d710aa425c06a819e818f031c06583e9033d032630f84f910fa220c442881d10aa43640cf80c9212d06760c0819c8ab315643a443d98f8a0f6244dc70b080e010c13b4845815a189c083884511352a363808276945f3b04733856293a71c4c3a349458c0e415a498c247178123863348b02912704048a98cc68ddb09245e046c99a221eec68d45c391f6358c0fe90a88a5317fc2e144138302187c3e2819d128a1f621f4c8e10a150a0e30f87c5126104b64ee916d13a504362098fe881bf024c12283bd021a112c1f4823b094613dc26580df02e62b440df903a81bf0fa412283bd094613dc2659195025a113c546844508960a0c0868093145e19d407280df191606c40df81e517de186c0c28afb197a1a1426ec74f22e2461a0dfc015004206c4045412d87d2128c2278a8d088a112c141810d048a024c1de8a2f0cea1374096808b03f207041f686df0dce1bb40df9087065e3dfc00b8c56825b024c12283bd021a0a0c225844f151a13740be85fd02e60fa4251823b088a28bc33a81871fd21b7c373874322f6159c29481b1002e3dfc09644dd81ca2c6c64543e988960fa4122919516ad0fa633a8093048a0ef4517810d089e11141418a8d1126322c072844b036200845f781e50d920fa48ca84dd1712042c2738b6f17023d4c5378c77167d13761229195088a137455b4c8b812619d404581f903822fda63bc49504f63d7226ecb6f1702137453746c98cea091422786c915f5224e12283bd096213dc0498245077a05cc2588c8a87d30fa4449818903f12fbe14b8cab17dd315e1228093207608ec1754bef800e0a5c396856695a302e419749a18e2212c440644dd837a434a141c10d048a024c1de8a2f0cea1b8c375801b005a113c843844b037e06c40fc41bf81261d0c0df410d81260ef4086844f048a268413086eb0dc625d40d3c7430e9d0436086844f15190436122809317ea0ef4517916b01ca037c5fb84dd0116113c28786b322d242f408683bd01be19d404982450116071422784b10d6628bc2879169217a2b4422289a10c2a0a0c0d38ac70a9e31dc24f8c7495a30cc440990050fea0baa141c2450116024c1de8a2f089e143c8b490bd096219d42228615064a069c0a98bef18ea2ecc14141a78116069c0e289a101262fd430a867502f615a403590d518ee1b9c8b88ad107da315a086c4b101262fdc07280df09ba04345f7828f21c945e605c82eaa2d7024c12283bd02fa181c0b986750d6601542588bf50c2a113c19b832f017200c40e2806b15f631de57a8c770e9d45a604986750ac6159c0a987430e5a2fba86dc3a11ead38f605c82e29b57186c30a81b09817202486d48dd8cde0694605488b80b200d409880828dff1bfc12d850711ba222a645c33719160cba575cdab15d5374e31d86410a8930861728c2105d11d8e3b182e881af007c14a403d807a084406b4da580ba0d141404041a33601046bd80451b49010601e80411c7936ae6d58dd306060c146f04dd39b56374c18791b49b570c4418983071b912bae6d58aeb1b3a0c548da4aeb86162baa6d5cf271b560c2479c51679d0a386c30f8e7aa2cb132c26a8454a1af1d8c172485183220f5a0cdc8510335429647d8d63214935b60c281a897ab435c22a45c3822a2f5412086890d1a175c32e8230844315bc2f281010d5203440fe82210b8621cc43b88f3109a35b27b5c4c304f63daa3b2c76505cd458e0c9917ea2bf064c1eb515391f6358c591510fa21e11525eac24117a944561049114979319945e44beb829a2faa045c675011531be3b28c6ea27b1a9c8dc504b8c2a412a884c5e7221144de359913c9efb0c0c7be48158cca44da2f1cfed102914d62f18534a2a314ac2ee4fc188860284000463f8c7e206a6d0c10101fe2cea2e1c1011f82170a575c30d1b41270e4e1807b15d545364e3807b15dd44b630d861907d9449e3c08b3aa14314ac2eb422791f6358c0808227044a19048504565a0b21592890c72f0fd9447e327843a9c1b03fc706511d8c2e454288cc6190fc944561f18bf0a1bb1de440948e190aa2382698c5711a621772289c5130c6143261b28484a17f0284859c7490e9d2c8e08091150c821712452c0ff164517d62b885f5224d0d8e1128363114a21da4a0c6f90ff62502854c56f214b040488c509b9ace3d0c14f8f6ea0f314ac3304fef893208724acc4c103fa3fba114c959045141ae7a7880a8c4b)) (q (ReplayFast.packedGroup 6 0x22e30b86190d2a1a5c561406f80de270c03f807913d101be4d18a3080af1c4c28e40378b0a14ec2834013995609cc2098013014a015c12f872d00de0fcc01b8293052a10a473a88b3080e13c4766845b0e22022c3a3403786e201bc083872d03123094741881f006e1e7473e418987e6041c39684070802062422d8453038e10a461a8ecd0e220a0c3a3418989e222cc61b819d1db101be083872d059e0aec149898306ca0dc403783490e92022c22c84f1050a1d0c01b831b0e221e6c7418ead1a3e3be47738eed05f614ec0c443498e522f52167c1070b721cb42148435186a39d46fa80370636010c3838ec71d8a16141678295003e0194689853b0a0e436444283db18ae1e741768e9f22b63b2a167c36506e23a7c76582fb0f2d097e02b80a504be3a2a141c6751786198212fce6f008610cc74c8c2718521d24299819d1d36097c0c48e910a9e235a12fc2ed06220bec7468e8709e2103423784b4833b1d2438890b508221f1c3a191710cda1f920c4c7070086102c4d04057814a015c6148c271cde3a2c74b80430e1e1d2486a85330dce0a0c7468401033a097c74890250856062485a83f11d36117438582791106147c167857b1b0d0b3e19585ab21bd097e021870d2282097a141c4f113a5097e28482870c3a327474d419d984e30a417682f7061e437c7438d8715761fdc2408acc820f1cb430d86190d2e1a64619842910460a4c89683f106ca103424540578b721cb44298e811d9230fc6208dfb008610a440f82bb0526260c01b831b1a3a0ce41b283710042015c7758ee51d563bd483a853b02721c3405685bd1dee041c4218286814b386c7118e1d0852029412f4013995609cc20980131c3a067412fc8531c5906766078c110e5a207c0ce80371c521e74717874304bb1b743c7419d981e3044396881f06e238bc6078c11006e1e7471440a58b7237ac6078c110e5a207c15d82931306340c19c836506e2015c70f8e2f006e0bec71481390b7a2112009ccab04e6104c218872d218606742dc872d0302097c3aa8013188e3a146ff8c49103e0c6c02187071dd213e401b8eef0b0a097469080590a76141c46d90d92126207444280a5015a0f6c75782ed06ca0b8c149845d083a247212ec72d05760194217829506720d9440140378a961d22009c755033a16e439681810e06004c149829511a2107421a8015003e01941ec88b52126436443e825d006e0f6c17688ab05cd00de6128c231a160c6c01b91671cf6142c3e5857f1b0a0c7407a425d8f8a1d540c083cb04ba315c6f68e7906aa0b3a12ece71185a30ac22f831b1d420d2475240138e061f142dc872d03020ce41b68365059e09746168c2b103e0c6c752861f0026107432d4013985630b4396881f06363a9402181811306005400f805700263624141857f0b0a3a9c0b480ee903f193c21a84ac86932fbc2bf858b0b0a3624753832702d203ca12ecc570ea20bec43e9053069209740568df8859f37b473c8e710ea20b3a401c7551d0a3b8c7578c5710720d223aac3fb07fe3a1237dc6850d22202a0cec81f0b721cb40c086fb0e261c443878ee51dee3a046fd84070f8a067419c836d06ca0dc476f8eab1dea1d54167c0ad08ca0b4c84882ce833b101c30f804503020a4c14a841d00ca0f6468e88b521264364416887d0a12067403f889a886332ac139841308623a3427888031d2e274e194874921be1b545c648039956104c737804308661e6c74c44319cde0fec02187490a6610c437d87130e221c3c7488e9b1d2e187c22f913f0a1110c67378491079610c420d804308663a643a4879b1d2e200c8808b8d09d62064747445f86220f6a218ce6f07f6010c2198acb083a3a646138c2907961e6c74b874921aa14cc373845f123a22d484990d910fa30bc385870d1d363a443f29025006610c427289d2985f09e4176830f21be361c2bf85ab0a0e3a4222fc45d08be118c74788e31d0d2b2e22984eb159510ce393843295973a3c40c8e9893a712442428b44903f1cb43a144ad800e0a5c0378660882738847398e890e5a09cc6558413095a0a5c22c872981161d22256c72d186230bc39444139c4239cc744872d186230bc1398cab095a104c394c41d086a10a418d8eb11d6e1ca48618ebe8e531c340c083fb0c3e1f1432dc81f07b1104e71080430e5a30c4617829708ae008403781d501160c6c3a38eb70dbe1bec38883ed1d7e3ac42038412895b388473980431d121cb46188c2f04e632ac21e800705760a5c00a801f00ae01ac037866106363adc32d84ad082e103475f8eb10302004c6c580ed0ab205ea32dce8919561cb421e829700421d0c75983f31ce6388436f87110e1e106c75d83f10622117456583da894f132c253427384e632ac32d440b910a187c205465b8e5210dc63b42739956387474482730cb5268620383da8cb7343401b872921aa3a5c32d864d0e921d0c29986fb0e261c447378e910ac63a6c203861f0a12436444283db05da0c4c1888d871d1a05a441fc4f1079110ce86a8e970e921d0c29986fb0e261c447378e911d36101c30f850921b222141ed8c5705da0c4c7438d8701662eba139ccab0e523a2486a8e971c3a274c7488045107e26842198e8f197a0ddc1b58def0e921d0c743855d0e221d447498e6f1d36161417d909720fa09ca65eccab0e52) (ReplayFast.packedGroup 6 0x1f9c3f889c90d9f1b3c40d410d8f8e043241fc1b9124d20de03f8d049057012c87c481d897e21423ffc3a301a232ea3d8c07b0a46040c2f48149208217123cecf551c160d447bb45a783fa199c8b144e9837240c2205d0b50815119e5e2804b21ed104e6a984e917750b4e0de882b084507763f186b30b4e18d489d84130835031658c80c505a6119c55c90cf14a62c3c357845116ea440436386630bbe2c2c58b8a17162206e40c9807f03ba216c80d8bc9162617dc680885f1629151e03f81930a8d116603f90ec818b119c587845905a603141248b18818b115c50a857b0189116623382d303aa115c22c80c50af62c623a8c0792119196e470900122150b4e58784671632111450b843d15721abc1698b150e0a272c03c8751018a0eac32d47518d5e114436391010ab234040508d1a8e0b092c8d142d38d5e285c58487050f020b4a382ca1716122ae44e580790e0a2a2c0db8a5303fa06448a2900103ad1c1655c8a17139601e4584889d0486294c338866b032202840d68d0285a7092c4a290cf08422c4458b82d31625196e86788d709ea02843a48d011a9d119e2338443161d18ae353915e88e31aa440e446788ce113c5874467963211c422a910f17aa433c810824304962a2c5858a1714a6272c2629175032244bc0fe846710e619a42368b111a321804589447188922c3a233c19115160f060fe917e860318e423342d3832a274a13fc05f09da433a135c54f0cb500ee1b8827e806f05a41354013806e11c418082f500261da41768c35007639cc6c28e7b0f621ebc73e826b8b4203ca01dce731b0a39fc73d84f1057e1c4c3ff8e7d0f3a420c741403788e20c0417a801305da18ac3d6826b00761c143a88e731b0a39fc27882bf0ffe39f401b88db20a60f241e08151067237b4056879d05a63a0c22e83751cf2119444a8e748fff05a41e4426b8c5611c418082f500260bb47398d8504d6342a3fdc66f11311ec60b487af1cf91bfe0248161225518ae00987691869166e29e803b0ed61bfa238c0131ce10a1e022828680271da41768c11060e0bec1898e9d1b12004c687826b82c220fa031c06303d202620c3c09b0103007c0764013860e0bec74e8769182213c40098c29062636241768081057e0f240c381690a763a9a0c3c0390e0e0f241e08169030e3a9c14f8e8706e21e747564187825e05440b48df11d4e016441b803681031da42cd401385da1da46088c2f060e0bec1898d8900263a740408c2709e2061c61984071136220c83f826b081a1ec474f426b913621f4849840705f60c4c6c48c2d0ed230bc60882ed096a11743fb826b1d3e11c4389859b8f5a308a135c18110fd061e0288c2d0ffe201c05a80f50b421ecc753408185da1da46088c2f060e0bec1898d89002602040ea8e9d185a01442788415096a06b46b688af0fee18ac831401380a213ec74e8c2d055a0a7c0098ea91d0e1c4c278841504c21cb425a859b0ff641aa040c2fb062636240288039060e3a74383876905da2a1470f8c37030e09dc442883504d602020c3cc1100a230b461782ed07e6166c61983fd1d3e13c40c384b503621acc3fb880a8b37014485e862d0b52166c0d881850ffe1a82542c2fb062636241838e9d185a1c1c3b48c2f18220bb461d83f307f6101c74f8eaf09e21c643ff847180a212d47a78471150930ee028803905da30ec13b4013855a0a7c0098ea89877221441a826b010230de097805101e644ac2d08df102723a9a135c0591be202bc1354c29985239ea61ace711d020bfc73b4c339d5e0bec77b4c2f98560bec61f4c299dca0bec7524c27a11e387a611cea905f63bc2608cc1106224152608ceab05ee3b5241fc2bd107d2c6e27882bf1635303e6078e71061e3a82607c2fd05f239da069cc0f019e034c5344c0f93e603544d84c0d981a36241778d84981b0c141798e7097df0bb40794bd7908e2124852846d1eb52f0e1b78d6493a7274c5e44bbd82262f5a59cc0ab0cc12b2e291856f2046404a561c5230bd2171253bc6b50ef2097a518c1930c4527a625e828493a7241447d8d389387044c085890d128e05ca312c6a70c49268e0c889a1918e084a4c1c1d71293063c80a491d8fc62bb2474c1930cce44f246bc6ab0cd632e2468c01f01dd22d635685f70b6122ae3538193042922761218450908b1acc35048438d6a34c241cc485091608248df48238d5e1b0240ec1fd01a2179467e48038226230a218c1b708611f2e4a488688f2f12f43c387f110351d162d08ec08e5317343c94703897a131c53b465d8caa192c32e865122e20b042a687448cb70afc3a242a78cb63c0c153909a8cb70ab484d45bda0861d6c49b82e88af712bc3f186b320422bb4406880f0e2e167c3fa877a8a9712a4474448f84ca098c2474531857e1d22285c0bb024d117e6c581311a21116e39d89ec88a739cc74e82f91b1510ce2199183177a3dda219cf1d1e720bd4786443180f2199c801876c882700641f8440ba38e20321edc031217230ea1ecc087012607a4298400598ea10d400243d58e0e0c4c8e243cb84860f521a4c1c3047a2ce218dc2db00610b3e083848c850b07fc24b8c0c8507081c26c900c84e701c414a425f8fee12ac4084189928e40f2075c6ab128e31ca071c0e301d600c2083c2e709960ba2052cc450c6a22742d5866d220d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186430b870f228d1c263d48c9a8e0f1854023803f191a22045ec451982e230aa196c5330a7a14fc6468519191d022e30b861b04c201ac0578031009e3064396832d192e1c1c384881f191a022c28487110c3e327a528c059026e020a196c32d0b4a2942611c04f1b55306e0af8c2a981b04c409e8bf9185608bc63f41eb83d630aa5f9c0490c2e186c0578f8497cf182c4f38c8e83d7185430d81eb0355192618882f7192d138e30a861b1f890dce323864884bb1b6c12e4025804a00ac091422f845e0dcc27784e3045e0dcc2778159049a111c1e34b91972217c44f547ff8be21ffa2e7c6b90ca2173c35049299252094a595c021004e048a58bc7110fc92b962fb8252950711fc541403b856600ea568cbf31b99114e606845286530ca41e24a3194623eec3d68fbc94631e6c3d08fb891b70ea446d481f815e054c2e6806b1655197e32f881e939b0d344e64943815e2b4242fc52315c9037602380dc806b00d44a147f98976217a3a2c667146103ae33580ea8c8b090c322470982a61d12312c6670c490a1e38482868f9f1fe43e74aab955600ba191c3231f1d15f605f857c8ecb02fc3b24b01960200ba58ac37b20f61b948e54b0b89aa306a572c66522111fa6337913687a31a941e847cf8fd21f3a550c6ab1981265e0f982c484eb09d457f4995809244aa351caeb066e031206ec70d0d46037201dc065007520ee1c491d08b13162441d83d48b1300fc2c4813501b10c36183830d1b09144e358851293230e9c0624987860e03124b8c971130e3c8c1528f42930f0a8414e8fb692e33dbc7ac82ab1e050476131820310a22a841718025023a0442428c263002e00ac05c8110846b38f41718205046919ee1c191e0897312e474c83411d0d12e61a3833b1d590c0624a83cd097208040de8851078219ec180496d8996259e1db84f692bf29dc587492f9afe35f41818d7a92531abc36388230ce6093246dc0cf028d163e3598b14841f34e447e88f30d5215bc28189d317ce083c2c748a98496465236ac25f018908960fe8224879713143f388a9226108860c98d7883b31cec823402f984613fc30b8987079600bc5af8970805f25b44af88db12ce06dc1e5822109f6007427f802f03fa266c302892f0d5a3c1c36a86630b62265c0d589910186064c49488ab1c5221a429d81d892bf08844cd89358496263a46dc3cb044247044cd43cb96160f2c59d82208797265411083cb133522560db81fd229d0f2e4b6896713262b944c88535178a265a110c98f133600940158221024a308c4c3834984864672110c9951846261c4af899b112a0f2c4b8896d03fa0d244b381b712be266c4ca86ef0dd21e342f582210f02236c70c89351325225607c810112e20f2e10383ca86932c2c4ca834912e200940158125184e2c5c4b6895f003a00ac44a8992984f09244c749358c0226421a4cc23130e00ac012899b047a0d2449a812698471bbc37986f70dd21b843698995131e308c4b887810dde1ba43c68b75113a090c3388caf1322433c4cb84fb003a00947738ef30a0614f44c98d1f0842026a611c96d0dde1bcc37b86e90dc21b4c015802f043e1174106898f132a007430b86e90d6e2dd45e286af12ce265c0d5901f03261e048858e2f0c7e092c4af489581de2252608c24b219d301e125842097c719b435984fb003a00bc3188bbd11312f567c58f7b06063c425e2c4fb003a00bc2708aed177b1f8c0d44bbb848210822e0c5e10ade148c69c85c106be0d341ac8f4c967719cc123845096570e24093463f82021fc42f5863e964b08046254b1d847e2ef2543c0c501932a1c0644a9995323c7c78782f31b4522560808894963306dc603463f90f6256c43b89010f0212fc31f85c4962f1ab45e0489183fa224481c4b158fee2c52463c8c71a312c5635d820722392c4e6088c34962312f4731440b847e102a585c6f30dee1b8437786e90da52c260fe8e59225d2b2e34b86910cc12a6654c830505f23de254ccdcb05de36ea545c4971b792a163468a98904b1fdc542407780ee2092542cce910212956359889894a3059c079493386de41ea473c4ed0c8a134c59f464589a6191459886711139191626984d1164e1f9c47387f11266199430984b716ea1abc50d86c7037219142fb9127218e2cea322c4d30c8a274450d8b35105e295a499d0cf09a62cf2473c4cd09a62caa365c6650d962f22467cfe5065d23360998ce2905f07fc334850301a2064c494480390062c92322c4d3119a2cfa2a1c5e10a46184c3528503105e244432288f311ce24042a148cd847e10848ca90cf0a52233426884d3113a198c5938b31166a2cec59e81b90fce148c29b8613119d233646684d3143523362698b75167d200e50c8b1d22062952151cd2905463bfa256c23f0d76044c40186d917120edc4668699040a193c32f84ad0dca1ccc1748392919b08fc08988030db20edc1c68395040a4062205c2070fee24cc26684a5046a1224245840b1199019e0338947013128560dc8ff2939723c42c9493583862f8a493c2070eb9096e528825a915b013c45681aa8a87150c03a8aca8daf1a9c33486d71461236e2918781020245648a248d78cd224d244dc1010bd2148c0db90a311c11bb635686ec912b03446ba487f8d4e3532340c6811ed91ffe0fe80ff0ffd126e0fe849a90bf) (ReplayFast.packedGroup 6 0x20c5fc81390072015c3878713192e16bc64685630b0a14ec4f24057806a2ed402c829f18d61cb402b8c7f057e1d0a02cc03900b6323c5da808317f204e402b8c7f006a0afc04589c48073016c6478bb501062fe409c80590072021429980a90e4609c2054c0350c8e194402d80850ac61c4c01b805718fe0ecc34a80830bae0afc5da86970c32185414f8c6b0e5a1d3414a80150f26421c3b98766810b00d402b853118fd020e02b8c7f04b62ed401a805718fe16e4635829f010600e4138887d20ee0cb4830408380ae192463f405b80ae31fc01a82bf176a00e402d815d0b7231ac14f827110fa41dc1968649078d016e02b8c7f0c922ed45fc8059006a015c63f82bf011600e401b82ed0d321a54328865301060f1c02d8c2b04e2221441a80a9191a021429986110c1e17741ba823915c9021601c86990d2a1944329808501ba07542bf82550c1a08e41ba85dc81531a54328854f0e2609ac30787270bb9020e02b851918fd016e5da805718fe00d415f8329078d00d60458bb50072324c1568271110a20d4041812f00b614cc29f80a900f6323c5ec803506da2fe464b87990c1e173464d405b9926054c647805b0f89054e0418bb500ae31fc01b813f17b20cac3d78c9680b7324c041812f176a00e41568271110a20d402b8c7f0116016c5fc8059010a30ac0ea84f504ad016e02b8c7f1926020c0978bb500720ab41388885106a21f483b808b006e1944323832d0b9a22c4307843f0ace2f642cf8c0d066a322427883c7056231ac02d90bb010a107420f81d518521152041cbb500720ab41388885106a413402b8c7f011600dc1768153191e1e8464d84a10106016402d8bf918d60ac4399893289432ed429980a917b212842bf80d9014e2fe40ae915c894314cc28c861082a714fc041805900b62fe463582b110761e8c64d405782a6323c02b82778f56326a02bc153191e015c3de8c9280af2ed40a98c8f028600e41548271110a20d430a872704ee1c44130801b18d6016c04185330a76015c646427782a6323c3db8c9682a72ed41cc81530a6609dc250870719261c9c3a044a1976a0e640a98277192614cc2cd8c9a82a72ed401c82a904e2221441a8399006e29445fc815317b20ccc09e808300b631ac3c8870882a72ed4154803904e2221441a8a5117f2022c0a9843f11621c2221fc03705da142213bc03701520db4199408b976a09dc0458c93064f1eec63f408b98fe0c9c01c82a904e221f483b80370d0e191c3cf84a1193610fc63582b90116181c2718bd9065e04f467889bc89c700e4154827110fa41dc2508c9b087e31ac15c872d110a20d45288bf900d6098419386170c3602bc018804f0fb23062045cc7f00720aa4138887d20ee10fc635872d0572221441a8a5117f2436401b888906620ccc0458c2a89430aa401c8271110a20d45288bf9064e4364441851f006e0bb42e6881f18d6016c0418085025e04f40ea8bd909c630642508be70a1315fc2d080dd1919128601b82ed0a9e323438682870a12327c0c981950726105c2508c848fb300e41548271110a43643ec854f191a0a1c8618c9e8fb30aa401c8271110a20d452887d8903f0ae441d479f8a661e7a3eccbf90e0e169430585cd0e111e7e63f859b19361c9c3a08c7f0e0f1ed464b459b80720aa4138887d20ee10fc63582b90e5a22243cf8c96887f0d1c7f843278d0e191c3604277976a00dc193827705360afc1d78c93007209c44428835006e1a1c32386c10f5a1e8464b8c9b06562f641b6888b0e522fe21b6c6150a6614f4646859f19b10c9e343864709ea1b1213bcbb504ee0c9a138c03705da3f9c138870b0e020fcc64f839319250cb619c837706de326c21f8c6a864f0f1c01b86970d0e0ca44de832d17b20c9c1958810865b30340988c8917f20ddc40c8c9a86530a7c635837106da326c40c8c8884ef1a1c32387d8815318541964037806e02a45c6425b82b230aa01bc2770c8e1a1c36086c502e2166c64280a9006e1f4434b880b0e0e2c6c19483c919260ce414d82bd056230b412d459b806e1f4434b868720d902a601b87d104ee1a5c34384f1101d00de13b8649193e00dc4028c8504ee02a4062830f0b362f623ecc6c502e21b02054c0a907e600dc383827707920f1414d82bf057a0ac419c8c9304b72ed4635825b151902a664f8037100a321438a86470726324c062830f17b202a441185a512761f163d08c9a815309dc054864989ea30aa054c277006e327c1c98c930c2a201464280c5061e2f6444086490152323464986510c8e2ed42b3853d169a321434c86970926207c2458b708c9305a43dc8c8e806f03143248c8504ee325c1898bd9006e13c45c6459b82ca30aa1c9c6190c2a2c5a01bc4f10c8e208c0b48037191a0f241e282bd05620ce45da8c6b0b360afc64942bb83e630aa13bcc7f184e09dc64f8805130e325a13bcc7f018a0c141838bd9192e09dc14d82ab053a0aa46498c6b176a098439682bb13822fcc388842f072509de61387c504ee13cc61547c587e6101c6118c1884ef1c1c3858c2704ee220c83f8615110232345a3840d082a320c60c87c50c3e1f625a3c615110232346118c190c3e2d1a616c61507e60ff42038c83183244b422381ac985310346414c27990a0c0c062481f8c360fcc1fa84031906327c21391be8e23)) (q (ReplayFast.packedGroup 6 0x19b489d4697915e029233cc1fd036e1f2c455464980522a3a31ac4970e3918ae1b988988033009c00c80f485eb0bd471a4617868a3d42303c615108916be78484651e35166e37387eb18090c060c883008363006c01681b0846b164411a84af143e2dd45ab4591895e296a2c3c021002a06c22c2c3a501660c3228ec1970322289a08cc1190221141e283851c8acf17b42818590874b004c2c28586846b12bc11a8a9509e2139c2b381ff09e612441d24589809203d22c3c0131d55161675d82ef1d010e963f8910b097e21cc75a8b4308d20bbc73c430d874a0c3474083051b2914fe357837308a10e96739903f1b1508d6273858909e612bc27882350b0e1abc8808bdf02260734050853f140229644d58a4700fe0e94688453f8b0e1abc27984af113a193c11981fb046a2f7c08991010cd616242488a1f16aa351c29f42358ace13cc25284b1095e08d458f82c90b0916265ba8587895e2d5a2c2c4bd1d45159e25284af1689158e35986348a9f12fc315453f8d4e064c846453b8eae404228ec51d1e3d14e60c98a1c85e736bc1798f18831700640c58ffc85eb128417a8e3e8a631fcc85b87628a4345c43a3451f804e0064076451d9f620bec7bc4519802e3d7a28bc6b501e5142636e86df216e0ba2283c5071e820bbc7c9450785ea2302271c2fb1ca512867248e45060e38ca23ac4f3219d115681086ab0cd6185435b894701361804668855109c205ac6b6918e887f10a424242059b6e342c1508d0c824f01840948127040a2ec40654417840e122a206d0cf03610ece34f868d0a410dde37390aa86971ad486e427790da084a138c3b309e213ac13b837707720ef41d8834b16ea433c88784510d5e1934327880f10221f4418f87770fca1b9c3e3843b090a41ec5ef870304e10ece13b837707720ec41a58b75219e443c34f88790fee1c0c56d439387262af425d8abe872712f42618ad486ef0ee457d434b87722bec1a5844509d60ec41de83b907261abc86791010d8e02843a48d171dba0ddc3a5825d0f261ca42fb8df90a2e3b6c29e8ac101fe26fa1c9c87117be440436387490e520dde77087a11db90db63f38875117e28521a5c3b915f609dc1dc8b7508ad09de1d883bd077213ac21e8ad90896284c4e38ac90f06130c7708afb0f2609dc19c8aef00f6345a19cc3f30896073405043339bee08446f5427584ea44c2196d01b0c4908a62ea85d70efa03e4114881a8653064c42e8a7284170b9c3b282e504161a82193c47518c90aee189858884731d7411c428795da35040cc428185f20bf462c42798db60d2a13bc6af0d8509c64dc8a0d14e229143928ac484d71ad42d8425b90221ad407742559752199c51d41eb9cca392c2328e5a8343005487b419f83221d420c0c2ad1ced05ae00b90ea82bb064403d89a082a707fc35488e510ca34da060c6791a6d02a600c809c81170d441ac8f68810b0cbc041cdb50189016e19884330189016657580c480af3d847d1829d1e65011e2fb857121e24272021c4d9223500f61bf8e3c80731544871403798b20aac66140358e1609e2005cc4d0016016c60c400b9856011c5fc8043007a324c01a800b057a05ac27a803718d60a84390805d04e221f483b828106720f1a01bc035007a324c01d87c4801700d40f9804717f2002c64f8043007a324c01b8c7f00720aac024815f04e221f483b805718d60adc52040578e423692023c00b193e00f46498c2b064e00d401b8047007a324c15e84f5078e0ddc3e2404782ae053401cc32f100a0cca005c035001600e40aa8c2a8073002c01b82ed008600f46498701080e09e444290d9006a00e40238c8d050e14e4647816d1855011e01a80370d321a5430b861b009a0164635826100ca2fdc0604039801600e401a400b806e0bb4021803d19261c04203827910fa41dc01a800b191a011c6358059057a015a02cc03d19261c841508035009a21f483b80370c2a31fc6d28bf900b214742a887bd191d0166371871717e60cca02bc03d19261c84150805717f201746d2828118fe0ce41ad88571911015e01a804d00b1011e01a804d056e019415d8098801700dc1768043007a324c380840704f2221486c888310aa21f483b80350c32185430d861f212e0a1c4fc8533008e0a6c15e82b718fe31ac3908da517f2015c87d804917b203440cf800b030242ec641841d07da10341974057806a0adc15e803d132e30aa023c57f0c2a02144fc403d806a00dc1768615058646ec64680470e1a015c02d8c19007a020c64f861f13f2101c13c888521b220b484b82870afe14cc042c0a1160607540d080d110c22f62041c4170725016e01a804b03d500f602b8035058600f4647855d0576028201ec035058600dc01e8c7f066241bc13b40598576313a01ec5df006e0bb401a861523763234023870d190a100413c888521b2413402b86950d0e00f402c8bd90b6208442c389ad0be6141a02cc6950d0e012419580af0b5e03ba01ec5df191a0bb434a86510d0e2fe42eb803d17b20cac64b85af0b0a141c2998be6807b04d4053803c80af00d402b8615237632346158037006a016460c8bd9025e011c176816d02d605546478333065e2fe42c38805014e327c06c88df212d016630a861b03de3d2202bcc1b006900e60b58c2a806b1a5432886870c8e2ed401a805b191e) (ReplayFast.packedGroup 6 0x35b4630481380263b522b9c5732086041c44440c985da4014409876301912a761828e7686273b541898e76830f01240c341c985da0722547c23f0f91278606780d513c12a3679d8de305f23e420e4caeb1b6a072482845118c2a1442545c73b1a3523965c3878111c929c687488d694b3134c528c24309ed0b6616c8334948f3b5c1a98ea084731aec11c4a41925a40322fcc4a9082217e466b457785c215da08ac02f022a2aaa51ccd490262382a513c0f30d62412a50ed13b066d14b630a8c6d0a5a1982467c017119d285635386a91741011e12e8046941b12ac12f8fed1fed27960848b40932b37640bd48cf8aea3dca075c82b01d5197e33586ab121a03bc0b58aa08a63120c29842bb814e0aea256c4d30959194e329865e919b05344ca47458d4e1d12289c66f0a25105620a88ce841f178410744ad963a12b2153c075054d210e35c884288bf2c3422f81371199144605a85108207104424240ab9b422a4c0818ab2808702ac02149c380f617a40a549878226261c4e149cb834644524e2c87311fa2c8a44ac787112926fe35c87eb20f1217627e84ff10b926f63ef90048d9b3b8c73c83fd1d85144e0d28512891f1214366848a80cf18540334043840e1364247804293732ccc5b2827b15e126b62eb802e930f0984131838c8aa71a9c2a9492d8d1a24b2438c1fd03fe2a9a189c3131b1921b6438886c808f1ab4023496d8bee4202139c661001e09ca190c3211095154e2a98bc8821f148c2f0810e9267372c6ea835d1b61247e35685f721391f163a787c4914f3894767861f1db1179670588a71eed08062f28200922f096c19a490986621d0a10bc46d042d24063d98fa490bf065c42f43af875e0312477cf650f5a3d9a468c605129d22560818ac290c701bc5c5463d8c7a175a082c10521ea22523b3c29d1e6907660ec807f10c623ba2bbc5770ecd21de26287e712122c2240fc0ff1ae901be0378b75175101be0378a6c8fff1a6c34e8bb88c7b03e46b190e08be30054468406f8c7a2ea41a4806e8b87131c3ff406f80de28e2100c0d10d5215bc2e189ca80df2ea431e8201174221dc4fc806f156a17c4068881f167901be31e8ba904022e8443b8ab504022e844fc863d094a2ea4265805f0fee1abc408880f0e2a33340fd80d10d5206dc89a8ba519a201bc0508201174227e4068874917322be41d5873b1a9e33ac1d880f290ef1abc252824b232a1c144b6887717322e9469c8b3d120621ec44a8ab490ef1e043c18b36903f03fc40f8c528cb713043ff463d96fe2ea431e82430d5e44045cc8a390cb627e403d805f0e92028468d873b15f1196e1008ba1048614a45d2856f113a193c5c4879303fe1aa43f887811a72310c48f463d96fe28e431e8ba910ee1abc5d28cd1156a2e644fc81b70cb521de3578705174918f65bf8a39126608045d086a90c7a261c4fc463d84022e842b7893317521aa41258d2d0bbe1fc455a910b10e621dc48b89010c7a450a4d0c4951039261e3f88b19156924ce0fe81ff1545237e60b860c91131a6c34e8488905b1a24362c69b101d13a62749155107d08a60ff905a840308043768ba8840308045d486ad200e108436389f9147208a4416807b14da1c2c53b85a5018a033c4448ce2845328e45d486ad04021b1c2fb86c50cc610844fc900704522ad45cc8ba500f61e0442780f9020619163228bde845308045d4842113f21ab436385f716fe08a45d24201840220b45d448a594ee0312416d007173108061008ba904862ad2100c8a50ae208045d486ad04962edc4fc864b0cc640ac07c8a3900f61fdc1b981fb1f0d08065d4900704022e62114c63f164908065d482430496401c45285f70ae22edc3258a39156a06dc4168b7f04021fc425f8228905b27e403d87e714da2db42f98fc11059230631f8a24914b2ea412589f9048628e455a889b1749222602f80a0909f17cc2918ac311fe240c475884f0a8a1eec0a448838322235a43ec21310e334f40a5482d973220b459e486d83fe2a2a42ec5dd005d16de02785b681c3038483348578b420cda42ac32b0785211607f8f86905b17cc07f88a5103f40d487047d98fb2207c79b83151b51207e18883131bbd1f666f38f47061e3f622e7c57d15050766334807f03b107e6339823d038607e2285c06d0ca21a842e7850a89c313842d090208f970fb412c47c59b6a0cbc55c47bd80323e6a246c7f711aa1a3424647b78f6e1ef418183051bc91ef67858fac8f6f3cf479583091b5d1e4671a84051e55062633781ef03111dce5ea879105ee1dca3c8c7911e690f660fb83d887ff304c62a83ff18cd1ebe822901c87271d3c1c947ab975a11ac0b947a3852e03d600a801f01e91e7e325864d0e711e667c8834d1c111e465ea82f11e451dce7c582ef1f491d763a687518ea20bdc1818e9c8ea339cc1788e708e9b39dc75082ef1d651d1e27e84ff0baa00ba3a1c0c5086710cc3a1874705e20c2c78a47479e4e0bfc78447438866460c1888bfc8e4733fc54e43df87be429a390c0b315761c763b188108e272d6c54e84bb1549162605985888e2302cc174417989da05e2386c23501891c2e252910c8e1302cc0834707987a435c40847038d661fcc3ed880e8dc73bec77e82f11dfd1b7e36f8f5105de3d5236fc30305ee3d32361c16b004e005c35989650ac6))) (q (q (ReplayFast.packedGroup 6 0x1ccc1be800c85d70d042f242bf8d22204215dc34d1e3a35241568fa6814f2c640538d48856b240468a41398272291a06ec0dd056200fa06ec03f01ba0d9415a803f09be2f9a15ac7330019035e39980d722b5096e36d86dd067e0a5206eca8704b62cf401f82b104b60afc79c82ed007e0aec399803b06e20a546ad85f1056a15fc1e28fd90b420ab406e8fd085772f9c15f803f04c21cb42dc885d05762e3212dc25b05d61eb427a8ed2878b1ccc14a8ba50f250afe01f82bf06e20ac41e142eb84b60bac0b48bb08303060468a42eb807e0afc1b882b1078d0afe12d8be683030604769425b807e096c15ac2b50b720dc421c875f02d217c415ec25d0f26403c842425b971a00fc15a85b90e5a098442e825b018a0ef415dc3b10872005400f916120e2245a12dc8131719020600a808084af1ad4385403f807e095c3514137826e28e212bc03f1672095c5c6803f04b6059c27b8b1700b61c9c1c0800c84b700fc3ce4257807e2ce45c6803f147a0bac02d8b170e4e203412d8ffa83eb2e3c27b40d98d422a0c05e8794814f2d1c7d240978f323aca01fc03f057e23ba01fc2bf007e2ec40b88bb4807f0bac5a6803f012e0ee460c409787722ff201fcb4d057e0bac5d88be715e22f9c1b583c505da1bfc5d8829b165a025c7ec8de11c2a3ce437e803f238a2214826883503ea0af204bcbe706d60f1417686ff17620a6c3d68e131bbe3cdc05383d5007e2214826883503ea356412b809701b1095e2bf858b157e15447e741f5814e04c444580d90a6615fc30840978536330c6628e131bbe2e5415d8ed302623f4c12b82531ab2025c0e181f50c1e172c330872f00192db65b6834f1b7204fc7c54b6d9f8e04fc6ed435186a236e25a6c2eb171a0ee45fc435b86b60d7c7e68ccb15050af615e8d5a857f0afc1754b3d82ca3b52480cd8d026237da09cc1391bba04c47084139827e04e46bb479d967a24047d4433b86761e72175c2eb16da2ce659c8b4d1f512db61758c1f162d2d5617680ec96072fc45df47f585462d5478e4617914e01ba175cba9171a185c5438c1b077a0ec45b688b914ee1fd434582eb180a15445814b6d971a306c1de8ba90c2213d41388bd50aba2db2613c5dd0c1d306660c80c497532ec45d48c1fa2c2420a60dc0c5171a185c60cc4f506251a2e34590fe976b3b4c3d68ed48c2f185c37f8bb502d22ea25dac617063a2ed45fec0f30d6a1c2c3904bb58c2e0c741e4816502c22f545734617976a05945c683bd0c2d2ed657d8bfd171a0ec45da825d2106303627a8b6c980b2f6427a827097fb0f245fcc81301892ed65da8be797c63f643cd8fda976b2ea464a8bb497c71e843d68fdc97bf05840248c1e8ebf1c9c3c9878f04ba1d7c873908497b313d45eace8d1a2a0a7c73b4b3789ea2c4a2d9cb370b652e462f98b90976b2ed43cd8f391ece0a7c6ad4bb59ed23cec14f8d5c97632ec47ea87ad1fa52ec63d987b91fb12ea65d48fd70f363f525d4c7a70f663f725d2c57123912e8669f834f1aa92d9679d82fb1f21291e6ab8ce7026a33ea380cb651ec50d865d08fdb1c260d847e4435586aa291a15dcfd91e6e0aec6ef46fd8dfa1c0479c4b7f96fe3f625b6ce771d1a0a84769435586aa381c1a78e0886ab0d6c1aa8f50948f383c7b083511f110d665b68fd4845f3f6c7c683591c25022e0458357045e291a5d0cb99055a357467d83611aa92e6679d8e0306c23cca5b8cb7105422e567ed835f1c252dfe79b82fb1f19204e27a8812948f291c746435796fe0d5c7b4834f1f212dfe7c48fcd06a63d821abc35d06ae3d425b8cf3b06be380a543c335150d022e0458f691ea20d64703408b96e2022c1a98e1696e33e441af8e0896db3e2c17d8f3496cb3f5c1af8e1096b73e8c2768eb296ab0a7c6a44b4d8f5a3e9a51cca391b912d1e09c8e0a83cf07d40f3866084b74584393805f089e1a8c359866d17c62434059825a947b098c02d49378e06017a04fc01f002e027a2e7c57d0b9e24da44dc89b14792d0e5a1829d054a3cda5a1ceff05563d9259ec7b50f7e3f5259cc7b50f763f6259bc6bb1671185e40980c4867f007c173433b867e382419d8e06867f0cfc30b4143828604f46ee4b199632355c09d8cfa8f331e646fb47cd89061f341f84b3392da2c8e3258bb6963f049458f908886f702e41bd4347868e3da41a28e16826f04dc673813319f504de09b813d1aed0dfe35c837f0b922a0c8bc4b1f80d204923ccc1371a290d063cc8341067e385a58dc3071fb10d361a68d29055e3cda1a6c2ab05523562151c2a305520a7469a4347868e0d3470340dd8a7a03721bdc37b1ac92c660a181371c212c5e58b8fa90f363eaa58bc7b50f523f7212dd07104b52c363ab831f06d62be661e820b8fee082a578c36b0e511bfe1b5876115c90e5e0b083c307921bfc275839695cb0c748ab403d950600f256dc169065603ca56ac4370cc12b162ae8abe906301240b18830958310a46744abf82de184255ec717220d150e3328542956b01246274ab3a37a2e542f68b9c93ff17b44f8489b935227fc526889b14912a963c08a6a95471d6c6378937926e0baa271cd791b1e187c6cc426f95da167c13744a19c42386c1838e2c85eb2e145c18535170d0bbe17a84a105de138a009c0131c5929c603d866911d6241c5384aa18352) (ReplayFast.packedGroup 6 0x1e3c2e985d10dd21bac39780610136017c359805f0c2a0214162867b02aa2a0c27b409b807e03dc5c6800b0116025c01e8add0a761e4c2e987570f1e1ba4375872f00c21ca44fd813f010a017c226867b0172185435987790fee249c507406180c205341624061815e113c02f8615058a0184024809b0cda16ca04bc08b001600f41c18085171a03dc005808b007a0e2c02f870309ee110c01f814f01b21ddc3bc88b106a62e3402f8615089e1d5c81b87271682025c3c687410da6409408f8121005a074a06ccb8d0016022c01e838b09ee053c01f80f70892017c22780f30b56169404b813b0589025e3ab87270f1a1d042e9866d1231022e04b808b00162e3407b803d007e110c224844f00be1854359811b15ba1e4c59f833b00c61de406e820b02da171c27b8a8301b205043ca40dd8c2a1acc56e80630ef22d643ab878f0e5e1cc43c989fb01ba18442e3866d0aa22da452a86310ffa078c35082071545046e5c680f70016025c02f8703011600fc01e875702360214131838109ee04cc3bb87790da61e2c0bb89fb0c1a0372099cb8d001600f408d8085070213dc07b809700be113c045803f018a2104099817782da082a099c6b30c2a1d5c4fd80dd02ee165c09987fd0fee14340ba82e8826704cc2de41779276143c308411b971a03dc005809700be1c0c221808b007a00fc08d8779064a0e34269826b0d66082c306828b0b9618443c5866d0aa21fb431881e316d1046e5c680f70016017c359844f0892022c01e803f018a046c2d5859d027646c427b83810e99046e02f8703039a113c224844312761c541c7409781160b0c07b408b801603dc01e803f058a15ac3ab853b0e4e1e343a0900f12762e3404b89fb17b632442fe87ff09da31ec0bb400b807a03dc5c683b5007e0ee40628793167e0efc4fd87570f1e1cc413c808b0e52471c2b886b50e5e1bac3748add045a018446685b1001601341f481e7016e026c2cc85551596046c127422d807a03dc5c683b5007e0ee40628793167e0efc4fd87570f1e1cc413c808b0e52471c1bb84f509d6110c22481cd1d1a08b45b68ba0845b02bc28f90ef07da22ca045c5710d6a403c2eb85a5076a2b7415180cf077e0ee4116808b161a2ebc8608bff02ea08ec07f8a428117022c1aa42a39b662f846bb8b0d06a109ae0b1820b84161efc3dc8fa684173e943dd8fd2826725f43504097826e025c19284ed071903de01e803f20de2bec1a68afb171a41bc60640dd81ba04cc07b413b809203b40ba816b006504d627e84ff1359037606e8d7681ef382c09a8fa480c71d6c57c403d807a018c1e240dd9b9204ec6ee406381ee018c01f91c7007a2e341df83b715f62cfc06e8b710f423d9207bc03f00c60c7c5c6820b076a30f43b291c7167e03dc35a87831ed233241ad8e1681ef018c01f91c7063e00f407b82810e0108b627a82b484172e3401e8c0d15f505d600f83d282831ff436140c78b9215f201ec03d0586031c01e8c9506ad031e5c6803d007e018c3ad82c1063e09a435a80c702820edc0b787650b62155c3a4414180c600fc18f803d0582471c3ad826906822e3406387490aae1a3c299826b0d2a15d40ce8572826705040998e108287132426782e482733164651830517c100f601f870f00c61d6c1318b8d02720a8c57d805f089e110c30a87030d662d040ba8357007a1de4105822d06ba13b40ad8395167e0d1c0a1435d89ee0dfc0b9422d805e1cfc304420b8d66185401f875b13f61834308813706fe30e427b822d049d00f61518afb089e017c30a81750d6600fc031875b018a1dec420859706ba00f4276815b18420e54105403d89ee00f40b9435d807e018c3ad89fb0a9a13dc610897d124505d601f80630eb62aec5ac832505961dec27b83950b3a053c5af824e82732e3401f870f00c61d6c131831f238e09a442e86b50aba04e42cb835d077e0ed459f870703c21fdc05e88430c1e1cf44a08c7119960d7c6004139827227ec27a81748abb00fc0318b8d16b20ed41aecbd915f5050e7aa8fab06ba3e8a09fc55d027e3e940a18d56827f04fc0a08d488abb37240a18ce68a9b1d6c1658107017204da299c6b50d8a09aa25cc7710da50f161e28fab0f423e9a1e2c7a90f763f6a1c7c8af00321f2a1a9ce670589018e1c78b8d00c60d4c59f438f971a018c1c7435786ae1e9c3df8faa86af3e943d48fd686a70d5c1a984ed0971022e27783e880c7018c04542818f721e9c7ed400b80160a045f040f791be0f14344869b01ed0f5676b87a71da1018e03183b517190f163bd875911bd0e3e1c784ed1dae1ea4759406380c62bea1c8c7a105f33cdc6ef82f91f190cae2d28ada80c70cac04282a307aa0cac04282a300920d345c6803f00c60e441a682a313ae32b486a8c950a661cac1e28bf317fe328c66485db13990e464928831072114ce86a87490abe45c21f4cc0f1b190e5e0d6861686572e34606832b0117022c59f432b971a0cac5ec8c950762031454687a715110cae01f8b8d06560e5c5ec43d582be0fa473b439187220e3c2698925015e2fac092855f0a9a17d451743539eaa3ddc1a98faa878b3e943b38f62869b2d0c7aa91a91f4d0a8e3fa82a31ea90d06387865d158a15742cb8c2681bb3da47ed82a11e75016e03281e9088a07dc658403f807e037458b805b067f)) (q (ReplayFast.packedGroup 6 0x24f442688651ac6177c1128147097e1eec0998b76826b159c40a876b20ba2d2a099c673104617ec09785df0d5e034435480130d6e1fdc25585110fd22c3c40283a90ed632fc46d87c11bce15b407c877d22521772089c1fd04e900fe0998b770fe228b40098b85025e124453286a901a207fc57f886510d221ac43786d1109a04d401f8b83105e01ec431811309662d2c075865f03222eac53886830a02160c576880519d904d653286a9145a04d443190210bbe17ec472413581a21aa430987450d0644942808581170e40240a28cd2822740842ef812f0026124425a8b0f13c240543f1818f15da084c2808112826728b40098b8514ca034435484910d5e12ac2548b0f16960644109886b11ee04cc5c18cd119ba2e1a099c0d102ba2d2a009c0130d5a1bb449889e3002619cc5db86ed170e004c37686ad160e04cc5bb88c1155904ce35680130dda24c44f180130ce62edc3768b87026a04ec35680130ce61b042ef86ed092204cc4af413b8d5a004c58386ed155904d600986ed14c904ce08081fd019e2f5c46d4013802610841258a2d0026234433184210482092c30290210922218c09986a70326224455641338842092c5324121964640aa07bd1531032089a060c3a30f0a1ec2023c1b90fce195c42c88fb0cfe2442009c013008e1ab42fb84f30d8d004e02380c1002628dc4d39007146617a424884a5095e12c42798a2b143e285c86781ff019e01bc3c086a7032e086c432846d11f6271444a8ac30242282a009c0c1008e1ab48038491094a12bc25884f3018a1b1c22890cf046a177c327806f035a064400989ed01ee277c88189db09a208dc07c89f713be1a9c0c885230f02171410b88fc8027033c6bc85a5030e004c6818a07007a45341da84a0824303e41218644818328144d8900714ce01ec02384af0b2213cc867806f035a065402f8a6701421d24527808b8e763422023c6ad200e1adc0458b330bee15c45db86c7204224a4323864b205608ac0908c0b008d022e51689e314ca2e1c8038b830f0204d443190071706148c03d85f30922022c5a581911346075c067885910b62c3c47d846d14ee16fc0608b768117022c33e8132826b1e04291807b0be6124409a4133895212cc0998b76826b064c35381d7211a1a0442c4133961e0ea408c408b892212cc80a8b0f031e033c0eb888f0115049e291807b0bd21b5a08dcb25206a046a08fc7f108d1046e2f585488233033c436408b81160862089ca7110d1022e10986a7011503de4d889b70a9e277a06eca61097e290a06cc7551d9a101c73a40bb8dba244a03fc07f0d9502be6888eb9055a39ca04dca6914ce29ac55289d2812f080c08c408b9292218a03ec113206500fe4f18b830bde2e1201ec03d00f201f4519403d93da01fc4d3403b94ce01fc5024037a29a284a005c00b006e00f41b7808b02ae0acc1e3800b006e00f4045815706de0acc4e0873708d600ec01f809709a2049c2ea869d09ea21e204bc36f02522f0c05d85d4807f002c01b803d0116055c1b782b3007e0f0c3bc806b08d6025c4e087350e6e1b9c36d827d0c1a18442ad8b69159626fc3438a91101d025e0e781c718120262045c097001600dc01e836f0b72022c1e3815903022b9a04bc037007a002c2dc80d9011700f4158800a807b002c01b803d107603da032c44b049d00f6005803f007a0ae405783c4807b002c01b8389011500de005809701360acc01b803b00ca10e401f803d078e0f0c18f8b3f045e13d43d08ed68137002c04b8065006e026c4e084390e660f1204dc00b056e025e01b803d007e025c4fd809b10aa025c00584df05762bea04dc137056a13d41e3409780160ac401b803f012e026a057c7571271026e00582b1007a04dc4fd4037971a00dc04d803d07620ed406e80af00162f7c5548675007e03cc2d585a50ac2194432a805a81bb00dc1da809b01b32bec27a8180815f00dc1d880c500160dc41b2809b01b100de01b8b8c814f10d456a4037814e026c01e800b15f60aec03280dd213202bc02d803719450376005809b078a0df404240a780160adc5c6800b051200f4130803f13f6029c09b85a50c22017c381850f097203ca057ccc5194a0aac62d409b813600fc1f0800a81370ae4005403d807e002c01e80af023605a40b0811f10a6059406e8b5903022b1c04d822e823f02bc08d800b06e205a40b283d4823702bc01f811b012f2d640058aab012e0bac59f411b807a002c07b803f015e00f4005838702362e3457d84f702be0aea08dc73321a902be0578b8c81b30e4454640af81b202bc01e800b007e0ef41db84eb018a214c57d8b3f17320d84133846b087a2d5a07bc4df07890366005803f015e00f41f083c4815f002c399803f0eae036405740dd8e661d5c06cc3710f1d02be005833f010900f600582b10079026e14087a11fad00f601f800b007a2aac045809784c21d5c399825d06ee1be201ec00b007a022e15c83c4807b00f4005828904c200fc3ab833f070e02145c684f70892113c02f81670e061acc09a8ff90da622bc622403d971a022c005828910ba00fc00582610079022e045800b0512098401f8387171a13dc01e81670269022e005828904c200fc042837d10ba00f45c640618a3e083201ec9371fed002e07b803f007a1d5c5c6800b0116025c56e853b0f26) (ReplayFast.packedGroup 6 0x390a0a3c9f5139e051c4ec421f865e0cc42f8853b21321d3a0e0c21f14ee13b455587f70096128c22b827b15ba2ecc1bb825d2242420c0e087e50c2a19bc359851104be16547fb87310cc207a43a741c180960974841837722422ecc56e84570fee128c496880d16523fdc39881c1044e05b213dc04b08ae2dd410f8a7709da09ec5ba846b052217c422f89fa84f7245459f42278096115c25188d5101a1a143438325011e20a40f881e503de13720e0d12d07da070433081f70e9d087e025845716ea2cfc4fd839f156e131c70641d7907630720e5c6b70c2a19ac81085cd163d05260db8079073e03fc0a488471ac6452a0c1c59f10ad04f64ce85a71365031e4a1812281470a4c14886e700420fb2047ca5d1362290c52b87e7082501de03b8a428113023c04481cb00620f8c21d407794ba01dc52b401f8056007c00b802704d5025605782ab0552346a03bc4c104f6436a025c4a300be110c224844f0772012c03b866b0d56304413f87f7178a0d24158870304be08242478a0d0ee20b1c15a848903f6290c52e89b114ae131407f878307460d8a03bca6f0097017c30a83b9089e07342248443094601dc35987f7012a1adc3358bc518220d2413f82b10e0629dc1048a0d0a22012c54989b7153e2ac450584c301a206446c0404b83422a840258182812b01dc04a84cd156d025602f86b30fee01dc1dc84490886128c04a8b3f11aa1c0c53b825f091e0c9455b86bb040e102c303848913f641d47ff80c717460e8c48d40958fee110c10482b280ef113c0e6844300be128c3598077096e132c13f870314ee097c3b88b3f147606447fa91930cc619a443a899b13322dbc5d18b9b120e196c082873f03ae27ec1138ba680ef017c35987f70772113c0e684490886128c7f688d50e0629dc12f84f70412123c3b8832505b60254608902100ee06dc0c880a3164e274459a84c51611028e0c881b70146276c5b384c71611028e0c884c112b23fd443a8639120e028c0eb83d71f46376c09e86a913e501de03b8a348147087c0de84c112b221d445f8423084a0fdc1fa8e3b1e3e06841a291891c0902560fe821f0016093c59f815b14762dbc5d187e70986028c08286630cd22e9c5cd85250bfa025439f85688307060c4a6917105890ad633586b70c2a41d485a8021001e45c422a82c48413128c16a8bb9090a082483a42b380be1acc46a42b192f2429c4b24025804a2aaa151cad30e762d3a135cfed07b5056e555815b04d50a660db888280cb019427b40a9804202a2145c4b10e1909d613a800a8513286c5098fcb14450a1626385a6850304ec1ef427d990e245213ac499018909ae37486ef0f1e1d1a04bc4d3012d08be24a800a828b08d40a2422d8b1e1acc7fb89bd0df108ae24c800a84531de4406422780ea427a07ec23f09a62e2407e86d88163134c11f896680b7113c02d406181620182112c66519a908763f889e8807f178401f421b825e2e4210cc01314b104fe3ef813e81af0df406b4217829a2ad2109c6590ca5082e09d847a840704ec20d41e78b562af20f1c13b1845077609d829883b319a40ec418b804e062a0e9c13b03b9060632a850a82ef1b7c371416d894a12320aecb2105e5055e6da8c6315d5051e3c38f6a828b125c005403981aa08a43b580388283227c435413f8a2a158a09dc4af026b004c5c6413392aa1e5a04fce3d05c6281c04f8172823f12ec3f387f10f06047a08cc3a900f617cc08c411590ce04545df40fd8d1a193c4c340fb8c4a01ba03bc9a71446196c50d403f8a061a9407e4039a1fa159a009c013092200fc09980391152092c608806f142a184c03b86af094a12c46968705018a177c11a80d5032e04d42818bc91216243c47b886f202603ec7f74135972e2de42b781ff0fe23fac34140fb83fe21c42948b7c80ef004c01f81330072304450a806f0496124435784af094a2dd42288705035a2d445bd8077146a193c5cf819722062e243c08b670f262cd42688b10807304cc01c80fb08ea27e207dc013007227cc099803f09221abc25284b116ea13cc88089df018a269c07d89ec826700fc01c80130922278c5c286af126225145168b8302662e2c81090cf0bfe09045c38aad0a6e07f447e890308da21ec782910b161e12ac5bb4133928a2e0c4988a2d170a064c09991a305e904ce120855303fa2ab207dc1ff01f5047e367828481f7140c0c98745202e087201fc039002600fc07d40fd8a4624fa07dc9b114b61abc4988945140a2994608870514da065404d403f895e299201cc03f08ea00e203bca3515622dec40e8b50807300fc5ba803f007201bc009812f00ee06b425884f301e6031411a80d3032e35e203bc4af007d00e65ba801314d212bc09784b10d5e13cc696859101e6294c0378a05035a4404069819514ce01ec2818ce10072360a01fc013092200fc3398b85131e26244c6898b14ca03447808823155a177c23881fd170e2bfc13a85fb10ca21a44358b611706358c462882711d623dc2e18b2f026a2e2c4a88b4b026603ec07e813b096a2ddc17687f1097e047c243912f079e18ec320864310361e84313854500ee225a09dc1c7180619cc41185fb00261fdc3e7812b0fd21be440287890aed04ce0098b8514ca03443398f01155a07f42488471170e208c2fd8b8315fe21ac47b81351716)))) (q (q (q (ReplayFast.packedGroup 6 0x92c603902f0e0a293c5098cff14f229ec29a8a7c801301040298015077a1fdc02584a308ae002420884a714ee01c4357824b205e1c1412f84f708a21b1c3a487710c8e173c197816300c901c600a80410096115c02987e30fa2102c034c06f14de28ec67f8ab680cb02bc04a8d0b055e39fa020c04b16ea2bec00a804b01be09145ba84450896014c1de84a30082132c53b874900ca0984149846b05222eb439a86db0dce1ba424f8021038a26543f2866f0a59019653b87490fee0eb43a781ef011a021c0fb81e917f6019403487e50d660622034c6db0eee1fb44088331066e1a1c344814d02c601a41ec40658dea1f1c85c8bf1063642ba020c015048a0102029c06500a6235435986af099200540258457099a12dc03a8203031e0954038407580de13341de84a308f20cbc0618a6f147619e455b406580a6235435784ed0992132c00a804b089601d40328afa80eb128c40683bd0f56028c192816c80cb005402580df0e921fdc251892d165223543578685101a20b4264834b077a1d3c0f7808703ee07a45fd806502da2fc416d8bbe80cb1d3c23c832f029a2fdc0b183e712e201947fb40538946290402940698bae1764295800c80a7014c46a86b3002a01bc1258245047e2cfc5378a3b050a2ada032d0a11565014e00a8041877a1f4a01ac4c7141100960298a1c802b1fdc2518025087a0054275828114ee031c83a87e1090a13944124015804a10f4225800907e61fdc02580350d5e0d2453b88d504161f4420c841100de129c00a84ed22020ce40208a13149e33fc8278a74808342fc1488bad0be2117c4d88065134d00561a4806f0d5e23543e8825f14ee1fdc251845d05da22242428489064a07ec34c80151426293c03a8064802b13dc3b4806f00d22ecc235888705222eb40038c750bba0aec00a86710d7e279c24e905911a60104824803d1a56375c6b340698d5e42fc668807700d2051c03accff209e23a454d4069828e019667f904f136900d603a8025087a112c02580350fa21f8c20884a700ca1334276808f08d6221c03480ae811f01bc59f89fb14de28ec834872280cb009401a841108961fdc25181f4806b009421e844b00121fdc02584a3069600d426588d5105a2034105868700ca2ecc235888705222eb463a801511be159433b4065804a112c3fb80350416095425184cd09da132c25b834b00960194101818f00e329bc51d83c1156d019623c832f043e17c413e8b3e806b1fdc0128afd004a1fdc2518065040e1224207848b0506112c1f9845d05da01bc406832500d2002c4fd8a6f147612740c988d31afa395471a9049019a00d2034c3a10756273a032c4a300ca00962518069099201c427a80c7004a1abc867808f04bd009603883b100d213d43e480250992031c53b827109461fdc00f8fed088a012c05386150d661c0c3ef825f141a139463e8485091610ac21486930d3a067459f89fb147601e40558a0f040902ae05587930e6230e47ba40ab8e7233dc29380a0814f132406387d10f9201bc4fd8a6f14761c9455b408f8eee0c7c3f283e5090901c625187f700d2132400f8445009601c4141900d05aa1dfc585842d08520e3404780ab15f6072c4968a850eee029a055c069099201c416a877f08520e3421684a31616403414187f7003e111402580ab039603fc49640ab8506128c12784f6811f1de41984071809629dc038808f06922b2452789c71502170c57940a78fa21324251806f0fca0f9424481fb1426293c67f89b311d229ea047c07100eb012c57d407180d213242518a770fee007c7f684450096043435b86af0692097c012876918fa01c430a866b20421c0c03385df141a03bc33080a703a2048c85f8cd100ea051c04780ab00f233cc67c829d19e9023e4db89d113ee04144f94075940a290c52b8149136101c6251806909923fb408686af04be0d240128c7d0eee1da435b84f714ee023c3e884450fee012c03781ad0fca1b9c30c83e502120ddc444848509120c940fd8075086a0dec14a89c104e601c433886bf0bba279c0948181054639447a182a91acd06060cb8e6b1c9e1e94734412994b600ec4f740758d5e10ec85f874f036a334403a812920be051e51a89a7146e08045054129940a290c52b89b10cce2112086c0690992128c27b8a77011e3fb422287f70096093c4be86bb1a86073c245848905ba1f1c216842901fe1854359822d047206040ce873881ff1f1c3f291610eee1d3c10b8336811f01a4222804b0946235435786b300de2bec0d6800b167e27ec1cf8a6f1476064c72a8e3508062d5a034c7f7094601a4265900d041224b2034c7f7094601a427584f5018e20e418f88250f8e178c03484eb018e128c3fb8839063e209483a804b10221abc27a8b2b018e29dc13887f70946204441286890d66258c05187c7021a0c743f2825d182e023c0a38b3f156e03fc1998d74818f128c46a8c5f101901a6034804b018d03be293852b0c15031e22b806d96ea2bea034c04b0476128c02581c11286031c53b8c0901de2eb4507806d00d204a435c8b2b08ae089c276827b037e337c3818b410e9d09ee50790b2844f115c5ba800b09ee09ec0f6822706ee09743f283ed19d22352113cb3f13f6089c03b427b8c2a19bc33089e50e9d070602581c1047708ec22b4227874224cc06882111372) (ReplayFast.packedGroup 6 0x40bc38284b70bbe169c03b807d16c614d45b5407d837201fc5578b9711ce1fc43f38cb5026501de5b38b93173e06e43f3873b08b101d6225824b0d5e301c8178705146a28cc51b87f10f02083a034c067087a112c0258053182201bc12583bd140a29740dc86af180e40bc3828a6914ce29ac3f3854280cf012c0298c1100de092c00983bd00ce115c03486af0082301c696902f0e0a007c25b85df00ea169c3a58aaf0a8e2ac203aca1f146a28cc42f8a3680d3281452d8c1100de065412586af180e40bc382809a80cf2dd402940098096014c608806f04960024033844b087a29845158b5d032606e43578c07205e2dec03f8b7880cf012c0298c1100de092c00983bd0012019c5ba8457035a1abc02084511a5a40bc00f84b70ab201a4715874b0b4e28aa034c51d0a71019e0048a6080a72bec537804b096200245c087f100ce112c21e8b6f0fce01a425d805312ae206c3c180b1167d014e11f8a3b037226644cd83bd120e22fc41f8b3f01fa025c037825500a501a651d87f11332266c2588ab7097e169c1e5806f0efa1e0c3c087e30e062cfc5d3880d105a3fdc08b915080a703940c9909500f9012e0048069009601d4029805f08860734227866b204222745ae8a230322276c54f858d097e01dc584866916ce18045b14077897e3fd2029c07500a601dc21e8ad880ef01a4357804b00a601dc044808b0cd62274540910b10ea241c4e38ad3053218fc5778cd115ed022e037804b0d4e01a4044807716ea014c22b808b15a62684540408980d22dd40298a1280eb012c03480130012107403a805f08920734227827f0cd6408444e870307d6022424a83cd09763efa044ca2b037206444ef8aa7098a2c247fa8b7b0cd218045bc4075809601a4009805316ea01dc03a808f0cd6408448e90cf113a13d40c18a13037212ec54081ff0eda21cc23689c701122bca047c075009601dc0ff80690d5e2dd40098053001201bc04781b9032612ec3f380950486227469682712202193c10c904f14e61f4442c885b101a24b445d846d0ef21dc4118842310fe182c8bc84632266105470f40958b4e06e409e904f06521f441148a7a811f2dd4509407780a60024571404b80ee110c52e806900ee017c335844f039a11242218009113a29840258a4301ba0db488b408b848609c400f407780a6293a03ac06916ea107422b406980d201c60e684b1001229bc1178b8080d32bec029c07100d21abc029843d05360024045807700f201d45ae808f153e090c44e8d2d2202156419c8a8b16c5023e25f808f221501d6029806900e2022c03b8079012a1abc14d8009075601d4121889d1a5a44043318559067213a43648d1b07621cec598407588962a9c25d80a30e920ce43a580748147440480384ed09ea2ac46a580d1019621846e54095898a44c4047c5a710ea01bc483898281133464194808880ef1abc21e844b053600245158a23075612ec0478a0b0486227469691010ab20ce4519803d00ed023e004844b14561fc40ff83ab087a288c8bb829b051244c41e583b10c7e1e8451b8cd10e920ce401e8d4e8117014c03480710d5e10f4225829b0012269c4ef89db0976022c4db8243113a34b48808559067200f422d8d6109d6239c1d08d4e8117277c3f889db0d5e0f2c04587810cd227dc66889ec81170eec1e081bb0113063c80a806e80e301a43578053087a112c258829b001226c4502807914c2297425d83ab00e2290c121889d1a5a44042ac833914ce01de39d80759ac213ac6a74071875601e43578431023601bc5359021202a247466885f71a663502034ca6f00a610f4258800900ae2e040ff89fb00f22dbc034806f0fc61c0c406877903a62e8c0c788c680d306e482783290fa208a45d14057889628ea025c04b1402280c4fe87e7079a0b4a029c4b10536002402984eb09ea0ec402b8b750d5e114469690cf2202156403781ad014200f4034807100ea0a8c68d4075892a065c6824071968a2de40cb808a80d3295c5308a67097a1cec6b04057896200240348a6e80a712c414d800900a601c45ba8457003e21c403a829b16ea115c00f86af00ae287c4ea8a95221606dc43a863f120e2d4c4708cd1169d015e14d8b7508ae007c24a8057011201dc5054089892a12fc1d58b5a80af125414d8b7508ae007c35786b7136e269c25f854f032245fc0378663219e13b402b4077832201e41d58e4d1a92119c759407590e22d144ef8a2b154e06440d9885910b6358c2368c4b21c234645be80f902422dea038c05309620024034cb8100cf08bc5ab40578536115c7d18057086e137c0338b0480a70a6c004805308ae29bc357801f01ba29844d88a43140a1fc40db910b00f221d443d890712b6077c470863914ce206c6688aa480a72dd4537401f8026007a025c4bf097628fa00fc4d114a1005688189d8801300541de804b094600242648041003e2bea020c24b09ed007e00484c9002a0ef402584a3003e0b543bf8331161610a41c684f702aa075a00fc4a30012132400a8a8f0082014c3e883bd009601a435984f704be056c59f8ab7003e0e84038832f098e1e0c7d791a11f660cfc7ab401f87423fb4359825f18fa1fdc00f84df0e9202242638d6880e3057c192843f0e9d0026004804100a61f4400a87f70096128c22b87e3082201bc4648afb0d5e)) (q (ReplayFast.packedGroup 6 0x25ec2758009018a098c6da843318f200bc13a896a8047098c132848512f6002406280e312d2098c13284850de21bac011878f12ee03bc3c18f908047098c13284850012031400d826100462f1c1c68db5022e44140178984804703a41318265090a0024062801b04c2008c1db83b512ba25cc1338f331dfe107c4bf844512c2026403c8d2881df098c13284850de20984375878f12ee1e0c7e6834f1ed103a61318265090a002406282611f7e3e0c7ae8f2d069e03a41338977076a25ca071c97b0012031413182650926038c07780f11b3e3cb417d846118f2002c017c009003600a401740f181de25ec00480c5092600b400d84651e6613d41fd800b081a3972077c97b001203142498263005a006c1328f831e1a0fec72384f5081a002a071c009018a098c00d80291b6a038c07640e984ca1412071c009018a25ec2498041001502a65e38117071901ae14887ab00d603d421985a502f50246049809105461d2474a409d8fee435a04ac2cb09ed015659d8b5680a70c3c789402f980e03b2015c4cd082d007601586ef0de61bdc37486e10da61abc017801d09fa264c58080530bee40ac3bc86c7126a44aa015c6e10dd21bdc37986ef0da6263c01786af002615fc00e86ef00561b8400487050ef603c406286ef00562a1c575809505cd014e01784fb09fe22d2021c5a5129d00c63c5896c804b073c2688236801f0b7c0214005888a185433781c7000a1f5c66d40058cde18540e387eb0dce00144a886b3004a111c222803100a601540078c8107de40f40548bf50ef210a421382530d6e40b48b8873115d2248440c879b0f423f7a007c05301fe11142238025001e00140e3866f0c2a272c04e84d5078d02763fb87eb0dd209ac297866105ae0f1a02ac05301fe1fac3748005038e19bc30a86bb0cc214bc02a87f71396135c1354055800a071c30a866f0fd61aec330852f004a111c04e8031088a25443738c8103f22e32029c445088e00941e4800e8063111c012800f088a071c3f5803108760a341e34031888a111c012800f0792111409a842f088a111c012800f0cde18540e389bf0fd61bac374800500aa0dd41b387490e7214bc074805301c600c45c640538c1e182c018805281c71acc337833501c640f40f68c8a81d31acc00281c70cde068c077903c80b33dc414f8d6e80ab11142238025078e003a029c0e3066900c633787790c16208a012c4450d6624c45c6400f888a04d401287eb038e19bc30a8445088e00c4007828d0e5a10bc21486910d2612241a18c5d00a6297c66782ab157100c622384450cde1acc018805500b22bd41d681ef0aae18c202cc445088e47ac01840558d6e2b9c3a483ac8063009402a805900aa009435980310fee1c843a1403180aa001401286150cde071c3f586610a5e1bac37486e50d6602d401889cb05d21d0a02ac005004a111422386150cde071c66d91710fd6198429780e90dd61ba435987fd00aa079c05a8d070c6101560028025088a111c30a866f038e336c8b887eb0cc214bc07487fd0d6603ec02a81890f8903ee37586e90cde1acc30a80fb0c62166485c85bd1b6a2c3a07dc1ed03de2f043a78ae681d31b6c35986330ff6068c0f681ef1a821d3c55c80e904de2b9a074c6eb0dd22bac07080a2804b009435982bf000a185433781c719b61fac330852f0e62003c8b88025001226fc37586e90dca1acc19b8331016600c44e581a3236640f40748447013a2fb43a780ef072a2c7c11e8ae681df109c1d9818c80e31ea43da8fe2804b1de400281c70cde1acc30a8025064a03bc3fd80710a3503be01287790fd61bac3748005038e19bc35986150ffa03bc05a8cdb0cc240f429781a317ee3f92077c0090fad00963bc8009000a1acc19780250ffa1f5c02a40258ef2071c33786b30c2a18cc3fd802500e31c7c66d40558cde18540e389bf0afa1fac37586e919b61984350903d0a5e02f468340058cde01540028445088e208c573405581f603fc0d286330fb604fc359801d003601c430a866f038e1acc46e80550a2626fc30482470c15001630a89510cde071c00d801d0d6624340d2813f088a111c31987db01de03fc07d800500aa14844a388dd0a2604143a7810902e201c44df860a800b001400786f91fee0b62084c2a7213624ac695410581f603fc0d2813f0d66015430a81c70cde18cc3ed8513003a006c2ef8071104626fc55940fb81fe1acc0e38447088a19bc48688dd0a2603ec06282470792072207dc0ff088a254407d40ff802611145c640fb94c609d45a440ef888a1f5a072c0e506220c3c6ca40e59b0a0c5474040df95d610cc28b872081bb0314066c4f108a5031e59b8432816302c418183111d7502c6739830b1d0102be24c82671ced02ae6c58d8d06063612053c39b1e3e3c241a78efc81472bac13684328137303c8b983e8812b0dac1b4885c811f1ac43fd408b8bda1cec2a34089843627fc4f5407f936626a467f899c80fb1abc69691010c1501d63598cb280e341c465b40698fa21f8c07d40539952329c139404b8e9e2bea004c00900be012c60880708013012c0298c1100de092c0048a4f16ea1abc6038a13205e1c145798aef0a6a2bda033ca7b14f21d2c0878a7c8013012c0298c1100de0024033806900ea199c0c981ff087a184c1258013077a1abc0208c071a5a) (ReplayFast.packedGroup 6 0x1f54526405b80b6304402f8a4f1152016c022824b1822017c3a480991d71016e00480c500ba0e9c0098041096e304403780070496301c22886711a5a17fc02e80650b4e177c331806f0326184c0098009018a019c06a808b00b62abc24b834916f1019e03b801f1561019600480c5146a1dac5198a370f0200fa02ec013008212dc608824b08a219c46038d2d0bfe017c03780070012031450981930b4e019c1a484ad003e239c04f806b15e62bbc5e48905118a23ec10e85c115bd016e72688ad1b91001e227806d0896001a02aca6f028a2e02003c055000e2dd4004827514dd00860108f4705ee3e5a010c31105fe3c4a003c4f10012031422280070026139c11a84a5001203141338b6f17020e9c25d8f1e800f0a6c122800900421d24049800700ba437c301817c800f0024003829b004203145758c99048a03a427b4021803a001c225800305360024062808701660084168806501262efc30d805b01220a8c133808d23523bfa048c0911e6e2c6c7d3409181220c0c1888fb881233d1c1858f2480cb0914032408d85360a8c24c8044810f001c225829b048a00240628dd1010e1d3c58a8172810f0a6c04982a3015e011639d8a6680430074003844b000611141228009157602cc0108087011a2efc85c861b01ba120c1f38045075a062a022c09303ce07dc0f7844508960a6c00480c5015a0f7434286db0c621f9402a806f04ce208463484051829008614d80090e9e2c540bd85a504f21e8a003c44508960a6c00480c5059a36d4484805d008a001c05682bb012203b4862827900aa084c14b8267004231443f683ed0cc23c6c0f883f71c6903b614d8009018a36d448482cd008a02b422282450b4a01ac0bd838509ed02b600e844b0006111414d8009010e016c1ee861b01c209e2048ce95055e0aac15d82f11a49011600480c5053636d4484805d1d2a05dc152804480bb435486f87490a4e16ac2d288d8808b0a6c2258009018a05dc81489091b6a11140ea8e950e9e0a848d4809303de02445f58f090932079c71a80e31c023c841fb80450e2a017405684f91e3646fc3e3817f0fca18740cd40e980121c22035c46b00d503961bc825a81c71e4478e40dd803a07bc58140a79e2e0c3c6e1407981ca0c4a014c28b094a01e401480978012031427884f3074901e603c80a7012e002427984f1005203144b7801d016606bc0048a0709e2410c079801901ba083425680fd00bd037609d86071179025e2788096814f13cc27880290012037406240978052002406284f3061901e6004802909e6025c359880b0ec613c403c4097814e00a400486fb0276004c28c82e90ec61b74372880b0d0e13c40d68587012e07c40f281ef00be111465881a6814f00240628029002613c4053826701c601bc0748e3f0f6a38d2074c19714dd038e278800909e6038c06240a7801213c427980c5014e038e359880b01bb16143b140a78026025e02f8afa80f300242c280c48053007409d80030026002406284a510022024402823509e600a43ad8323208630f4631877b06e6005c284812b012e01bc28c84e700be01e422280a7032a037460a83ff0b7901e638986cc805300a42228009218a1294062813b00260fac27880791ea61eba03cc029001209e422790d50276139c27884a5218a0fac27980c5046a2014001801301e6006407a829700f21c4c0e184ad022a0e4a03cc013001203146b58f3f15f500a60148009018a08d4009807901bb099c57d40a7802628ea03cc4f1001204ec27980c5100a202422986970f7a22048b3806e805300a400488051012129409d8013018a13c4273805f08861a5c3898a988053004c53780a7088604ec2528009218a0fac03c80c501aa029c11a880510121da40098a3b170206440ff80dd1fde21ac44f80e300be1a5c3d783fd0051038e0098491001203141cc83b5062e0b2459f40dd803a002406280d50276004c24881ff1fde21a443588b7113e0c6406e83991006017c20480fd075204b206ec491073a0c62053c00900f209e405486a901ba13cc00480c5046a004c248802509a221e457d81fb1476099c0cf89fb163a2cfc83d84f1014d037603c8009018a129405480d5046a1da4009849101ba28a4570819104ce0e9c18c82771141037603c8009018a02a406a82350ed207fc06e80d5002612445108ad70322099c1d38fef02820c6206ec013092227243fc91031196284444f87a904ce0c62054c01314dd020e279800901b901e60098ba2805f2fa401785eb13e100be5f48b9c805b004c446402982ba3e04795402387660312001c0031315006e13185950105000e011801300120314131801b0052099427884e700061ebc19e80ed167e098c13080a88007008c27384f1094a002406282350026098c016801b000600bc4c283cd08ca01e454c850703523e8440280a500be25d2017c02f013300244c840038006008c27982631ce101e62228980800700bc01184e7094a002406282350026098c014826507fa0fec4c28079100a2c840f5864903624194001808e80f300240628023046a099c278801304c60264177402f8046139c27884a50012031411a801304c601e413383fb005e391404cd065089e2bea03cc26304ca3c7c2d78984805f139c27884a50012031411a801304c60ff44c284650a0e20147da40238046))) (q (q (ReplayFast.packedGroup 6 0x13ac04640a7801203c447183811ba2003c04ac7a1030d02262258088811b002427b800f1ba2037c57d800b0f7605f2044c0290012062c025875b23161c5c38a80110156471c224808d076e03c40908b73002e009c03781ab011102360148009015603841b5808d01ae152c017c02f11be0552046c02905be067401e404b80220024014809a80832a3405382fd05ee36b2008c00917de00440af81631a5a04b40b080290ea2002a008c00917de00a4008844900be304400cc08d0015004600c800917de00a40088167012a0064014800917de00440b3875d00110046004811521aa0064004802917de06a402080f509ee062c0d3814f0bb2004402540f58352006407a41a98032002401484ed05961d7207ac009022a00a407a8bef09ee053c0d38b590eb62aec8c5878d0fee1c541ca880f15820a5a0d3c7730f723a5200cc00917de00a419584eb09ea0edc6968b590016006421e808c8033002400c81a7090a258c83a88d4834f34b401e418d831a3b4a044c1a7114d00be2ef802f201602220d3d167061e138a0d2cea71da20bdc73e41a386b2068c17f83111e21068e7ca82f71e89067e2cf8114831b3aa417b8e7e80a70be402982fd03190676228807d0c9615e20cdcf991fba0bdc7a541979bd23f741878f4a831b0bdc6d4418b8eb220b40c4c715231500860108b7e830f378c6d683031ba9060e04d810900f10606889874880a7014c6df417f8b4a2fba098c30f1c0204c4693417d9efa36720bdc0090e16046c3514177817204820b9cbc921a2159a049c4a5012505b6222816c8083004c020412b8256002207ec0fd001105c62f381d882df0194408416d88822d2a0aec16d02de0574693416f860e0c2c694416d9aa234bc1818d5a82bb0c446a440ab82ba02ac1848a9c82bb02ac759830f1ce5056e1f8820282af193488f40fb88ee03ea0aaced11b220c3c73e40d981b218a4718414d8b46254a0a4c01304a1051e7918f9f07f6393a0a2c01300122e320a1cc2518620c145e841418276004c1458b48827f081c26c8752809b0bb4026408b85da022a04fc2ed013d0266176809881cb0bb4388409d85da027206fc2ed01c9031617680de80eb01d406240a385da028a004c009018904f6176818682670bb441e412d85da1622040c2ed0101018e176806282570bb40a1406185da0182094c2ed21dd048e1768a2682430bb40f0411d9172031200cc2ed003103d617680f482370bb4390411785da1c1a08ac2ed04f104461768530821f16d4062410d85da147a085c2ed064d042617685bc820f0bb408e410585da318a07fc2ed04d103f6176810681f70bb43b140f385da1d92078c2ed187903be1768bae81db0bb422640e985da44aa06dc2ed01b50046176801081c70bb482140e185da0f0a06bc2ed05d1035617682e681971ddc06240bf8026203205ac779018902be0098d330fbe2bb2056c67900dd016e004857a809b43bc0f185190d6202d2007c00f0012031402d80ac801f013400780c300120314057808715d610f404c801a809b00240628087018636d4575800f015e0c3c1848c510f8610f4222804d02ae02e4700808d02d602fc0658e350b7a349c10887fd0262038c4d5404d801e0024062843d015e023402680bf8d6a034a046c009018a00ec00d404d810e002406280c315d61fdc4078715001e36d43ad843d1ba202bc00480c5011a022c00dca6f09322d5a007c009018a02fc057830f061203543a7800f03e639ca007c0d700120314057830f0612021c0618aeb1b6a1d6c22b80a10196055c08387f716e613dc037800f01161f84016400f801203140ab87f715d636d43ad81070502078400d897d049e024c0078411081e01343db8e350c3e3c8206bc009018a02bc1878309000e00ec22b8a6f092e08447398b811c6a13b43fb828116e63d2206ac0870012031406180bf1ba202bc18783091b6a035c3d08f28817f021c26f80d5010e002406280c315d636d43ad870f0ef61ad4057830f06123bf462887c3017e055c08388d51e3e067478d841f16dd02fe6288009018a36d4575875b0e1e1dec35a8063004e02f405f82df0d421ff43e687b71e362e041fc814514dd035600480c5010e030c0768aea815f0024062808701862bac06a80af01c2002c07480ed80120262074c009018a021c575800b00762dd478e8dd105760a840508f55200e09e41ee40e1810e035478e8009018a02bc1338009018a002c01d843d14b6037606789d481ab002406283a7015f021c00480c5001600ec056ca4f019e271a04fcc630e3902663a4900721bd00f600480c500162e0424b8a6e806f00f401b40938fee002416787528117401c3bd405b80b62bea015c7f70055021e27884f30012031411a8013001203147ce8afa803b08d4406400f803a003a03ac01d00e901de00e85f880db0074070406b803a042a033c01d0221019600e9070807f00747fc403b9152016c1db803f0f2600ec1df8c110496004c6968c07194205a40b780650e9200240628ef31dce347c6cb853d01aa2e4a032c7490f423b4c3d08749001203146c9830f1cfd0176519873b142500fe12587d48077092c3ea803f1152016c1df83b70496001c3c98d2d0e9201140b78a570f0600ec6b8403f8496108402d83bf076e29143c188a914923044037824b00120314525876b007e) (ReplayFast.packedGroup 6 0x314483824120722ab201cc005145a2e3453286af00e2218c8679021018a00e400a8605128a09042ff8b8517062ab45c386a90a6e07f489c4039971a29940028a2d00e2218c8108039170e17dc0554039800a29945c68a2d00e2218c09780c52042177c33580390d5e004c04a8b85200e2e0c334807b0182213c59780f900461f8c879402394ca2e348038b830a4600145168669219e093481085df00261c0c33586150d5e262c35b8b4b008e2d8426d90ad039e350c7ff869f150a008c0848123007e0104399859a818b00145168a6501a62e32055c00514ca2e34516807110c6433c097824d204202bc01c86af00261adc6688b83050e01ec3f18b4b0cbe03ac6738cef19da12542e387fd16ee081c30340958d5215bc2c988f111ea23ec48385bf0c8218dc0ed40718d5e064c3338095170633448038945170e01c45c280150ade45bc06287d103fe00b43fb8b76812b064c3538173170a01d43e886251216243c476884d106621bc04a80150be601ec46b814b0f76374a04acbbb155a07f410a40758d4e004c016880d0fee02d45bb84970a9e2ab45dd8119002900e60028a2d171a2994357877d0f022e1c6688b3317062e1401c88630a06159c8688744807329945c686af0f022e1c6688b830efa2ccc3c18b2f0f4e1e843d48005145a02bc81082870bfe1f8c00a8b4b0cbe03ac03d819110fa33946758499075e1d22002cb8d14ca1abc00986731e0224c44118aad002a177c06b8b8501a201d45c38cd1170600145f7876b007225440658b4b0f4202aa01cca65171a1abc49880151e022ab433988230bbe035c5c28075170e33445c1800507521dac0688863012a29fc01c8b4b0fa2152c5bb40cb94ca035c5c28b8d0d5e3c045568931002a19cc41185df00ea2e1c6688b83000a1dac5f780d1002602bc4a88b4b093237848c68de280eb03443c082010f6a224a002ca65171a1abc498801501ae2e1406886731046177c7808aad1316004c06f8b770daa1fdc3b480cb005a1f44310886312a201d45a5800516c2044c89881bd10ed037e5328b8d0d5e24c400a80d7170a03447808aad03fa12fc06f87a10f3603c4439846d11e62bfc2b3849510c625445a540f181a23c0455681fd1316004c898822316c219040788863015e001403a40f18ace150411240df94ca1fc45c68f01155a12fc3578931002a035c5c281fd07962d8407882230c86206c06f895481e329943f88b8d1e022ab435783cb16c224c400a80d7170a07f443980df88da2bfc24a816c81af29945c686731046177c3578931002a3c045569007176e2e0c5c38781020203dc56188471206236c43d88a5144a2dda069c18f032240545a540c58326184c3548d1911d221943e891250fde00b205dd007211617dc8109122815712646ef8de1017603fa053c625202e22aa050c8bd0fca462c8be40958ed62e0c5c58a7f0a0619942b386a511ea23e436888a30c46101c2028318811302246e7407193c617ac5c34069833601a417f83111e2d0166188807106ca016415682a11a7501c618882f700420ab46a2406996ca066a012c7ad004901265f78008805f401c37680090026039c024804f02ba138402f8036804b1e840cd401f94621eec0384019803204e4184830f18a100763b08757121100564f189b1002a00443b78775005e002400e89fb011627544d389ed0cd2007c4fc90cf2042090c2ef85f7136e27dc0db87810a46011c4ed81710886271a00fc015002200bc4d3801d13aa0644004849913f6004c30e81ad00d226dc12183491a5a277c2fb910313ee276c3c08025003e46b472f40698d4e002400e80150022275424c802f134e1ad424d89a10fa223544ef401d93f6016c4fc813b002a004435a802f0012269c00e892d11aa277c24b854f136e090c21e889d13b6193c08f80a0803b00bc4d3805b0fa201a44828d63003a277c21e834913b644c44db401d93f218d40044015805e002400a83f3003a1f443f189f913620254357870b134e18d44ef40a191ce08ca04ac7e313f22694034890f087a20cc4a589d8802b00bc04a80130282021c2528443134a26bc00a89dc812b00bc00489b113aa02544fd89a70932064438589df018a440c27a89db2202433c22189ed014206b441b89c6812b1abc4fd402f96ea27ea00cc09502710046008802f0032023627a84f301090066055808d003200bc121875b0022002427980a723161edc387800b1ba21eec3d08d9d030e100c19f81cd1efa2bea046c02f003208fc0698008803300bc00480190496034c00c808d01571d6c0c48008811b1abc3ad802f0492002446a8105004e023402d8dc4811b005c017824900260044004806f20b246ac8c5870f09ea023200cc02f09e6006204acbdd06062f4a00cc02f0032093c3ad80110012462c38780a701560254227800e815700246e8833f132e07cc6918afa812b002404a8dd0814f13d4017400d86d60032046cad10f763742044cfa5061e3c8a00cc02f09e6001c00484f514de28ec00c800b156e125c2248b81001e2dcc056407d899a2142017c02f1c4e00240178029039a012e1158a6e805f0024025875b231600a40c580890022023427b91c700fa0064014800901c20dac017407da38e00a4004818b0d6e34b422886bd007601f4323864b161a1772046c7150e1e029c3fb802d0e1e)) (q (ReplayFast.packedGroup 6 0x43403083731f8a10f4026404f8006001427a8908809b1fcc3fe815a809700140268003001a012c009404d801a2d5a024c0031abd011e04d801280832ef40d54039811e0252019c0030066452201bc005000610640068a6f04562d5a019c00301120c0c1848da6805b01243769007006d00a6001875c804b000c03c40218006031a00fc003001500760018b12802b2034001c029002a001400484f1074a0014008801d0b5a008400188050149000e001801f09e6052200fc01f028a04ec0028011004a013c2d5802d16aa201403d402d803e001400880250b5a16ac2ce802d0276001c0d68805100218aa016c01f000a00442788145002a114c0c2869f0d2604ec023804c800700a40018025802a051406680048007051409d8003009e00a401284e7000900a62798004804b01ac033401f802a025c002401d81060056009813509e2001400e801f064602cc07d8075100a00442ce85ad06e616ac09d8899002a014c094401f803e008602f8086803f13cc0a1801d00221ac430a88010eb61294085401d80521294043805f09e60c3405981af219603ec372862f008200cc7fd801e802b050427980d880270024002400d801a296c00a80250046433c5ba81ad00de003401d800901ba088450f400d96ea002400e8499092600845308457233e005400984c909ee433c006803b00121f9422887c701c243240ab4021802a389a00ec02d003a0054867800d0012004c35b805100e222f43f280210d5e11445ba8d2d0fe6028404586e70f8e165c2fb853f152e1e3401c810900c611f41da836502ae115a028c013002a009400886ad0d8e167c37690cf072d00b600a8023004b02fc010c015219e003400187e50dce009200ec015219e004c27b805f0042008c48480b301fa004c00e800919322f8c04840238022169435686c680430054867801309ee1a8c04280110eb61bb4095910e802b003401d80090006004c35b82430492008430a86ab0cd600b4054882300461b9402880110ffa022c5db859f029a18c40d0816b1056049427a8085011e01640348137002901a624c89b1075204c46ce83f51b8d016627a801300a200840118009001a000c05486e50116073415180991ba10146010866b0d560024009803b09ea0142011c021049200ec004810d00462fba028c0a3121a1a8a016c021001200ec1248dc5021a06640b58aed0d56000c00990210152067c064402189ea0082012c0130d5e05ba010c249035a01bc0048013004200940089007005a017c007892f152e3744151819500b900b60128011200e00843e88249035a01bc121800d0076002400980430b4a1f9454b87c7034e0b2c02f910f02ae0cfc028807f074e00b44ea4051875200b41518fbb10323eba016c1470f721e9c7dd40258076002400986a312122fbc356817a804302fc12481ad00de00ec004801300221ab480380210b3e169404288d5005a041408880b902ea09644ea83a9026e04c456840218022401c3568009002600840d3805f01310086008800911aa2aec4678104801b00343ba8010801b004c8b086dd001200ec0128bef0db6008405d878d001a0924803813d021a433438c801300a213d4048405180121eec3d087ad17c628c40348fe11cda3d2c6b98ae50a7a016420083b5159d009600680130049008600680130e360084012c4f50d45008601d8009002601445f780a3204e16840d187b90041003636d803b0012009438d800d17de16a42d086c6801b0024009800c804b1b6c0048013004a00363ec8013150e1a8c004800d0f421eb40cb40258dba1b6c01d800900262fbc35680bb0f1a1c2c0728025004102a635580130e0602bc0328811007e0042033c0e900cd025655d84831599023e34f86930d321a34240810880f705ac047851880eb11bc08240718c2a4462029c0070359011e00390cc808301042398807100a050400980a9026a002427384f309e2021c02f844f088618b40148a3b17022dbc1e683011e5e2adc08380e30b6d010640288070e1604d201cc0410f42014a011d0cd09c100165c6801314ca1abc0028a2d00721da440688110fa21fdc5bb8023002a01c40238b8680e314a42ff8aad2042442c431832d10e5008e5328b8d0d5e004c01c876910221fdc5bb81ff0f661eb43da8005145a008c0388b8719a22e0c03d814b1092212c23688eb120e22ac6e98863018a235a038c023000a28b45328b8d0d5e004c01c876910221fdc5bb81ff0fde20343e887b30f5a1e6c3da80711706401c5c288e902a6218c3f18b4a80e319a403d83211385008e0028a2d14ca04bc5c686af002600e43b48811101a1e6c06180d1170a401c48f868b17062e1c280866900f603040938022807300145168a65171a004c01c80c300e2005406880cf170a047405a9007101a1a2c48f8b830a022e1c334807b0182049c3c08023909e2cbc43180f90fc6008a038c039018600145168b8d14ca1abc4a28b83008e2e1c29485ff155a408436088630c96064c0388b850bda2f241e889050ada18f2038c6af0bfe1b0432586c700262ccc48f810f205642c407681590a76069a023c005145a29945c686af128a2e0c3348523008e23445dd866b155a218c0db81fd0c2601d43e88625120a358c488881720e5011e2dd8005145a29945c686af128a2e0c3348b8505ea14dc43188ff219e) (q (ReplayFast.packedGroup 5 0x540318bcd061e305200acbcb061e304a007c001001a000c004800f02ca05a400e86ff1915003e0068003001213d4012400d80760002001c0090016003c2658003001a2d6400c400d801e002400f84ed0161000e005800f099600340ee8001001200f4001804f08fa11fc0bb8011029a05e2007c00b001a00040038009002a004435a844916e62354007806f006e008402a8a3b032629ba010c00b001a077400a80110026002435a89bb00b21a6403180bd11aa1f445b9806f0002012c3ba80230fee0a04015800702be053c073806d051e14bc03981b500c90056005800d00a2104400a401989da00a2006c01b0011000602484f5001200340238021009e004435a800300c60004005801b00ce26ec02b400d80020024006800b04ae2fba006c0110b3a16b4010875b01660004005800d040e1dd45af88d501261044038400d80ce000602484ed09ea008413180090d6e00341248243089200cc06180b301022fbc016812916aa04cc356900709c200bc3a4806f16b22aec021817f0b3a191c32580010072080c3e88077003200c40fd899f014e226c1d380451a9d00ce0248243001a112412484f50012013c0088099200e00fc3dc874b00ba00cc2cf891d00de003c33c8045149d012603490cf001a112c21e86b70042002402486af08a2017c02d8647004e46ac012804d00c10126034804900a60084131800909960b7c01580ef06ca132c006818108a2467c3cf807680d3012401080090016132c170802b01b6230c033c00b00122adc53789fb0036033c2258b73015a28ea00dc01b003d014e1da8449089e00ac00691650015012601080090092002c3578052809300240108049013a03cc034812102ee01f405e853f00cd01a60048021004a012604e8b5900922fba010c02100260042010c0210011019e59f89fb14de2adc067881e80cb28ec82f8a6e80331ff4350400380060062030c0030305017e001809e80b7000c08d405980061d4a02bc003027d0156001892e80a7000c08b405180062092027c0030d45012e0018fec808f000c420403f8006374201ec003010900ae00184f680172e04001800b0012124c02a402380061ad403280230fba203a011c00300ca00fc6af40138006011c002803d002600a458985a50046069400587a70f7200ac1db8151077e063415e8ead05ee3a0a015c003002600f400280471626008c02586b5009e00ac5b988d514de2adc4fd806f0fa21c9402b404f80062c4c01183f300a9011e0018047007b00140468003000a012c35a803d11aa13b40814031806202dc815403d8006004c002804b009e00f42ce86b516ea301c02d82430086) (ReplayFast.packedGroup 2 0xa003453780090002003400183b7001e004400986b5001623543b780d5004e001c00b804116b2007c00a840b0422006430a8bcf00de13bc0c98be5006a286200cc00d0006003c00083b70012004435a801300c6077400d401596b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31536 : (runProg 6 (evenMask 217) (s31536,get4 s31536 0) p31536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h63 h64 h78 h82 h92 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u56 Z3269 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have good : Claims4 f s31536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3193 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),(R Z4908 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1324,Z6136,Z1324,Z1324⟩,⟨Z2086,(R Z7070 u82 82),Z2086,Z2086⟩⟩,⟨⟨Z162,Z3491,Z162,Z162⟩,⟨Z959,(R (R Z5205 u60 60) u124 124),Z959,Z959⟩,⟨Z1509,Z6404,Z1509,Z1509⟩,⟨(R u45 Z2310 45),(R (R Z7303 u16 16) u82 82),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z309,Z3684,Z309,Z309⟩,⟨Z1105,Z5420,Z1105,Z1105⟩,⟨Z1731,Z6745,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z7403 u82 82),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4494 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1189,(R (R (R Z5744 u48 48) u60 60) u124 124),Z1189,Z1189⟩,⟨Z1944,Z6909,Z1944,Z1944⟩,⟨(R u63 (R u56 Z2795 56) 63),Z7576,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4997 u48 48),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1382 u28 28),Z6220,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2176,(R Z7176 u16 16),Z2176,Z2176⟩⟩,⟨⟨Z192,Z3533,Z192,Z192⟩,⟨Z993,(R Z5258 u32 32),Z993,Z993⟩,⟨(R (R Z1545 u32 32) u62 62),Z6452,(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u109 Z2328 109),(R Z7323 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z346,Z3738,Z346,Z346⟩,⟨Z1129,Z5521,Z1129,Z1129⟩,⟨Z1784,(R Z6777 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7427 u82 82),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z485,Z4744,Z485,Z485⟩,⟨(R u56 Z1208 56),(R (R Z5825 u60 60) u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1982,(R Z6937 u82 82),Z1982,Z1982⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7639,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z812,(R (R Z5063 u32 32) u78 78),Z812,Z812⟩,⟨(R u92 Z1442 92),(R Z6280 u16 16),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2223 43),(R Z7200 u82 82),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z244,Z3578,Z244,Z244⟩,⟨Z1034,Z5331,Z1034,Z1034⟩,⟨Z1589,Z6576,Z1589,Z1589⟩,⟨(R Z2482 u128 128),(R Z7344 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z369,Z3842,Z369,Z369⟩,⟨Z1152,(R (R Z5595 u60 60) u124 124),Z1152,Z1152⟩,⟨Z1858,Z6810,Z1858,Z1858⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7464 u82 82),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4792,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1249 u120 120),Z6008,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2018 u47 47),Z6967,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u56 Z2863 56),Z7701,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1468,(R Z6332 u82 82),Z1468,Z1468⟩,⟨(R u107 Z2241 107),Z7263,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z277,Z3637,Z277,Z277⟩,⟨Z1083,(R Z5368 u48 48),Z1083,Z1083⟩,⟨(R Z1622 u127 127),Z6714,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2509 113),(R Z7374 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z391,Z4078,Z391,Z391⟩,⟨Z1168,(R (R (R Z5669 u32 32) u60 60) u124 124),Z1168,Z1168⟩,⟨Z1884,Z6858,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z7531,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4860 u32 32),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1287,Z6066,Z1287,Z1287⟩,⟨Z2050,Z7005,Z2050,Z2050⟩,⟨(R u126 Z2990 126),Z7827,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3204 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 Z663 109),(R Z4932 u48 48),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1328 u28 28),Z6156,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2096 u120 120),Z7098,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z174,Z3498,Z174,Z174⟩,⟨Z969,Z5211,Z969,Z969⟩,⟨Z1515,Z6418,Z1515,Z1515⟩,⟨(R u109 Z2315 109),(R Z7308 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z326,Z3710,Z326,Z326⟩,⟨Z1109,(R (R Z5440 u60 60) u124 124),Z1109,Z1109⟩,⟨Z1755,Z6759,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z7411 u82 82),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4577 u32 32) u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1193,(R (R Z5774 u32 32) u48 48),Z1193,Z1193⟩,⟨Z1959,(R Z6919 u16 16),Z1959,Z1959⟩,⟨Z2829,Z7597,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z750 u47 47),(R Z5007 u48 48),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u92 Z1388 92),(R Z6240 u16 16),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2197,(R Z7182 u16 16),Z2197,Z2197⟩⟩,⟨⟨(R u1 Z200 1),Z3546,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1001,(R Z5271 u32 32),Z1001,Z1001⟩,⟨(R u126 Z1552 126),Z6464,(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u45 Z2338 45),(R Z7327 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z350,Z3763,Z350,Z350⟩,⟨Z1136,(R Z5532 u32 32),Z1136,Z1136⟩,⟨(R u107 Z1819 107),(R Z6784 u82 82),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R Z7431 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4752 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1217 56),(R (R (R Z5854 u48 48) u60 60) u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1987,(R Z6941 u82 82),Z1987,Z1987⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7656,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z822,(R Z5079 u78 78),Z822,Z822⟩,⟨(R u92 Z1450 92),(R Z6288 u16 16),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u107 Z2227 107),Z7223,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z256,Z3593,Z256,Z256⟩,⟨Z1044,(R (R Z5337 u60 60) u124 124),Z1044,Z1044⟩,⟨Z1599,Z6590,Z1599,Z1599⟩,⟨(R Z2486 u128 128),(R Z7349 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),Z3861,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1156,(R (R Z5612 u32 32) u48 48),Z1156,Z1156⟩,⟨Z1866,Z6820,Z1866,Z1866⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7480 u82 82),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4803 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1253 u120 120),Z6032,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2026,Z6973,Z2026,Z2026⟩,⟨(R u113 Z2930 113),Z7771,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3454,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z895,(R (R (R Z5169 u60 60) u78 78) u124 124),Z895,Z895⟩,⟨Z1490,(R Z6344 u82 82),Z1490,Z1490⟩,⟨(R u43 Z2251 43),Z7278,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z289,Z3653,Z289,Z289⟩,⟨Z1093,(R (R (R Z5379 u32 32) u60 60) u124 124),Z1093,Z1093⟩,⟨Z1653,Z6725,Z1653,Z1653⟩,⟨(R u113 Z2513 113),(R Z7381 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z395,(R Z4146 u78 78),Z395,Z395⟩,⟨Z1177,(R Z5688 u48 48),Z1177,Z1177⟩,⟨Z1888,Z6870,Z1888,Z1888⟩,⟨Z2734,Z7536,Z2734,Z2734⟩⟩,⟨⟨(R u92 Z599 92),Z4870,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1301,Z6076,Z1301,Z1301⟩,⟨Z2056,Z7031,Z2056,Z2056⟩,(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u126 Z3208 126) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z688,(R Z4947 u48 48),Z688,Z688⟩,⟨(R u92 Z1337 92),(R Z6172 u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2101 u120 120),Z7139,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z184,Z3506,Z184,Z184⟩,⟨Z983,(R Z5225 u32 32),Z983,Z983⟩,⟨Z1519,Z6428,Z1519,Z1519⟩,⟨(R u109 Z2320 109),(R Z7313 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z332,Z3716,Z332,Z332⟩,⟨Z1113,(R (R Z5478 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1772,(R Z6767 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R Z7417 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,(R (R Z4612 u60 60) u124 124),Z471,Z471⟩,⟨Z1197,(R Z5791 u48 48),Z1197,Z1197⟩,⟨Z1966,(R Z6926 u16 16),Z1966,Z1966⟩,⟨(R Z2836 u120 120),Z7602,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z772,Z5023,Z772,Z772⟩,⟨(R u92 Z1392 92),(R Z6248 u16 16),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2203,(R Z7186 u16 16),Z2203,Z2203⟩⟩,⟨⟨(R u65 Z225 65),Z3557,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1020 92),(R (R Z5289 u60 60) u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u126 Z1560 126),Z6480,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 Z2360 109),(R Z7332 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z354,Z3773,Z354,Z354⟩,⟨(R Z1143 u82 82),(R (R Z5556 u60 60) u124 124),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1833,(R Z6790 u82 82),Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z7442 u82 82),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1229,(R Z5972 u82 82),Z1229,Z1229⟩,⟨Z1991,Z6947,Z1991,Z1991⟩,⟨(R u56 Z2853 56),Z7663,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z826 u78 78),(R Z5096 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u92 Z1460 92),(R Z6302 u82 82),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u107 Z2232 107),Z7233,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z262,Z3598,Z262,Z262⟩,⟨Z1067,(R Z5347 u48 48),Z1067,Z1067⟩,⟨Z1604,Z6616,Z1604,Z1604⟩,⟨(R u49 Z2493 49),(R Z7364 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z382,Z3880,Z382,Z382⟩,⟨Z1160,(R (R Z5629 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1876,Z6825,Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z7492,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4823 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1266,(R Z6040 u16 16),Z1266,Z1266⟩,⟨Z2038,Z6977,Z2038,Z2038⟩,⟨Z2946,Z7778,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z904,Z5194,Z904,Z904⟩,⟨Z1498,Z6368,Z1498,Z1498⟩,⟨(R u107 Z2273 107),(R (R Z7294 u16 16) u82 82),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z296,Z3671,Z296,Z296⟩,⟨Z1097,(R Z5392 u48 48),Z1097,Z1097⟩,⟨(R u92 Z1662 92),(R Z6732 u16 16),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2517 113),(R Z7388 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z399,(R (R Z4244 u60 60) u124 124),Z399,Z399⟩,⟨Z1181,(R Z5708 u32 32),Z1181,Z1181⟩,⟨(R u109 Z1918 109),Z6875,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2769 126),Z7557,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4878 u48 48),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1306,Z6096,Z1306,Z1306⟩,⟨(R u56 Z2065 56),(R Z7055 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u63 Z3220 63) 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),(R Z4974 u48 48),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1349 92),Z6182,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7160,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z188,Z3522,Z188,Z188⟩,⟨Z988,(R Z5248 u32 32),Z988,Z988⟩,⟨Z1536,Z6436,Z1536,Z1536⟩,⟨(R u109 Z2324 109),(R Z7317 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z340,Z3722,Z340,Z340⟩,⟨Z1121,(R (R (R Z5500 u48 48) u60 60) u124 124),Z1121,Z1121⟩,⟨Z1779,(R Z6773 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R Z7421 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z480,(R (R (R Z4698 u48 48) u60 60) u124 124),Z480,Z480⟩,⟨Z1201,(R (R Z5804 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1975,(R Z6930 u16 16),Z1975,Z1975⟩,⟨(R u56 Z2841 56),Z7627,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R (R Z5044 u60 60) u124 124),Z776,Z776⟩,⟨Z1397,(R Z6264 u16 16),Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z7193 u82 82),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3569,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1024 92),(R (R Z5324 u60 60) u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1584,Z6504,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z360,Z3817,Z360,Z360⟩,⟨Z1148,(R Z5567 u48 48),Z1148,Z1148⟩,⟨Z1849,Z6801,Z1849,Z1849⟩,⟨Z2626,(R Z7457 u82 82),Z2626,Z2626⟩⟩,⟨⟨(R u43 Z522 43),Z4785,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1238,Z5984,Z1238,Z1238⟩,⟨Z1995,Z6962,Z1995,Z1995⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7678,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z6314 u82 82),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2237 107),Z7240,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z270,Z3620,Z270,Z270⟩,⟨Z1072,(R (R Z5360 u60 60) u124 124),Z1072,Z1072⟩,⟨Z1612,Z6676,Z1612,Z1612⟩,⟨(R u49 Z2505 49),(R Z7368 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨Z1164,(R Z5653 u32 32),Z1164,Z1164⟩,⟨Z1880,Z6851,Z1880,Z1880⟩,⟨(R u113 Z2713 113),Z7506,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4844 u48 48),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1278,Z6050,Z1278,Z1278⟩,⟨Z2046,Z6983,Z2046,Z2046⟩,⟨(R Z2971 u62 62),Z7787,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z158,Z3465,Z158,Z158⟩,⟨Z908,Z5199,Z908,Z908⟩,⟨Z1503,Z6388,Z1503,Z1503⟩,⟨(R u45 Z2299 45),(R (R Z7299 u16 16) u82 82),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z300,Z3679,Z300,Z300⟩,⟨Z1101,(R (R Z5405 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6736,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7395 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z403,(R (R Z4457 u60 60) u124 124),Z403,Z403⟩,⟨Z1185,(R (R Z5722 u60 60) u124 124),Z1185,Z1185⟩,⟨(R u109 Z1931 109),(R Z6901 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2780 126),Z7570,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z613,(R (R Z4891 u60 60) u124 124),Z613,Z613⟩,⟨Z1314,Z6118,Z1314,Z1314⟩,⟨Z2079,(R Z7060 u16 16),Z2079,Z2079⟩,(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3201 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),(R Z4909 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1325,Z6140,Z1325,Z1325⟩,⟨Z2088,(R Z7073 u82 82),Z2088,Z2088⟩⟩,⟨⟨Z164,Z3493,Z164,Z164⟩,⟨Z960,Z5208,Z960,Z960⟩,⟨Z1510,Z6406,Z1510,Z1510⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7304 u16 16) u82 82),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨Z310,Z3688,Z310,Z310⟩,⟨Z1106,Z5423,Z1106,Z1106⟩,⟨Z1742,(R Z6748 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R Z7405 u82 82),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4516 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1190,(R (R (R Z5758 u32 32) u60 60) u124 124),Z1190,Z1190⟩,⟨Z1949,Z6910,Z1949,Z1949⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7579,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3320,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z4999 u60 60) u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1383 u28 28),(R (R Z6234 u16 16) u82 82),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2177,(R Z7177 u16 16),Z2177,Z2177⟩⟩,⟨⟨Z193,Z3534,Z193,Z193⟩,⟨Z995,Z5262,Z995,Z995⟩,⟨Z1547,Z6458,Z1547,Z1547⟩,⟨Z2329,(R Z7324 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z347,Z3739,Z347,Z347⟩,⟨Z1130,(R Z5522 u32 32),Z1130,Z1130⟩,⟨(R u43 Z1789 43),(R Z6779 u82 82),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R Z7428 u82 82),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z489,Z4745,Z489,Z489⟩,⟨(R u56 Z1211 56),(R (R (R Z5829 u48 48) u60 60) u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1983,(R Z6938 u82 82),Z1983,Z1983⟩,⟨(R u56 Z2846 56),Z7652,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z813,(R (R (R Z5070 u60 60) u78 78) u124 124),Z813,Z813⟩,⟨(R u92 Z1444 92),(R Z6281 u16 16),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2224 43),Z7203,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z247,Z3579,Z247,Z247⟩,⟨(R u92 Z1035 92),Z5333,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u63 Z1590 63),Z6582,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨Z2483,(R Z7345 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z372,Z3847,Z372,Z372⟩,⟨Z1153,(R Z5598 u32 32),Z1153,Z1153⟩,⟨Z1859,Z6812,Z1859,Z1859⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7474 u82 82),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4793,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1250 u120 120),Z6012,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2020 u47 47),Z6968,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2893,Z7703,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5152 u32 32) u48 48) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1471,(R Z6336 u82 82),Z1471,Z1471⟩,⟨Z2242,Z7269,Z2242,Z2242⟩⟩,⟨⟨Z283,Z3639,Z283,Z283⟩,⟨Z1089,(R (R Z5370 u60 60) u124 124),Z1089,Z1089⟩,⟨(R Z1623 u127 127),(R Z6715 u16 16),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2510 113),(R Z7375 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z392,(R (R Z4109 u60 60) u124 124),Z392,Z392⟩,⟨Z1172,(R (R Z5677 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1885,Z6860,Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7533,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z593,(R (R (R Z4865 u32 32) u60 60) u124 124),Z593,Z593⟩,⟨Z1292,Z6068,Z1292,Z1292⟩,⟨(R u56 Z2052 56),Z7006,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 Z2991 126),Z7843,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u126 Z3205 126) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 Z664 109),(R (R Z4934 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1330 u28 28),Z6160,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2098 u120 120),Z7109,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z176,Z3500,Z176,Z176⟩,⟨Z970,(R (R Z5219 u60 60) u124 124),Z970,Z970⟩,⟨Z1516,Z6420,Z1516,Z1516⟩,⟨(R u109 Z2316 109),(R Z7309 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z328,Z3712,Z328,Z328⟩,⟨Z1110,(R (R Z5451 u60 60) u124 124),Z1110,Z1110⟩,⟨Z1756,(R (R Z6764 u16 16) u82 82),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z7412 u82 82),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4578 u32 32) u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1194,(R (R (R Z5776 u32 32) u60 60) u124 124),Z1194,Z1194⟩,⟨Z1962,(R Z6920 u16 16),Z1962,Z1962⟩,⟨Z2832,Z7599,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z752,(R (R Z5009 u60 60) u124 124),Z752,Z752⟩,⟨(R u92 Z1389 92),(R Z6242 u16 16),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2199,(R Z7183 u16 16),Z2199,Z2199⟩⟩,⟨⟨(R u1 Z201 1),Z3547,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1002,(R (R Z5272 u32 32) u48 48),Z1002,Z1002⟩,⟨(R u126 Z1554 126),Z6466,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 Z2356 109),(R Z7328 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z351,Z3765,Z351,Z351⟩,⟨Z1137,(R (R Z5539 u60 60) u124 124),Z1137,Z1137⟩,⟨(R u107 Z1827 107),(R Z6787 u82 82),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z7432 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4755 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u56 Z1220 56),Z5953,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1988,(R Z6942 u82 82),Z1988,Z1988⟩,⟨(R u56 Z2850 56),Z7657,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3394,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z823,(R Z5080 u78 78),Z823,Z823⟩,⟨(R u92 Z1451 92),(R Z6296 u82 82),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2228 107),Z7225,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z257,Z3594,Z257,Z257⟩,⟨Z1063,Z5341,Z1063,Z1063⟩,⟨Z1600,Z6592,Z1600,Z1600⟩,⟨(R u49 Z2490 49),(R Z7350 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3866,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1157,(R (R (R Z5614 u32 32) u60 60) u124 124),Z1157,Z1157⟩,⟨Z1869,Z6821,Z1869,Z1869⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7483 u82 82),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4810 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1254,Z6034,Z1254,Z1254⟩,⟨Z2028,Z6974,Z2028,Z2028⟩,⟨(R u113 Z2934 113),Z7772,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z896,(R (R (R Z5175 u60 60) u78 78) u124 124),Z896,Z896⟩,⟨Z1493,Z6350,Z1493,Z1493⟩,⟨(R u107 Z2269 107),Z7280,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z292,Z3654,Z292,Z292⟩,⟨Z1094,Z5384,Z1094,Z1094⟩,⟨(R u92 Z1656 92),Z6726,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2514 113),(R Z7384 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z396,(R (R Z4170 u48 48) u78 78),Z396,Z396⟩,⟨Z1178,(R (R Z5690 u60 60) u124 124),Z1178,Z1178⟩,⟨Z1889,Z6871,Z1889,Z1889⟩,⟨(R u56 Z2750 56),Z7543,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z602,(R Z4871 u48 48),Z602,Z602⟩,⟨Z1302,Z6084,Z1302,Z1302⟩,⟨(R u56 Z2059 56),(R Z7037 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3209 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),(R (R Z4949 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1343,(R Z6174 u82 82),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7140,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z185,Z3517,Z185,Z185⟩,⟨Z984,(R (R Z5232 u60 60) u124 124),Z984,Z984⟩,⟨Z1524,Z6430,Z1524,Z1524⟩,⟨(R u109 Z2321 109),(R Z7314 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z334,Z3718,Z334,Z334⟩,⟨Z1114,(R (R Z5485 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1775,(R Z6768 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R Z7418 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z472,(R (R Z4640 u60 60) u124 124),Z472,Z472⟩,⟨Z1198,(R (R Z5793 u60 60) u124 124),Z1198,Z1198⟩,⟨Z1967,(R Z6927 u16 16),Z1967,Z1967⟩,⟨(R (R Z2837 u120 120) u127 127),Z7608,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z773,(R (R Z5026 u60 60) u124 124),Z773,Z773⟩,⟨(R u92 Z1393 92),(R Z6250 u16 16),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2204,(R Z7189 u82 82),Z2204,Z2204⟩⟩,⟨⟨(R u65 Z226 65),Z3559,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1021,(R (R Z5295 u60 60) u124 124),Z1021,Z1021⟩,⟨(R u126 Z1563 126),Z6484,(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7334 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z356,Z3774,Z356,Z356⟩,⟨(R Z1144 u82 82),(R Z5561 u48 48),(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨Z1837,Z6794,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z7453 u82 82),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4768,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1230,Z5976,Z1230,Z1230⟩,⟨Z1992,Z6950,Z1992,Z1992⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7664,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3415,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z827 u78 78),(R (R (R Z5099 u60 60) u78 78) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z6304 u82 82),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u107 Z2234 107),Z7234,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z263,Z3601,Z263,Z263⟩,⟨Z1068,(R (R Z5349 u60 60) u124 124),Z1068,Z1068⟩,⟨Z1606,Z6620,Z1606,Z1606⟩,⟨(R u49 Z2495 49),(R Z7365 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨Z1161,(R (R Z5635 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1877,Z6833,Z1877,Z1877⟩,⟨(R u49 Z2693 49),Z7501,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z559,(R Z4833 u48 48),Z559,Z559⟩,⟨Z1267,(R Z6042 u82 82),Z1267,Z1267⟩,⟨Z2041,Z6978,Z2041,Z2041⟩,⟨Z2956,Z7782,Z2956,Z2956⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z139,Z139⟩,⟨Z905,Z5195,Z905,Z905⟩,⟨Z1499,Z6372,Z1499,Z1499⟩,⟨(R u107 Z2275 107),(R (R Z7295 u16 16) u82 82),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3672,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,(R (R Z5394 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u92 Z1663 92),(R Z6733 u82 82),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2518 113),(R Z7389 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z400,Z4270,Z400,Z400⟩,⟨Z1182,(R Z5711 u32 32),Z1182,Z1182⟩,⟨(R u109 Z1924 109),Z6878,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2770,Z7558,Z2770,Z2770⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4880 u60 60) u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1307,(R Z6108 u16 16),Z1307,Z1307⟩,⟨(R u56 Z2068 56),(R Z7056 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R Z3237 u47 47) 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z696,(R (R Z4976 u60 60) u124 124),Z696,Z696⟩,⟨(R Z1358 u82 82),Z6188,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7173 u16 16) u82 82),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z189,Z3524,Z189,Z189⟩,⟨Z989,Z5250,Z989,Z989⟩,⟨(R Z1540 u32 32),Z6438,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2325 109),(R Z7318 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z341,Z3724,Z341,Z341⟩,⟨Z1123,Z5515,Z1123,Z1123⟩,⟨Z1780,(R Z6774 u16 16),Z1780,Z1780⟩,⟨(R Z2574 u82 82),(R Z7423 u82 82),(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨Z481,(R (R (R Z4700 u48 48) u60 60) u124 124),Z481,Z481⟩,⟨Z1202,(R (R (R Z5808 u48 48) u60 60) u124 124),Z1202,Z1202⟩,⟨Z1976,(R Z6933 u82 82),Z1976,Z1976⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7634,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,(R (R (R Z5048 u48 48) u60 60) u124 124),Z809,Z809⟩,⟨Z1412,(R Z6272 u16 16),Z1412,Z1412⟩,⟨(R u43 Z2214 43),(R Z7194 u82 82),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1025,Z5327,Z1025,Z1025⟩,⟨(R u63 Z1585 63),Z6520,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z363,Z3823,Z363,Z363⟩,⟨Z1149,(R (R Z5569 u60 60) u124 124),Z1149,Z1149⟩,⟨Z1850,Z6802,Z1850,Z1850⟩,⟨(R u56 Z2647 56),(R Z7458 u82 82),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u43 Z528 43),Z4788,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1239,Z5996,Z1239,Z1239⟩,⟨Z1996,Z6963,Z1996,Z1996⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7679,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u92 Z1465 92) u124 124),(R Z6316 u82 82),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u107 Z2238 107),Z7246,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z272,Z3632,Z272,Z272⟩,⟨Z1076,(R Z5363 u32 32),Z1076,Z1076⟩,⟨Z1615,Z6680,Z1615,Z1615⟩,⟨(R u113 Z2506 113),(R Z7370 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z388,Z3886,Z388,Z388⟩,⟨Z1165,(R Z5658 u48 48),Z1165,Z1165⟩,⟨Z1881,Z6852,Z1881,Z1881⟩,⟨(R u113 Z2714 113),Z7507,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4846 u60 60) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1279,Z6052,Z1279,Z1279⟩,⟨Z2047,Z7001,Z2047,Z2047⟩,⟨(R u126 Z2978 126),Z7788,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z159,Z3467,Z159,Z159⟩,⟨Z941,Z5200,Z941,Z941⟩,⟨Z1504,Z6392,Z1504,Z1504⟩,⟨(R u45 Z2300 45),(R (R Z7300 u16 16) u82 82),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z302,Z3680,Z302,Z302⟩,⟨Z1102,(R (R (R Z5409 u48 48) u60 60) u124 124),Z1102,Z1102⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6739,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z7398 u82 82),Z2522,Z2522⟩⟩,⟨⟨Z404,(R (R Z4458 u60 60) u124 124),Z404,Z404⟩,⟨Z1186,(R (R Z5729 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z1936 109),(R Z6902 u82 82),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2783 u120 120),Z7572,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z618,(R (R (R Z4895 u48 48) u60 60) u124 124),Z618,Z618⟩,⟨Z1315,Z6120,Z1315,Z1315⟩,⟨Z2080,(R Z7064 u16 16),Z2080,Z2080⟩,(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3202 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 Z659 109),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1326,Z6148,Z1326,Z1326⟩,⟨Z2090,(R Z7074 u82 82),Z2090,Z2090⟩⟩,⟨⟨Z165,Z3495,Z165,Z165⟩,⟨Z962,Z5209,Z962,Z962⟩,⟨Z1513,Z6414,Z1513,Z1513⟩,⟨(R u109 Z2313 109),(R (R Z7305 u16 16) u82 82),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z320,Z3707,Z320,Z320⟩,⟨Z1107,Z5424,Z1107,Z1107⟩,⟨Z1746,Z6755,Z1746,Z1746⟩,⟨(R u49 Z2528 49),(R Z7406 u82 82),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4534 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1191,(R (R (R Z5765 u32 32) u60 60) u124 124),Z1191,Z1191⟩,⟨Z1955,(R (R Z6917 u16 16) u82 82),Z1955,Z1955⟩,⟨(R u56 Z2797 56),Z7580,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z5002 u32 32),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1385 u28 28),(R (R Z6236 u16 16) u82 82),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2178,(R Z7179 u16 16),Z2178,Z2178⟩⟩,⟨⟨Z194,Z3540,Z194,Z194⟩,⟨Z996,(R Z5263 u48 48),Z996,Z996⟩,⟨(R u126 Z1549 126),Z6460,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2334 45),(R Z7325 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z348,Z3741,Z348,Z348⟩,⟨Z1131,(R Z5527 u48 48),Z1131,Z1131⟩,⟨(R u107 Z1815 107),(R Z6780 u82 82),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),(R Z7429 u82 82),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,(R Z4746 u48 48),Z500,Z500⟩,⟨Z1213,(R (R Z5840 u60 60) u124 124),Z1213,Z1213⟩,⟨Z1985,(R Z6939 u82 82),Z1985,Z1985⟩,⟨(R u56 Z2847 56),Z7654,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,(R Z5074 u78 78),Z820,Z820⟩,⟨(R u92 Z1445 92),(R Z6284 u16 16),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R (R u43 Z2225 43) u47 47),Z7215,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩⟩,⟨⟨Z249,Z3589,Z249,Z249⟩,⟨(R Z1038 u82 82),Z5334,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u63 Z1591 63),Z6584,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R Z2484 u128 128),(R Z7346 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),Z3848,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1154,(R (R Z5605 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1862,Z6814,Z1862,Z1862⟩,⟨(R Z2677 u120 120),(R Z7475 u82 82),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4794 u48 48),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1251 u120 120),Z6016,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2021 u47 47),Z6969,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u49 Z2902 49),Z7708,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5154 u32 32) u60 60) u78 78) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1477,(R Z6340 u82 82),Z1477,Z1477⟩,⟨(R u43 Z2244 43),Z7270,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z285,Z3641,Z285,Z285⟩,⟨Z1090,(R Z5375 u32 32),Z1090,Z1090⟩,⟨(R Z1624 u127 127),Z6719,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2511 113),(R Z7379 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z393,(R (R Z4111 u60 60) u124 124),Z393,Z393⟩,⟨Z1175,(R Z5682 u48 48),Z1175,Z1175⟩,⟨Z1886,Z6863,Z1886,Z1886⟩,⟨(R u113 Z2726 113),Z7534,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u92 Z594 92),Z4868,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1293,Z6070,Z1293,Z1293⟩,⟨Z2053,Z7007,Z2053,Z2053⟩,(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u126 Z3206 126) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z665 u78 78),Z4938,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1334 92),(R Z6169 u16 16),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2099 u120 120),Z7110,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z178,Z3501,Z178,Z178⟩,⟨Z980,Z5223,Z980,Z980⟩,⟨Z1517,Z6422,Z1517,Z1517⟩,⟨(R u109 Z2317 109),(R Z7311 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z329,Z3713,Z329,Z329⟩,⟨Z1111,(R (R Z5461 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1768,(R Z6765 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z7414 u82 82),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,(R (R (R Z4579 u32 32) u60 60) u124 124),Z455,Z455⟩,⟨Z1195,(R (R (R (R Z5780 u32 32) u48 48) u60 60) u124 124),Z1195,Z1195⟩,⟨Z1964,(R Z6923 u16 16),Z1964,Z1964⟩,⟨(R (R Z2834 u120 120) u127 127),Z7600,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z755,(R (R (R Z5018 u32 32) u60 60) u124 124),Z755,Z755⟩,⟨(R u92 Z1390 92),(R Z6244 u16 16),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2201,(R Z7184 u16 16),Z2201,Z2201⟩⟩,⟨⟨(R u1 Z206 1),Z3553,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1005,(R (R (R Z5274 u32 32) u60 60) u124 124),Z1005,Z1005⟩,⟨Z1556,Z6468,Z1556,Z1556⟩,⟨(R u109 Z2357 109),(R Z7329 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z352,Z3767,Z352,Z352⟩,⟨Z1141,(R (R Z5546 u32 32) u48 48),Z1141,Z1141⟩,⟨(R u107 Z1828 107),(R Z6788 u82 82),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z7435 u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4760 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1222 u32 32),Z5956,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z1989,(R Z6943 u82 82),Z1989,Z1989⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7658,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z824 u78 78),(R Z5081 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u92 Z1453 92),(R Z6298 u82 82),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u107 Z2229 107),Z7229,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z258,Z3595,Z258,Z258⟩,⟨Z1064,(R Z5342 u32 32),Z1064,Z1064⟩,⟨Z1601,Z6596,Z1601,Z1601⟩,⟨(R u49 Z2491 49),(R Z7351 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨Z1158,(R Z5620 u48 48),Z1158,Z1158⟩,⟨Z1873,Z6823,Z1873,Z1873⟩,⟨Z2681,Z7489,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z556 107),Z4819,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1255,Z6036,Z1255,Z1255⟩,⟨Z2032,Z6975,Z2032,Z2032⟩,⟨(R u113 Z2937 113),Z7773,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z898,(R (R (R Z5180 u60 60) u78 78) u124 124),Z898,Z898⟩,⟨Z1494,Z6352,Z1494,Z1494⟩,⟨(R u107 Z2270 107),Z7287,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3656,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R Z5385 u48 48),Z1095,Z1095⟩,⟨(R u92 Z1657 92),Z6727,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2515 113),(R Z7385 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z397,(R (R (R Z4180 u60 60) u78 78) u124 124),Z397,Z397⟩,⟨Z1179,(R (R Z5695 u60 60) u124 124),Z1179,Z1179⟩,⟨Z1890,Z6872,Z1890,Z1890⟩,⟨(R Z2759 u62 62),Z7544,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4873 u60 60) u124 124),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1304,Z6088,Z1304,Z1304⟩,⟨(R u56 Z2061 56),(R (R Z7053 u16 16) u82 82),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u126 Z3210 126) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R Z4961 u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1345 92),(R Z6176 u82 82),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7141,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z186,Z3519,Z186,Z186⟩,⟨Z985,(R (R Z5244 u60 60) u124 124),Z985,Z985⟩,⟨Z1525,Z6432,Z1525,Z1525⟩,⟨(R u109 Z2322 109),(R Z7315 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z335,Z3719,Z335,Z335⟩,⟨Z1115,(R (R Z5491 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1777,(R Z6770 u16 16),Z1777,Z1777⟩,⟨(R u113 Z2553 113),(R Z7419 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z475,(R (R Z4664 u60 60) u124 124),Z475,Z475⟩,⟨Z1199,(R Z5797 u48 48),Z1199,Z1199⟩,⟨Z1969,(R Z6928 u16 16),Z1969,Z1969⟩,⟨(R (R Z2838 u120 120) u127 127),Z7619,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,(R (R Z5033 u60 60) u124 124),Z774,Z774⟩,⟨(R u92 Z1394 92),(R Z6252 u16 16),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2206,(R Z7190 u82 82),Z2206,Z2206⟩⟩,⟨⟨(R u65 Z227 65),Z3560,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1022,(R (R Z5300 u60 60) u124 124),Z1022,Z1022⟩,⟨(R Z1566 u78 78),Z6488,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7335 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z357,Z3810,Z357,Z357⟩,⟨(R Z1146 u82 82),(R (R Z5563 u60 60) u124 124),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z1841,Z6797,Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R Z7455 u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z4772,Z512,Z512⟩,⟨Z1232,Z5978,Z1232,Z1232⟩,⟨Z1993,Z6959,Z1993,Z1993⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7665,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3417,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z828,(R (R Z5110 u48 48) u78 78),Z828,Z828⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z6306 u82 82),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2235 107),Z7236,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z267,Z3602,Z267,Z267⟩,⟨Z1070,Z5352,Z1070,Z1070⟩,⟨Z1609,Z6640,Z1609,Z1609⟩,⟨(R u49 Z2496 49),(R Z7366 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z384,Z3882,Z384,Z384⟩,⟨Z1162,(R (R Z5640 u60 60) u124 124),Z1162,Z1162⟩,⟨Z1878,Z6848,Z1878,Z1878⟩,⟨(R u49 Z2694 49),Z7503,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,(R (R Z4835 u60 60) u124 124),Z565,Z565⟩,⟨Z1275,(R Z6044 u82 82),Z1275,Z1275⟩,⟨Z2043,Z6979,Z2043,Z2043⟩,⟨Z2966,Z7783,Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z141,Z141⟩,⟨Z906,Z5196,Z906,Z906⟩,⟨Z1500,Z6380,Z1500,Z1500⟩,⟨(R u107 Z2277 107),(R (R Z7296 u16 16) u82 82),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z298 u78 78),Z3674,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1099,(R Z5398 u48 48),Z1099,Z1099⟩,⟨(R u92 Z1668 92),Z6734,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2519 113),(R Z7392 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z401,(R Z4294 u48 48),Z401,Z401⟩,⟨Z1183,(R (R Z5712 u32 32) u48 48),Z1183,Z1183⟩,⟨(R u109 Z1925 109),(R Z6885 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u126 Z2777 126),Z7567,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z609,(R Z4884 u48 48),Z609,Z609⟩,⟨Z1312,(R Z6112 u82 82),Z1312,Z1312⟩,⟨Z2076,(R Z7057 u16 16),Z2076,Z2076⟩,(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z697 u16 16),Z4980,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1360,Z6200,Z1360,Z1360⟩,⟨Z2155,(R Z7174 u16 16),Z2155,Z2155⟩⟩,⟨⟨Z190,Z3525,Z190,Z190⟩,⟨Z990,(R Z5253 u48 48),Z990,Z990⟩,⟨(R (R Z1541 u32 32) u62 62),Z6440,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u109 Z2326 109),(R Z7320 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z343,Z3733,Z343,Z343⟩,⟨Z1124,(R Z5516 u48 48),Z1124,Z1124⟩,⟨Z1781,(R Z6775 u16 16),Z1781,Z1781⟩,⟨Z2575,(R Z7425 u82 82),Z2575,Z2575⟩⟩,⟨⟨Z483,Z4735,Z483,Z483⟩,⟨(R u56 Z1205 56),(R Z5818 u48 48),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1979,(R Z6934 u82 82),Z1979,Z1979⟩,⟨(R u56 Z2843 56),Z7635,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,(R Z5057 u78 78),Z810,Z810⟩,⟨(R u92 Z1440 92),(R Z6276 u16 16),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2216 43),(R Z7195 u82 82),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3574,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1032 92),Z5328,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u63 Z1587 63),Z6528,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2472,(R Z7340 u16 16),Z2472,Z2472⟩⟩,⟨⟨Z365,Z3829,Z365,Z365⟩,⟨Z1150,(R (R Z5574 u60 60) u124 124),Z1150,Z1150⟩,⟨Z1853,Z6803,Z1853,Z1853⟩,⟨Z2664,(R Z7459 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u43 Z531 43),(R Z4789 u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1241,Z6000,Z1241,Z1241⟩,⟨Z2006,Z6965,Z2006,Z2006⟩,⟨(R u56 Z2859 56),Z7682,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1466,(R Z6320 u82 82),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z7257,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z273,Z3633,Z273,Z273⟩,⟨Z1077,Z5364,Z1077,Z1077⟩,⟨Z1619,Z6692,Z1619,Z1619⟩,⟨(R u113 Z2507 113),(R Z7372 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z389,Z4006,Z389,Z389⟩,⟨Z1166,(R (R Z5660 u60 60) u124 124),Z1166,Z1166⟩,⟨Z1882,Z6853,Z1882,Z1882⟩,⟨(R u113 Z2718 113),Z7513,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4854 u48 48),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1281,Z6054,Z1281,Z1281⟩,⟨Z2048,Z7003,Z2048,Z2048⟩,⟨(R u126 Z2979 126),Z7791,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨Z160,Z3488,Z160,Z160⟩,⟨Z957,Z5201,Z957,Z957⟩,⟨Z1506,Z6396,Z1506,Z1506⟩,⟨(R u45 Z2301 45),(R (R Z7301 u16 16) u82 82),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z305,Z3682,Z305,Z305⟩,⟨Z1103,Z5418,Z1103,Z1103⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6740,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7399 u82 82),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z405,(R (R Z4459 u60 60) u124 124),Z405,Z405⟩,⟨Z1187,(R (R Z5735 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1939,Z6905,Z1939,Z1939⟩,⟨Z2787,Z7573,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z622 45),(R Z4904 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1316,Z6124,Z1316,Z1316⟩,⟨Z2082,(R Z7065 u16 16),Z2082,Z2082⟩,(R u126 Z3189 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3203 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 Z660 109),(R Z4927 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1327,Z6152,Z1327,Z1327⟩,⟨Z2093,Z7086,Z2093,Z2093⟩⟩,⟨⟨Z172,Z3496,Z172,Z172⟩,⟨Z968,Z5210,Z968,Z968⟩,⟨Z1514,Z6416,Z1514,Z1514⟩,⟨(R u109 Z2314 109),(R Z7307 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z323,Z3708,Z323,Z323⟩,⟨Z1108,(R Z5433 u32 32),Z1108,Z1108⟩,⟨Z1754,Z6758,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z7408 u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4544 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1192,(R (R (R Z5771 u32 32) u60 60) u124 124),Z1192,Z1192⟩,⟨Z1956,(R Z6918 u16 16),Z1956,Z1956⟩,⟨(R u63 Z2807 63),Z7584,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z749 u16 16) u47 47),Z5006,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u92 Z1387 92),(R Z6238 u16 16),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2196,(R Z7180 u16 16),Z2196,Z2196⟩⟩,⟨⟨(R u1 Z195 1),Z3545,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z999,(R (R Z5265 u60 60) u124 124),Z999,Z999⟩,⟨Z1550,Z6462,Z1550,Z1550⟩,⟨(R u45 Z2336 45),(R Z7326 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z349,Z3756,Z349,Z349⟩,⟨Z1135,(R (R Z5529 u60 60) u124 124),Z1135,Z1135⟩,⟨(R u107 Z1818 107),(R Z6781 u82 82),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R Z7430 u82 82),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,(R (R Z4748 u60 60) u124 124),Z501,Z501⟩,⟨(R u56 Z1214 56),(R (R (R Z5844 u48 48) u60 60) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1986,(R Z6940 u82 82),Z1986,Z1986⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7655,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,(R Z5075 u78 78),Z821,Z821⟩,⟨(R u92 Z1447 92),(R Z6286 u16 16),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2226 107),Z7218,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z255,Z3591,Z255,Z255⟩,⟨Z1042,(R Z5335 u48 48),Z1042,Z1042⟩,⟨(R u63 Z1592 63),Z6588,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R Z2485 u128 128),(R Z7347 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z377 u16 16),Z3854,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1155,(R Z5611 u32 32),Z1155,Z1155⟩,⟨Z1863,Z6815,Z1863,Z1863⟩,⟨(R Z2678 u124 124),(R Z7479 u82 82),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4796 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1252 u120 120),Z6020,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2025,Z6971,Z2025,Z2025⟩,⟨(R u113 Z2928 113),Z7770,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z894,(R (R (R Z5162 u60 60) u78 78) u124 124),Z894,Z894⟩,⟨Z1489,(R Z6342 u82 82),Z1489,Z1489⟩,⟨(R u43 Z2246 43),Z7272,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z286,Z3652,Z286,Z286⟩,⟨Z1091,(R (R Z5377 u32 32) u48 48),Z1091,Z1091⟩,⟨(R u92 Z1652 92),Z6722,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2512 113),(R Z7380 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z394,(R (R Z4112 u60 60) u124 124),Z394,Z394⟩,⟨Z1176,(R (R Z5684 u60 60) u124 124),Z1176,Z1176⟩,⟨Z1887,Z6869,Z1887,Z1887⟩,⟨Z2731,Z7535,Z2731,Z2731⟩⟩,⟨⟨Z596,Z4869,Z596,Z596⟩,⟨Z1299,Z6072,Z1299,Z1299⟩,⟨(R u56 Z2055 56),Z7027,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u126 Z3207 126) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z676,Z4946,Z676,Z676⟩,⟨(R u92 Z1336 92),(R Z6170 u16 16),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2100 u120 120),Z7137,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z180,Z3503,Z180,Z180⟩,⟨Z981,Z5224,Z981,Z981⟩,⟨Z1518,Z6426,Z1518,Z1518⟩,⟨(R u109 Z2319 109),(R Z7312 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z331,Z3715,Z331,Z331⟩,⟨Z1112,(R (R (R Z5470 u32 32) u60 60) u124 124),Z1112,Z1112⟩,⟨Z1771,(R Z6766 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z7415 u82 82),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,(R (R (R Z4580 u32 32) u60 60) u124 124),Z459,Z459⟩,⟨Z1196,Z5789,Z1196,Z1196⟩,⟨Z1965,(R Z6925 u16 16),Z1965,Z1965⟩,⟨(R (R Z2835 u120 120) u127 127),Z7601,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,Z5022,Z758,Z758⟩,⟨(R u92 Z1391 92),(R Z6246 u16 16),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2202,(R Z7185 u16 16),Z2202,Z2202⟩⟩,⟨⟨(R u65 Z221 65),Z3555,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1008,(R (R Z5282 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u126 Z1558 126),Z6476,(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7330 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z353,Z3769,Z353,Z353⟩,⟨(R Z1142 u82 82),(R (R (R Z5548 u32 32) u60 60) u124 124),(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R u107 Z1830 107),(R Z6789 u82 82),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2612 113),(R Z7440 u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z509,(R (R Z4763 u48 48) u78 78),Z509,Z509⟩,⟨Z1228,Z5960,Z1228,Z1228⟩,⟨Z1990,(R Z6944 u82 82),Z1990,Z1990⟩,⟨(R u56 Z2852 56),Z7662,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z825 u78 78),(R (R (R Z5085 u60 60) u78 78) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u92 Z1456 92),(R Z6300 u82 82),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2230 107),Z7232,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z261,Z3596,Z261,Z261⟩,⟨Z1065,Z5343,Z1065,Z1065⟩,⟨Z1603,Z6612,Z1603,Z1603⟩,⟨(R u49 Z2492 49),(R Z7363 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z381,Z3875,Z381,Z381⟩,⟨Z1159,(R (R Z5622 u60 60) u124 124),Z1159,Z1159⟩,⟨Z1875,Z6824,Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7490,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4821 u48 48),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1260,(R Z6038 u16 16),Z1260,Z1260⟩,⟨Z2035,Z6976,Z2035,Z2035⟩,⟨Z2942,Z7777,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z899,(R (R (R (R Z5184 u48 48) u60 60) u78 78) u124 124),Z899,Z899⟩,⟨Z1497,Z6356,Z1497,Z1497⟩,⟨(R u107 Z2272 107),(R (R Z7293 u16 16) u82 82),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3660,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1096,(R (R Z5387 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1659,Z6728,Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R Z7386 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z398,(R Z4216 u32 32),Z398,Z398⟩,⟨Z1180,(R (R (R Z5699 u48 48) u60 60) u124 124),Z1180,Z1180⟩,⟨(R u45 Z1892 45),Z6874,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2768 126),Z7552,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u92 Z605 92),Z4876,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1305,Z6092,Z1305,Z1305⟩,⟨Z2062,(R Z7054 u16 16),Z2062,Z2062⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u63 Z3218 63) 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),(R (R Z4963 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1346 92),Z6180,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7142,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z187,Z3521,Z187,Z187⟩,⟨Z986,Z5247,Z986,Z986⟩,⟨Z1527,Z6434,Z1527,Z1527⟩,⟨(R u109 Z2323 109),(R Z7316 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z336,Z3721,Z336,Z336⟩,⟨Z1119,(R (R Z5496 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1778,(R Z6771 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z7420 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z478,(R (R Z4684 u60 60) u124 124),Z478,Z478⟩,⟨Z1200,(R (R Z5799 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1972,(R Z6929 u16 16),Z1972,Z1972⟩,⟨(R Z2839 u127 127),Z7623,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z775,(R (R Z5039 u60 60) u124 124),Z775,Z775⟩,⟨(R u92 Z1395 92),(R Z6260 u16 16),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2212 43),(R Z7191 u82 82),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3566,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1023 92),(R (R (R Z5304 u48 48) u60 60) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1572,Z6500,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z359,Z3813,Z359,Z359⟩,⟨(R Z1147 u82 82),Z5566,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1844,Z6800,Z1844,Z1844⟩,⟨(R u113 Z2617 113),(R Z7456 u82 82),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4781 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1235,Z5980,Z1235,Z1235⟩,⟨Z1994,Z6960,Z1994,Z1994⟩,⟨(R u56 Z2856 56),Z7673,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z88,Z88⟩,⟨(R Z829 u78 78),(R (R (R Z5112 u60 60) u78 78) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z6308 u82 82),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u107 Z2236 107),Z7239,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z268,Z3613,Z268,Z268⟩,⟨Z1071,(R Z5358 u48 48),Z1071,Z1071⟩,⟨Z1610,Z6664,Z1610,Z1610⟩,⟨(R u49 Z2499 49),(R Z7367 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z385,Z3883,Z385,Z385⟩,⟨Z1163,(R (R (R Z5644 u48 48) u60 60) u124 124),Z1163,Z1163⟩,⟨Z1879,Z6850,Z1879,Z1879⟩,⟨(R u113 Z2708 113),Z7504,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4838,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1276,Z6048,Z1276,Z1276⟩,⟨Z2044,Z6980,Z2044,Z2044⟩,⟨(R (R Z2968 u60 60) u62 62),Z7784,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z154,Z3464,Z154,Z154⟩,⟨Z907,Z5197,Z907,Z907⟩,⟨Z1501,Z6384,Z1501,Z1501⟩,⟨(R Z2294 u124 124),(R (R Z7298 u16 16) u82 82),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3675,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1100,(R (R Z5400 u60 60) u124 124),Z1100,Z1100⟩,⟨(R Z1675 u128 128),Z6735,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2520 113),(R Z7393 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z402,Z4378,Z402,Z402⟩,⟨Z1184,(R (R (R Z5714 u32 32) u60 60) u124 124),Z1184,Z1184⟩,⟨(R u109 Z1930 109),Z6892,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2778 126),Z7569,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4886 u60 60) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1313,Z6116,Z1313,Z1313⟩,⟨Z2077,(R Z7059 u16 16),Z2077,Z2077⟩,(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,(R (R Z4988 u60 60) u124 124),Z724,Z724⟩,⟨Z1371,Z6204,Z1371,Z1371⟩,⟨Z2175,(R Z7175 u16 16),Z2175,Z2175⟩⟩,⟨⟨Z191,Z3531,Z191,Z191⟩,⟨Z992,(R (R Z5255 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1544 u62 62),Z6442,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u109 Z2327 109),(R Z7321 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z345,Z3735,Z345,Z345⟩,⟨Z1125,(R (R Z5518 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1782,(R Z6776 u16 16),Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z7426 u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z484,Z4742,Z484,Z484⟩,⟨Z1207,(R (R Z5820 u60 60) u124 124),Z1207,Z1207⟩,⟨Z1981,(R Z6935 u82 82),Z1981,Z1981⟩,⟨(R u56 Z2844 56),Z7637,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R Z5061 u78 78),Z811,Z811⟩,⟨(R u92 Z1441 92),(R Z6278 u16 16),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2222 43),(R Z7198 u82 82),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3575,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1033 92),Z5329,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u63 Z1588 63),Z6572,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨Z2479,(R Z7341 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,⟨Z1151,(R (R (R Z5578 u48 48) u60 60) u124 124),Z1151,Z1151⟩,⟨Z1856,Z6809,Z1856,Z1856⟩,⟨Z2670,(R Z7463 u82 82),Z2670,Z2670⟩⟩,⟨⟨(R u43 Z532 43),Z4790,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1244,Z6006,Z1244,Z1244⟩,⟨(R Z2017 u47 47),Z6966,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7697,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3436,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5138 u32 32) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1467,(R Z6328 u82 82),Z1467,Z1467⟩,⟨(R u107 Z2240 107),Z7262,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨Z1082,Z5366,Z1082,Z1082⟩,⟨(R Z1621 u127 127),Z6696,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2508 113),(R Z7373 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z390,(R (R Z4040 u60 60) u124 124),Z390,Z390⟩,⟨Z1167,(R (R Z5667 u32 32) u48 48),Z1167,Z1167⟩,⟨Z1883,Z6857,Z1883,Z1883⟩,⟨(R u113 Z2719 113),Z7514,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4856 u60 60) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1286,Z6056,Z1286,Z1286⟩,⟨Z2049,Z7004,Z2049,Z2049⟩,⟨(R u126 Z2989 126),Z7808,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z161,Z3489,Z161,Z161⟩,⟨Z958,(R Z5203 u48 48),Z958,Z958⟩,⟨Z1507,Z6402,Z1507,Z1507⟩,⟨(R u45 Z2306 45),(R (R Z7302 u16 16) u82 82),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z308,Z3683,Z308,Z308⟩,⟨Z1104,Z5419,Z1104,Z1104⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6742,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7402 u82 82),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨Z1188,(R (R Z5740 u60 60) u124 124),Z1188,Z1188⟩,⟨Z1943,Z6908,Z1943,Z1943⟩,⟨(R u63 (R u56 Z2789 56) 63),Z7574,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4905 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1317,Z6134,Z1317,Z1317⟩,⟨Z2084,(R Z7066 u16 16),Z2084,Z2084⟩,(R u126 Z3191 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31536 ok31536)
