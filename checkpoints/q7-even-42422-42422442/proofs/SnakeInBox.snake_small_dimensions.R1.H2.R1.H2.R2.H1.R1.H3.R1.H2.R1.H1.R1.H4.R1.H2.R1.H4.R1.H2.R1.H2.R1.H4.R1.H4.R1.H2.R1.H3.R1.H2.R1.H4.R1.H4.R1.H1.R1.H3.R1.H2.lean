import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s23547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664225296) (lf 57349) (lf 57349)) (node (lf 12416508041) (lf 1062972117136277518) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035269) (lf 1098971778305130538) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091)) (node (node (lf 13490135177) (lf 8265060158517142978576) (lf 13490135177) (lf 13490135177)) (node (lf 12819193999) (lf 1004417077253636134) (lf 12819193999) (lf 12819193999)) (node (lf 44535388905489) (lf 8707800041680603316260) (lf 44535388905489) (lf 44535388905489)) (lf 1675403390463279188)) (node (node (lf 1204243) (lf 9371783753541599313964) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 129757338239036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 1044932977064640562) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 1302559) (lf 9371900858127027437632) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 1044909887320457224) (lf 140200686117023) (lf 140200686117023)) (lf 942187) (lf 3244351))) (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (node (lf 1044936279761125512) (lf 1062972117538930708) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772278987) (lf 104464342564924) (lf 15772278987) (lf 15772278987)) (lf 139104127590605)) (node (node (lf 1417355) (lf 8264979098121896673304) (lf 1417355) (lf 1417355)) (node (lf 3288702993) (lf 1044951123436044330) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322191048) (lf 792726996932493354) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056315)) (node (node (lf 10268876933) (lf 102266795671606) (lf 10268876933) (lf 10268876933)) (node (lf 1515673) (lf 1071972723750453328) (lf 1515673) (lf 1515673)) (node (lf 1810587) (lf 1062963868517138492) (lf 1810587) (lf 1810587)) (lf 3440913)) (node (node (lf 15100813471) (lf 9298167931624653324364) (lf 15100813471) (lf 15100813471)) (node (lf 4362575929) (lf 747675607495917582) (lf 4362575929) (lf 4362575929)) (lf 1876069) (lf 3359055))) (node (node (node (lf 11074084997) (lf 1008919579315667022) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 122609506451536) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832771277) (lf 1071986464424575084) (lf 14832771277) (lf 14832771277)) (lf 17114718415)) (node (node (lf 113809185431691) (lf 94568603549726) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920815357025861650) (lf 1004410480854859824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206597) (lf 8560145027595900534826) (lf 134705007206597) (lf 134705007206597)) (lf 8389500989)) (node (node (lf 6715326495144419672198) (lf 139650191573046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004372998078618) (lf 765699906710355976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369933) (lf 8781713156148537688168) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 1351843) (lf 122606285029384) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 765693304540315668) (lf 1613893) (lf 1613893)) (lf 15906676933) (lf 3514795))) (node (node (node (lf 10134610055) (lf 6863008529720864587792) (lf 10134610055) (lf 10134610055)) (node (lf 15906250925) (lf 936838888017231908) (lf 15906250925) (lf 15906250925)) (node (lf 8781650092566125297862) (lf 828752495416639524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 892977)) (node (node (lf 1225023082331250702) (lf 9371810767442782191646) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 16443023509) (lf 116010825252920) (lf 16443023509) (lf 16443023509)) (node (lf 1777815) (lf 1062946276330930224) (lf 1777815) (lf 1777815)) (lf 140204310388927)) (node (node (lf 3959676955) (lf 138550948364346) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 765686707470549000) (lf 35738356211743) (lf 35738356211743)) (lf 1843423) (lf 3260715)) (node (node (lf 10847144912192639614982) (lf 1099000913752653832) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 936838893184614436) (lf 15503794375) (lf 15503794375)) (lf 16040911047) (lf 3178869)))) (node (node (node (node (lf 90119) (lf 10939990040) (lf 90119) (lf 90119)) (node (lf 11879620745) (lf 1004396185324437524) (lf 11879620745) (lf 11879620745)) (node (lf 128107668906121) (lf 855780696961564720) (lf 128107668906121) (lf 128107668906121)) (lf 16040943787)) (node (node (lf 2885902347) (lf 116557896908816) (lf 2885902347) (lf 2885902347)) (node (lf 16040583335) (lf 950356289807319082) (lf 16040583335) (lf 16040583335)) (node (lf 6510223433) (lf 6494019617145101828134) (lf 6510223433) (lf 6510223433)) (lf 16980549861)) (node (node (lf 12013723795) (lf 112161729380396) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1004410481794383934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 1062950674377441336) (lf 15101272265) (lf 15101272265)) (lf 3252619)) (node (node (lf 10551960982613777367054) (lf 138551351017536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 7674728314962298044424) (lf 17114325179) (lf 17114325179)) (lf 1990885) (lf 3547567))) (node (node (node (lf 1597579) (lf 1008913531800387648) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 122606687879206) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710789) (lf 129753110380604) (lf 59928551710789) (lf 59928551710789)) (lf 1135037413930598572)) (node (node (lf 1679505) (lf 105563317338136) (lf 1679505) (lf 1679505)) (node (lf 12953460909) (lf 1071972721200316458) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322158224) (lf 8707655929791062081578) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114833147)) (node (node (lf 1220741) (lf 105565330604086) (lf 1220741) (lf 1220741)) (node (lf 33539064487979) (lf 1071984268823871592) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 1071984262045827132) (lf 1728715) (lf 1728715)) (lf 3195157)) (node (node (lf 12953329817) (lf 138552290541646) (lf 12953329817) (lf 12953329817)) (node (lf 106115691389089) (lf 882783596854083598) (lf 106115691389089) (lf 106115691389089)) (lf 7047258149) (lf 3391829))) (node (node (node (lf 1613957) (lf 15033720928) (lf 1613957) (lf 1613957)) (node (lf 59927477723179) (lf 129757338665068) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906611405) (lf 765702100633337892) (lf 15906611405) (lf 15906611405)) (lf 7449976913)) (node (node (lf 13892722831) (lf 7600878300367170224158) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 1044957720908464176) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 8707800044979138199594) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1139548161054703836)) (node (node (lf 10330573011789929414664) (lf 7822284280641524072506) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311931) (lf 936836692550746120) (lf 68723839311931) (lf 68723839311931)) (lf 1843421) (lf 3260709)) (node (node (lf 1351717) (lf 950356287525617672) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7674638249566820237332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845) (lf 3228003))) (node (node (node (lf 1122313) (lf 102264245534736) (lf 1122313) (lf 1122313)) (node (lf 12819243179) (lf 1062965521542905892) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092016033906830) (lf 882795691481989156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7047094321)) (node (node (lf 10805715087) (lf 9371873817837565493278) (lf 10805715087) (lf 10805715087)) (node (lf 134152365310100) (lf 950373882933149752) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827015) (lf 8560145030894435418160) (lf 1827015) (lf 1827015)) (lf 1148553160883421374)) (node (node (lf 1532059) (lf 8265042170506912530496) (lf 1532059) (lf 1532059)) (node (lf 69823216705591) (lf 8707628889501600137224) (lf 69823216705591) (lf 69823216705591)) (lf 1843297) (lf 3195187)) (node (node (lf 1892519) (lf 1004393985898496014) (lf 1892519) (lf 1892519)) (node (lf 8486430125394151096454) (lf 792724804620124198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1908841) (lf 3342709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087522846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 116008409333780) (lf 15637717129) (lf 15637717129)) (node (lf 8560262138234951729288) (lf 1062946279820984368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742797)) (node (node (lf 1400971) (lf 86871619387416) (lf 1400971) (lf 1400971)) (node (lf 1071961176731369638) (lf 116009885728810) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858317001) (lf 7674638259462424887334) (lf 114912858317001) (lf 114912858317001)) (lf 2023543)) (node (node (lf 46730922074131) (lf 9371900847131911159852) (lf 46730922074131) (lf 46730922074131)) (node (lf 1405158271937331224) (lf 1071979319612260414) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761931) (lf 936853181466918972) (lf 761931) (lf 761931)) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 8265060189303468556360) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 8781587002582412951560) (lf 1581121) (lf 1581121)) (lf 1990887) (lf 3293509))) (node (node (node (lf 1089541) (lf 918844288233209928) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 122607358967856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124497688531386436) (lf 1062957274937262148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1135037413527748780)) (node (node (lf 1679533) (lf 9298077831044803428376) (lf 1679533) (lf 1679533)) (node (lf 12953460881) (lf 950357389721616432) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 8707691958588081111082) (lf 1728707) (lf 1728707)) (lf 17114816755)) (node (node (lf 2080563219) (lf 9298077847537477845046) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124557991190806554) (lf 1071986468652433516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663131) (lf 1099009158747635772) (lf 1663131) (lf 1663131)) (lf 3326229)) (node (node (lf 15101075617) (lf 138552693194836) (lf 15101075617) (lf 15101075617)) (node (lf 106115624272048) (lf 7674728318260832927758) (lf 106115624272048) (lf 106115624272048)) (lf 7852564549) (lf 3359067))) (node (node (node (lf 1105927) (lf 17046683683) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 1004393987374891044) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 8707628904894762926116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449944113)) (node (node (lf 13892706439) (lf 9371765731446508404766) (lf 13892706439) (lf 13892706439)) (node (lf 12416606357) (lf 1071979318672736304) (lf 12416606357) (lf 12416606357)) (node (lf 680007) (lf 801737494722134064) (lf 680007) (lf 680007)) (lf 1139548161054703836)) (node (node (lf 88520954912905) (lf 8265042167208377647162) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658900736126696767532) (lf 6493992579054663139336) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 16980353229) (lf 3211559)) (node (node (lf 1315106069256880132) (lf 122604673794056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670172896167502018) (lf 1044916484390223892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274535) (lf 3309929))) (node (node (node (lf 9740205143286557491204) (lf 8265006115321614434320) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637135) (lf 1004396186532397094) (lf 11879637135) (lf 11879637135)) (node (lf 5436465229) (lf 1071946878650122276) (lf 5436465229) (lf 5436465229)) (lf 7852679219)) (node (node (lf 10805715081) (lf 138549069316126) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 122608297689148) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 8707746005082144538672) (lf 1630359) (lf 1630359)) (lf 8523849793)) (node (node (lf 12550627475) (lf 9298077853035035983936) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 8560081958509419560968) (lf 106115691405495) (lf 106115691405495)) (lf 8302034753247350751392) (lf 3178809)) (node (node (lf 127005875298439) (lf 1004399483456716814) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 801734202898137130) (lf 57729259970569) (lf 57729259970569)) (lf 15638241481) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 13087637548) (lf 1335429) (lf 1335429)) (node (lf 15637880969) (lf 950373880517230612) (lf 15637880969) (lf 15637880969)) (node (lf 5302231115) (lf 936846589766008882) (lf 5302231115) (lf 5302231115)) (lf 68726792233005)) (node (node (lf 13624270987) (lf 9371720692151699734552) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176328683662) (lf 950367284923760682) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573265) (lf 936839987327369254) (lf 123709085573265) (lf 123709085573265)) (lf 17114783975)) (node (node (lf 1243039678052057092) (lf 7084387493895012302902) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1515703) (lf 1099000917779185732) (lf 1515703) (lf 1515703)) (node (lf 1827037) (lf 1044942872669356092) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 8191210140077751713934) (lf 138551887888456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 792721504877281294) (lf 35738356228145) (lf 35738356228145)) (lf 1925283) (lf 3375437))) (node (node (node (lf 2483200005) (lf 13423108168) (lf 2483200005) (lf 2483200005)) (node (lf 15772115115) (lf 14966587452) (lf 15772115115) (lf 15772115115)) (node (lf 13758980293) (lf 1071971071261786192) (lf 13758980293) (lf 13758980293)) (lf 16040943823)) (node (node (lf 17043571204103) (lf 123155503644696) (lf 17043571204103) (lf 17043571204103)) (node (lf 63225878470707) (lf 116010288382000) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 1062942977796046890) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 10671546515) (lf 123157516910646) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 639585917903945736) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 8707908145663846449220) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 303139) (lf 9372081019704308629600) (lf 303139) (lf 303139)) (node (lf 565315) (lf 6493992585651732906004) (lf 565315) (lf 565315)) (lf 16443580645) (lf 3375457))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 1004399484933111844) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967755) (lf 7674638258362913259556) (lf 131405666967755) (lf 131405666967755)) (lf 893033)) (node (node (lf 26939175854089) (lf 9371783745845017919518) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443138197) (lf 1004407182454145074) (lf 16443138197) (lf 16443138197)) (node (lf 1777875) (lf 855780690384879664) (lf 1777875) (lf 1777875)) (lf 115457101795695841518534718)) (node (node (lf 7969822190145161576596) (lf 9371873833230728282170) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 8707601867903835865096) (lf 1564735) (lf 1564735)) (lf 794719) (lf 3326247)) (node (node (lf 1876133) (lf 1044957718224109576) (lf 1876133) (lf 1876133)) (node (lf 8412670172895966150788) (lf 765702107344224292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577798375) (lf 3342701))) (node (node (node (lf 13490004103) (lf 7600959357463881646096) (lf 13490004103) (lf 13490004103)) (node (lf 16040468623) (lf 116009617293350) (lf 16040468623) (lf 16040468623)) (node (lf 6510223439) (lf 8560145024297365651492) (lf 6510223439) (lf 6510223439)) (lf 16846315699)) (node (node (lf 14027071633) (lf 9371765739143089799212) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407757334) (lf 122609505796156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 8707908134668730171440) (lf 5973385289) (lf 5973385289)) (lf 1024097)) (node (node (lf 1319061) (lf 9298086860234290741312) (lf 1319061) (lf 1319061)) (node (lf 12953575607) (lf 7674674271766769500168) (lf 12953575607) (lf 12953575607)) (lf 876645) (lf 3391803)) (node (node (lf 15637733541) (lf 1004407180038225934) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485877768) (lf 936842191719497770) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315742763) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 13087408144) (lf 90117) (lf 90117)) (node (lf 15637880999) (lf 1071979316391034894) (lf 15637880999) (lf 15637880999)) (node (lf 114912455598217) (lf 801737501433020464) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059)) (node (node (lf 7379382255801213173892) (lf 112159850332176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583339) (lf 1044957720237375526) (lf 16040583339) (lf 16040583339)) (node (lf 6510223437) (lf 8707908128071660404772) (lf 6510223437) (lf 6510223437)) (lf 13724936101522781798484)) (node (node (lf 3422724115) (lf 105564659515436) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 130856849883196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1062947375842558002) (lf 15101272277) (lf 15101272277)) (lf 3187075)) (node (node (lf 10551960965571011592206) (lf 123158187999296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325111) (lf 1062924286098374664) (lf 12819325111) (lf 12819325111)) (lf 106994141370981130044981282) (lf 3350935))) (node (node (node (lf 1597575) (lf 13087752250) (lf 1597575) (lf 1597575)) (node (lf 1044936280432230536) (lf 1098994317488193556) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13893197963) (lf 107762877497404) (lf 13893197963) (lf 13893197963)) (lf 139104127590573)) (node (node (lf 1679499) (lf 102264782405656) (lf 1679499) (lf 1679499)) (node (lf 4362477585) (lf 1044957720505810986) (lf 4362477585) (lf 4362477585)) (node (lf 8265082710607389065360) (lf 7010555475006696325162) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523849851)) (node (node (lf 1253525) (lf 9371783759039157452854) (lf 1253525) (lf 1253525)) (node (lf 1531963) (lf 1071979320820219984) (lf 1531963) (lf 1531963)) (node (lf 1827027) (lf 1071971067906097212) (lf 1827027) (lf 1827027)) (lf 3457297)) (node (node (lf 123705863954585) (lf 138552156323916) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362575921) (lf 765690006005432334) (lf 4362575921) (lf 4362575921)) (lf 7315726437) (lf 3440975))) (node (node (node (lf 13221568645) (lf 13825761358) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 127557510103144) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906513101) (lf 747687702123823140) (lf 15906513101) (lf 15906513101)) (lf 1144045712696983758)) (node (node (lf 9731956871) (lf 9371720695450234617886) (lf 9731956871) (lf 9731956871)) (node (lf 12550856883) (lf 950373882396278832) (lf 12550856883) (lf 12550856883)) (node (lf 134704470204565) (lf 8707718980185845383210) (lf 134704470204565) (lf 134704470204565)) (lf 68727329366077)) (node (node (lf 1253401) (lf 9372080996614564446262) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 792721504474628104) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101305045) (lf 3178789)) (node (node (lf 1368227) (lf 1004393985495842824) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 7674611227969055965204) (lf 46734412161093) (lf 46734412161093)) (lf 15906676901) (lf 3539297))) (node (node (node (lf 11208351879) (lf 7084369458605781860368) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 950373881590972452) (lf 15906218149) (lf 15906218149)) (node (lf 8191291231262545068174) (lf 7231952429390097743908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7315529777)) (node (node (lf 10035389090457605750792) (lf 109961766567966) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101167016476820) (lf 122607895019576) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728711) (lf 1071953475719888944) (lf 1728711) (lf 1728711)) (lf 1148555360443678942)) (node (node (lf 1302683) (lf 139650460008506) (lf 1302683) (lf 1302683)) (node (lf 69823350956087) (lf 7010528434717234380808) (lf 69823350956087) (lf 69823350956087)) (lf 1827023) (lf 3309867)) (node (node (lf 10847144912192639614982) (lf 950340894765252622) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 1044925284241702948) (lf 13490512007) (lf 13490512007)) (lf 16040911015) (lf 3195253)))) (node (node (node (node (lf 155655) (lf 13087473688) (lf 155655) (lf 155655)) (node (lf 15637815461) (lf 950356288330924052) (lf 15637815461) (lf 15637815461)) (node (lf 8560262142083443769540) (lf 882802294725836848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846250155)) (node (node (lf 5033517067) (lf 123154966773776) (lf 5033517067) (lf 5033517067)) (node (lf 16040386703) (lf 1004399485335765034) (lf 16040386703) (lf 16040386703)) (node (lf 53331750363153) (lf 765703200144965670) (lf 53331750363153) (lf 53331750363153)) (lf 16980549845)) (node (node (lf 12013756563) (lf 113261241024556) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1004417078864248894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 7674701319752812838968) (lf 15101272217) (lf 15101272217)) (lf 3285391)) (node (node (lf 86441664369572064459407374) (lf 139650862661696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 9002893888271801679880) (lf 17114325175) (lf 17114325175)) (lf 1876163) (lf 3178821))) (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (node (lf 10994520700901422022666) (lf 116009886548010) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928820162629) (lf 130852622024764) (lf 59928820162629) (lf 59928820162629)) (lf 1067481769849749676)) (node (node (lf 13758734481) (lf 9298023787849274884120) (lf 13758734481) (lf 13758734481)) (node (lf 11879686289) (lf 1071979318270083114) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229187940496) (lf 7674647268860702900266) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980599027)) (node (node (lf 1745045) (lf 9298023804341949300790) (lf 1745045) (lf 1745045)) (node (lf 67624059232299) (lf 1071984269629177960) (lf 67624059232299) (lf 67624059232299)) (node (lf 2056403) (lf 1099005860212703292) (lf 2056403) (lf 2056403)) (lf 3227925)) (node (node (lf 15100813465) (lf 139651802185806) (lf 15100813465) (lf 15100813465)) (node (lf 106115691323553) (lf 936826793187835918) (lf 106115691323553) (lf 106115691323553)) (lf 7852630117) (lf 3473749))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 130856044986478) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 7010528450110397169700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449976881)) (node (node (lf 10671480971) (lf 8264961087021922041886) (lf 10671480971) (lf 10671480971)) (node (lf 16308986035) (lf 1062965522348212272) (lf 16308986035) (lf 16308986035)) (node (lf 9003002017000365523092) (lf 8707908131370195288106) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139105000128748)) (node (node (lf 10330573028832560988180) (lf 105565599039546) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723570860077) (lf 1062937482117349384) (lf 68723570860077) (lf 68723570860077)) (lf 14832804045) (lf 3309861)) (node (node (lf 1315075282931302404) (lf 1004399483054063624) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 97926681115943859833552900) (lf 8707655917696434176020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9003074085041038983332) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 9371783738148436525072) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879669903) (lf 1062972118612672548) (lf 11879669903) (lf 11879669903)) (node (lf 1712209) (lf 936838887815741476) (lf 1712209) (lf 1712209)) (lf 663601)) (node (node (lf 11879456911) (lf 123155906297886) (lf 11879456911) (lf 11879456911)) (node (lf 134152767963284) (lf 1004417078461595704) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023647) (lf 8707718983484380266544) (lf 2023647) (lf 2023647)) (lf 9408965512754617893054)) (node (node (lf 10671579283) (lf 109964048269376) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705567) (lf 792708305234821128) (lf 69823216705567) (lf 69823216705567)) (lf 12986944728738600517712) (lf 3227955)) (node (node (lf 12282290311) (lf 950352989393338382) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 91270203015206) (lf 1646665) (lf 1646665)) (lf 7047258185) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 11543085091) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 122605479100436) (lf 12416589961) (lf 12416589961)) (node (lf 8560262142083443769480) (lf 1071953479075741744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389501005)) (node (node (lf 1663115) (lf 7822194189957278826520) (lf 1663115) (lf 1663115)) (node (lf 1071953479747289230) (lf 122606955495466) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573325) (lf 8707655927592038826022) (lf 123709085573325) (lf 123709085573325)) (lf 8523800631)) (node (node (lf 46730922074117) (lf 123156845821996) (lf 46730922074117) (lf 46730922074117)) (node (lf 171528109367350) (lf 950373883738456132) (lf 171528109367350) (lf 171528109367350)) (node (lf 761883) (lf 1044939574134423612) (lf 761883) (lf 761883)) (lf 3178761)) (node (node (lf 8191210140627843104918) (lf 8265069196502723313736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356260921) (lf 9002947931467330224136) (lf 35738356260921) (lf 35738356260921)) (lf 1892547) (lf 3342661))) (node (node (node (lf 1409359877) (lf 927851487487967304) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 122607493185586) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285802504266) (lf 1071964474192019524) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1957999)) (node (node (lf 918828891648376964) (lf 113259898847256) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 12953460909) (lf 1004400585250062384) (lf 12953460909) (lf 12953460909)) (node (lf 1990867) (lf 855777391849996330) (lf 1990867) (lf 1990867)) (lf 17114816747)) (node (node (lf 3691241495) (lf 113261912113206) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276715) (lf 1099008065611399276) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 7674728344649111994430) (lf 2056347) (lf 2056347)) (lf 3408153)) (node (node (lf 123705863905425) (lf 139652204838996) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115624272032) (lf 765699907515662356) (lf 106115624272032) (lf 106115624272032)) (lf 7852564517) (lf 3391835))) (node (node (node (lf 1006706695) (lf 17046986878) (lf 1006706695) (lf 1006706695)) (node (lf 11879686315) (lf 950352990869733412) (lf 11879686315) (lf 11879686315)) (node (lf 100948774286038799349235726) (lf 792723698397610020) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 909393)) (node (node (lf 13892837519) (lf 7084387480700872769566) (lf 13892837519) (lf 13892837519)) (node (lf 16443187379) (lf 1098994319367241776) (lf 16443187379) (lf 16443187379)) (node (lf 974919) (lf 8707664940288851722288) (lf 974919) (lf 974919)) (lf 139104597410012)) (node (node (lf 101715094446217) (lf 109963645616186) (lf 101715094446217) (lf 101715094446217)) (node (lf 1423205656265465914) (lf 738665109706276872) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 1810637) (lf 3227943)) (node (node (lf 10773348923200854310916) (lf 1004407179635572744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 1062930883168141332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927719) (lf 3342697))) (node (node (node (lf 9731907719) (lf 105562780467216) (lf 9731907719) (lf 9731907719)) (node (lf 16040468647) (lf 950356289538883622) (lf 16040468647) (lf 16040468647)) (node (lf 44535523155985) (lf 1098968476816998436) (lf 44535523155985) (lf 44535523155985)) (lf 16577896691)) (node (node (lf 11879456905) (lf 139648580960286) (lf 11879456905) (lf 11879456905)) (node (lf 34638441930791) (lf 116011630624828) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 8560226095687728234544) (lf 2023575) (lf 2023575)) (lf 1040481)) (node (node (lf 12550627467) (lf 7822347334334842257472) (lf 12550627467) (lf 12550627467)) (node (lf 12953575611) (lf 8707655911099364409352) (lf 12953575611) (lf 12953575611)) (lf 1013431976714764448) (lf 3211577)) (node (node (lf 11879637157) (lf 950360685974847502) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 828755800662409258) (lf 57729796874249) (lf 57729796874249)) (lf 128108541542600) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 878307492667850806) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 1004417076045676564) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7181279307) (lf 101165807665208) (lf 7181279307) (lf 7181279307)) (lf 110016824868412175078228012)) (node (node (lf 11476885643) (lf 7379517368183718068248) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 1004410480452206634) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1044926379994873894) (lf 123709085556937) (lf 123709085556937)) (lf 17114783927)) (node (node (lf 1243039678253408260) (lf 7600896327959819272246) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953526455) (lf 1044951125986181200) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 1062957271447273532) (lf 1810643) (lf 1810643)) (lf 3293455)) (node (node (lf 10805829785) (lf 139651399532616) (lf 10805829785) (lf 10805829785)) (node (lf 4362592313) (lf 87970460172302) (lf 4362592313) (lf 4362592313)) (lf 1990851) (lf 3391821))) (node (node (node (lf 4630683653) (lf 13423370312) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 122608298491966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906480331) (lf 1098992669026058320) (lf 15906480331) (lf 15906480331)) (lf 140203773452495)) (node (node (lf 43432789811215) (lf 9298167903037351002136) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289668611578869858322) (lf 122607358148656) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726248130400632900) (lf 1098971775351881770) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372081034555501134010)) (node (node (lf 12282159251) (lf 9298167919530025418806) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 7674485120582419595272) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 8707908152260916215888) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 319523) (lf 139654889193596) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 738671706776043540) (lf 1614019) (lf 1614019)) (lf 15638241477) (lf 3408225))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (node (lf 15906218155) (lf 116009483075620) (lf 15906218155) (lf 15906218155)) (node (lf 114912858300559) (lf 8560081973902582349860) (lf 114912858300559) (lf 114912858300559)) (lf 7315726417)) (node (node (lf 44531361898505) (lf 7822284265248361283614) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416491669) (lf 1004410480989077554) (lf 12416491669) (lf 12416491669)) (node (lf 1827033) (lf 882802288551755824) (lf 1827033) (lf 1827033)) (lf 140204578889967)) (node (node (lf 7969822186296669536392) (lf 123157785346106) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 747672308961034248) (lf 35738356244535) (lf 35738356244535)) (lf 778319) (lf 3162411)) (node (node (lf 1324087979878400006) (lf 1062965519663857672) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1630279) (lf 792723705108496420) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 3285391))) (node (node (node (lf 10268778629) (lf 8265042144118633463824) (lf 10268778629) (lf 10268778629)) (node (lf 12819194023) (lf 122606687060006) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 8707718976887310499876) (lf 53331750412305) (lf 53331750412305)) (lf 9224480056519836713138)) (node (node (lf 14027202705) (lf 7084387488397454164012) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 127557509644348) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385241) (lf 8781695110963702595632) (lf 5973385241) (lf 5973385241)) (lf 1024065)) (node (node (lf 1810593) (lf 9371873836529263165504) (lf 1810593) (lf 1810593)) (node (lf 140200686117047) (lf 855758700152324104) (lf 140200686117047) (lf 140200686117047)) (lf 942181) (lf 3178813)) (node (node (lf 12416589991) (lf 1004410478573158414) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035271) (lf 1044928582776586282) (lf 128107132035271) (lf 128107132035271)) (lf 7449960491) (lf 837759150552727568))))) (node (node (node (node (node (lf 155653) (lf 774708756306296856) (lf 155653) (lf 155653)) (node (lf 15637733513) (lf 122606285127700) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 828759099197292592) (lf 128106595131529) (lf 128106595131529)) (lf 16846282987)) (node (node (lf 1138699) (lf 8265069165716397735952) (lf 1138699) (lf 1138699)) (node (lf 16040419471) (lf 1062972118746890278) (lf 16040419471) (lf 16040419471)) (node (lf 53331750395921) (lf 8781713118765142343716) (lf 53331750395921) (lf 53331750395921)) (lf 1675407238955302996)) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 134154579509308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 8707718984583891894322) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 10551960982613777399830) (lf 9298167925027583557696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866551) (lf 1071931485487333384) (lf 140200551866551) (lf 140200551866551)) (lf 1892581) (lf 3375425))) (node (node (node (lf 1204363) (lf 927848738507571264) (lf 1204363) (lf 1204363)) (node (lf 1044936280432214152) (lf 116009483894820) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8634004080183119200394) (lf 114359947362364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127393965)) (node (node (lf 1187973) (lf 7379562404179991855128) (lf 1187973) (lf 1187973)) (node (lf 1369129474381414416) (lf 1062965521945559082) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 941365585509941392) (lf 7674638261661448142890) (lf 941365585509941392) (lf 941365585509941392)) (lf 8389615675)) (node (node (lf 14295441557) (lf 7600923349557583544374) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 1062977069569114216) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056415) (lf 1098992666072973372) (lf 2056415) (lf 2056415)) (lf 3522833)) (node (node (lf 123708011454623) (lf 139651667968076) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543153) (lf 792711603769704462) (lf 4362543153) (lf 4362543153)) (lf 7852597349) (lf 3457359))) (node (node (node (lf 1220741) (lf 13826023502) (lf 1220741) (lf 1220741)) (node (lf 33538124898341) (lf 127558315409512) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738501) (lf 6494019616045590200356) (lf 14832738501) (lf 14832738501)) (lf 7449976937)) (node (node (lf 113809185431687) (lf 6863008537417445982238) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282388627) (lf 1004417077924724784) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 7674728333653995716650) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 114852565098911132447113276)) (node (node (lf 31337759285257) (lf 7379562422871689527354) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 87970057519112) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101305037) (lf 3195173)) (node (node (lf 1400995) (lf 950352988990685192) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 8707628896098669903892) (lf 55531042086981) (lf 55531042086981)) (lf 16443547845) (lf 3162467))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 1062946280693907620) (lf 1004417077119418404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297806) (lf 8707691955289546227748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 860241)) (node (node (lf 1225023082331250696) (lf 9298077834343338311710) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 134152768077988) (lf 1004407182856798264) (lf 134152768077988) (lf 134152768077988)) (node (lf 2023635) (lf 1098975073886765104) (lf 2023635) (lf 2023635)) (lf 1148555360443547838)) (node (node (lf 1269907) (lf 7600959383852160712768) (lf 1269907) (lf 1269907)) (node (lf 69823350956063) (lf 7674611221371986198536) (lf 69823350956063) (lf 69823350956063)) (lf 2089183) (lf 3211569)) (node (node (lf 1499303) (lf 122606285078542) (lf 1499303) (lf 1499303)) (node (lf 15503843527) (lf 1062939682751217700) (lf 15503843527) (lf 15503843527)) (lf 16577781927) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 878307491057238046) (lf 155659) (lf 155659)) (node (lf 12416491657) (lf 1004399483859370004) (lf 12416491657) (lf 12416491657)) (node (lf 7969930299079227113608) (lf 936845490254381104) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15772246187)) (node (node (lf 1171595) (lf 138548129792016) (lf 1171595) (lf 1171595)) (node (lf 16040583311) (lf 950357389318963242) (lf 16040583311) (lf 16040583311)) (node (lf 5436416017) (lf 6567833615037838524454) (lf 5436416017) (lf 5436416017)) (lf 16443547861)) (node (node (lf 7748434236364146507923) (lf 8265096202707324796972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1044957721847988286) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 8560172056890246201400) (lf 14564270233) (lf 14564270233)) (lf 3293443)) (node (node (lf 105014166282383) (lf 9372081002112122585152) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 8560226073697495678984) (lf 17114325151) (lf 17114325151)) (lf 1876131) (lf 3195205))) (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (node (lf 10994736881380184383522) (lf 122606956314666) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59929625468997) (lf 134151156957244) (lf 59929625468997) (lf 59929625468997)) (lf 1135037413930401964)) (node (node (lf 1417349) (lf 7822320290746845429784) (lf 1417349) (lf 1417349)) (node (lf 1581233) (lf 1098994318964588586) (lf 1581233) (lf 1581233)) (node (lf 696403) (lf 8707664936990316838954) (lf 696403) (lf 696403)) (lf 16980599019)) (node (node (lf 2080579607) (lf 9371810780636921724982) (lf 2080579607) (lf 2080579607)) (node (lf 34638576115755) (lf 1099005867393450088) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 1071986461069115452) (lf 1728667) (lf 1728667)) (lf 3277077)) (node (node (lf 12953329809) (lf 9372081009808703979598) (lf 12953329809) (lf 12953329809)) (node (lf 106115288670369) (lf 1062927584633257998) (lf 106115288670369) (lf 106115288670369)) (lf 7315693637) (lf 3424599))) (node (node (node (lf 13221666949) (lf 16912769148) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 130856850292846) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 7674611236765148987428) (lf 1695823) (lf 1695823)) (lf 909417)) (node (node (lf 13892706443) (lf 100066161770526) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 1062972119417978928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 8781713122063677227050) (lf 729159) (lf 729159)) (lf 139105000128732)) (node (node (lf 10330573028832560988168) (lf 9371810782835944980538) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723839311917) (lf 1071944681372106760) (lf 68723839311917) (lf 68723839311917)) (lf 16980353237) (lf 3326245)) (node (node (lf 1315106069726666786) (lf 950360685572194312) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 117111747322053) (lf 882786895388966932) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 3211625))) (node (node (node (lf 9739988966106397196292) (lf 7379562399781945344016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040468651) (lf 1071979317867429924) (lf 16040468651) (lf 16040468651)) (node (lf 44535523156041) (lf 1044925280483246116) (lf 44535523156041) (lf 44535523156041)) (lf 13577299093589848621104)) (node (node (lf 14026940559) (lf 9298167906335885885470) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 1044951124375568440) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 7674728336952530599984) (lf 1826967) (lf 1826967)) (lf 1040509)) (node (node (lf 10671579275) (lf 8265060184905422045248) (lf 10671579275) (lf 10671579275)) (node (lf 69823216672799) (lf 7231916385199915925512) (lf 69823216672799) (lf 69823216672799)) (lf 123709622460577) (lf 3277107)) (node (node (lf 15503646887) (lf 1004396184921784334) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 936839992696242214) (lf 57729796874309) (lf 57729796874309)) (lf 1621353597059760200) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 11544059948) (lf 1138821) (lf 1138821)) (node (lf 15637881009) (lf 1004407180440879124) (lf 15637881009) (lf 15637881009)) (node (lf 8560262142083443753096) (lf 1098975076840013872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8389500973)) (node (node (lf 10403045515) (lf 8264916047727113371672) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369614) (lf 950363986388828202) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573321) (lf 855775192826740774) (lf 123709085573321) (lf 123709085573321)) (lf 17114783987)) (node (node (lf 1243006692703223812) (lf 138550008840236) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 171528109367320) (lf 1062965523690389572) (lf 171528109367320) (lf 171528109367320)) (node (lf 614427) (lf 1062953972912341052) (lf 614427) (lf 614427)) (lf 3211529)) (node (node (lf 8191210140627843104910) (lf 113263120072776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356260913) (lf 8707908112678497615880) (lf 35738356260913) (lf 35738356260913)) (lf 1990891) (lf 3408201))) (node (node (node (lf 2483101701) (lf 954873085252239432) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 122607895838776) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285802504260) (lf 1044949473497514064) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 8523735119)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 950360688256548912) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 936842186350624810) (lf 1728659) (lf 1728659)) (lf 17114816699)) (node (node (lf 10268893331) (lf 9298086854736732602422) (lf 10268893331) (lf 10268893331)) (node (lf 105015911211163) (lf 1099008066416705644) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 8707800055974254477374) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424537)) (node (node (lf 123708011454617) (lf 138553498501216) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115624206496) (lf 792721505279934484) (lf 106115624206496) (lf 106115624206496)) (lf 6778560549) (lf 3539291))) (node (node (node (lf 2617319431) (lf 17046683715) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577771) (lf 1004396186398179364) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465358) (lf 7010555471708161441828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 909361)) (node (node (lf 7600770206283894702214) (lf 8264979101420431556638) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12013838485) (lf 1099000916437008432) (lf 12013838485) (lf 12013838485)) (node (lf 581655) (lf 828759092486406192) (lf 581655) (lf 581655)) (lf 2089087)) (node (node (lf 101715631349897) (lf 9298077849736501100602) (lf 101715631349897) (lf 101715631349897)) (node (lf 1423205656064114732) (lf 7010501413119470108680) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 2072797) (lf 3260711)) (node (node (lf 1417381) (lf 950373879711924232) (lf 1417381) (lf 1417381)) (node (lf 8412634141899923931268) (lf 1071938082557100052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6912794663) (lf 3195245))) (node (node (node (lf 110510650499207) (lf 9371810759746200797200) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819243151) (lf 1004399485067329574) (lf 12819243151) (lf 12819243151)) (node (lf 5436465225) (lf 7231979450987862016036) (lf 5436465225) (lf 5436465225)) (lf 16846332147)) (node (node (lf 14026940553) (lf 9372080983420424912926) (lf 14026940553) (lf 14026940553)) (node (lf 34638307680295) (lf 122608700391484) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 8707800048277673082928) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1040449)) (node (node (lf 1319067) (lf 8265069192104676802624) (lf 1319067) (lf 1319067)) (node (lf 106115691405471) (lf 7674647250169005228040) (lf 106115691405471) (lf 106115691405471)) (lf 1013431976714698912) (lf 3277113)) (node (node (lf 12416508069) (lf 116008006680590) (lf 12416508069) (lf 12416508069)) (node (lf 99135754527527676485877828) (lf 93469226270762) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1925227) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 1044936280432230564) (lf 1044957719029415956) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893214411) (lf 882806692772347960) (lf 13893214411) (lf 13893214411)) (lf 139104127639757)) (node (node (lf 13624500363) (lf 7084387477402337886232) (lf 13624500363) (lf 13624500363)) (node (lf 35737416605713) (lf 950373881993625642) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 1062940778772791334) (lf 123709085556881) (lf 123709085556881)) (lf 16577781943)) (node (node (lf 10268876947) (lf 7822257256844736544822) (lf 10268876947) (lf 10268876947)) (node (lf 1581241) (lf 1062965524495695952) (lf 1581241) (lf 1581241)) (node (lf 1810635) (lf 1071964470836232252) (lf 1810635) (lf 1810635)) (lf 3375377)) (node (node (lf 10805829777) (lf 8265069198701746569292) (lf 10805829777) (lf 10805829777)) (node (lf 4362592305) (lf 855771899660582926) (lf 4362592305) (lf 4362592305)) (lf 1597603) (lf 3457357))) (node (node (node (lf 4630814725) (lf 13691543628) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 122608701145156) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1062977066146562152) (lf 130306155323589) (lf 130306155323589)) (lf 17114718439)) (node (node (lf 9961593089371192508422) (lf 138548666662936) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11289920815357227327522) (lf 1004407182319927344) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762089264516544363790356) (lf 7231979454286396899370) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701)) (node (node (lf 10671546503) (lf 9371954895824997842998) (lf 10671546503) (lf 10671546503)) (node (lf 855786745484361882) (lf 7674512142180183867400) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 8781695128555888640080) (lf 8389402717) (lf 8389402717)) (lf 3473695)) (node (node (lf 352291) (lf 1004380791356112904) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 7674584206371291693076) (lf 1630403) (lf 1630403)) (lf 15638241445) (lf 3440993))) (node (node (node (lf 11208302727) (lf 94567664025616) (lf 11208302727) (lf 11208302727)) (node (lf 11879686309) (lf 122606552842276) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967695) (lf 8707655926492527198244) (lf 131405666967695) (lf 131405666967695)) (lf 7315726385)) (node (node (lf 44533509398543) (lf 105563719991326) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443187365) (lf 1062965522482430002) (lf 16443187365) (lf 16443187365)) (node (lf 1777863) (lf 936845484885508144) (lf 1777863) (lf 1777863)) (lf 140204578889919)) (node (node (lf 7969822190145161576584) (lf 9298167921729048674362) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244511) (lf 7674593206973476683784) (lf 35738356244511) (lf 35738356244511)) (lf 1040479) (lf 3195179)) (node (node (lf 1324114369164140578) (lf 1062972116733624328) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5302198343) (lf 90170691387428) (lf 5302198343) (lf 5302198343)) (lf 15638257831) (lf 3457393))) (node (node (node (lf 13490004101) (lf 109960827043856) (lf 13490004101) (lf 13490004101)) (node (lf 11476983951) (lf 1004407181648838694) (lf 11476983951) (lf 11476983951)) (node (lf 5436465169) (lf 7674728330355460833316) (lf 5436465169) (lf 5436465169)) (lf 2007157)) (node (node (lf 114910844690577) (lf 7822257251347178405932) (lf 114910844690577) (lf 114910844690577)) (node (lf 101717107957927) (lf 127558314950716) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 8781713125362212110384) (lf 6510288969) (lf 6510288969)) (lf 8389402689)) (node (node (lf 1810581) (lf 116561118134336) (lf 1810581) (lf 1810581)) (node (lf 12953575583) (lf 882780298319200264) (lf 12953575583) (lf 12953575583)) (lf 876647) (lf 3244349)) (node (node (lf 11879637129) (lf 1004417075643023374) (lf 11879637129) (lf 11879637129)) (node (lf 128106595147913) (lf 1062942981286101034) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 878307490117713936))))) (node (node (node (node (node (lf 286725) (lf 878296495538143256) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 950352989795991572) (lf 12416589989) (lf 12416589989)) (node (lf 128107132035209) (lf 96767761154096) (lf 128107132035209) (lf 128107132035209)) (lf 16040943819)) (node (node (lf 2885804043) (lf 113259361976336) (lf 2885804043) (lf 2885804043)) (node (lf 12819161231) (lf 1071979318001647654) (lf 12819161231) (lf 12819161231)) (node (lf 5436448785) (lf 9003074047650059616292) (lf 5436448785) (lf 5436448785)) (lf 16980549875)) (node (node (lf 12013707411) (lf 8265060173910305767468) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 134155384815676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 936849882932019256) (lf 14564368537) (lf 14564368537)) (lf 3227907)) (node (node (lf 10551960982613777399822) (lf 9371954901322555981888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325087) (lf 7674701293364533772296) (lf 12819325087) (lf 12819325087)) (lf 1925349) (lf 3506497))) (node (node (node (lf 1335435) (lf 954868679756480547) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 122606553661476) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 127554087092284) (lf 1679437) (lf 1679437)) (lf 1135037413930598604)) (node (node (lf 1417361) (lf 7822284261949826400280) (lf 1417361) (lf 1417361)) (node (lf 1450157) (lf 1062972119015325738) (lf 1450157) (lf 1450157)) (node (lf 1008921229322190992) (lf 8560081977201117233194) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523833403)) (node (node (lf 14295441557) (lf 8265006136212335362102) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399019) (lf 1062977070374420584) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826971) (lf 1062977062656868412) (lf 1826971) (lf 1826971)) (lf 3178773)) (node (node (lf 10805780625) (lf 123159127523406) (lf 10805780625) (lf 10805780625)) (node (lf 11806208975238779568176) (lf 7674638246268285353998) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047258181) (lf 3539279))) (node (node (node (lf 1351813) (lf 14228676692) (lf 1351813) (lf 1351813)) (node (lf 59926403964965) (lf 129756533358700) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480325) (lf 6789167521225479897124) (lf 15906480325) (lf 15906480325)) (lf 909421)) (node (node (lf 10671497359) (lf 7084369466302363254814) (lf 10671497359) (lf 10671497359)) (node (lf 16308953267) (lf 1044951123838697520) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 8560226092389193351210) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139105067245805)) (node (node (lf 10330428896601853558792) (lf 7600923351756606799930) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026797) (lf 882793497022201864) (lf 35738222026797) (lf 35738222026797)) (lf 16980386013) (lf 3227941)) (node (node (lf 1466531) (lf 1004396184519131144) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 792714902304587796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547813) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 9371765723749927010320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879669927) (lf 1044957720103157796) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125265038) (lf 855774093315112996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 860209)) (node (node (lf 9731956873) (lf 9298086841542593069086) (lf 9731956873) (lf 9731956873)) (node (lf 134152768077972) (lf 950367285863284792) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728663) (lf 7674701315354766327856) (lf 1728663) (lf 1728663)) (lf 1148555359906676926)) (node (node (lf 1269899) (lf 7822320312737077985344) (lf 1269899) (lf 1269899)) (node (lf 34638576148511) (lf 8560054936911655288840) (lf 34638576148511) (lf 34638576148511)) (lf 1826975) (lf 3162419)) (node (node (lf 1368199) (lf 1004392886386851854) (lf 1368199) (lf 1368199)) (node (lf 13893165191) (lf 765703206855852070) (lf 13893165191) (lf 13893165191)) (lf 9076870068535266164902) (lf 3309941)))) (node (node (node (node (lf 548883) (lf 10940039198) (lf 548883) (lf 548883)) (node (lf 15637880997) (lf 950360686377500692) (lf 15637880997) (lf 15637880997)) (node (lf 8560226109437932765320) (lf 1044931881311469616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613)) (node (node (lf 1269899) (lf 139647641436176) (lf 1269899) (lf 1269899)) (node (lf 855780697633505422) (lf 950360687853895722) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510223377) (lf 792724797909237798) (lf 6510223377) (lf 6510223377)) (lf 1135041812513980628)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1062972120357503038) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627771322520) (lf 882809985133166652) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3318163)) (node (node (lf 105014032031887) (lf 7600977402648716738632) (lf 105014032031887) (lf 105014032031887)) (node (lf 9371810785588751548574) (lf 8707800026287440527368) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1925351) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 1144021520621748288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 116010289201200) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114947140) (lf 936853186835775550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298226494919463764140)) (node (node (lf 1679493) (lf 109961363914776) (lf 1679493) (lf 1679493)) (node (lf 1450129) (lf 1099000916034355242) (lf 1450129) (lf 1450129)) (node (lf 1745107) (lf 828755793951522858) (lf 1745107) (lf 1745107)) (lf 16980598971)) (node (node (lf 3691192343) (lf 109963377180726) (lf 3691192343) (lf 3691192343)) (node (lf 67624193450027) (lf 1071986467847127148) (lf 67624193450027) (lf 67624193450027)) (node (lf 2056395) (lf 1099008059235991612) (lf 2056395) (lf 2056395)) (lf 3293461)) (node (node (lf 15100813457) (lf 123159530176596) (lf 15100813457) (lf 15100813457)) (node (lf 869299194036617376) (lf 7674701296663068655630) (lf 869299194036617376) (lf 869299194036617376)) (lf 7315693605) (lf 3539287))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (node (lf 59927477755949) (lf 134155385176180) (lf 59927477755949) (lf 59927477755949)) (node (lf 61028331806735) (lf 8560054952304818077732) (lf 61028331806735) (lf 61028331806735)) (lf 7449944145)) (node (node (lf 10671480967) (lf 9297978755151535980574) (lf 10671480967) (lf 10671480967)) (node (lf 12416606373) (lf 1071972721602969648) (lf 12416606373) (lf 12416606373)) (node (lf 729111) (lf 9003074050948594499626) (lf 729111) (lf 729111)) (lf 139105000063196)) (node (node (lf 10330573028832560971784) (lf 7600959380553625829434) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1423172670715281452) (lf 6272631650169745866760) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 1810645) (lf 3162407)) (node (node (lf 10773348923200854310916) (lf 116007604027400) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 936830091722719252) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 3260777))) (node (node (node (lf 9740205138888510980100) (lf 7600923328666862616592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243175) (lf 950352991003951142) (lf 12819243175) (lf 12819243175)) (node (lf 53331750412365) (lf 1062939679261163556) (lf 53331750412365) (lf 53331750412365)) (lf 1990771)) (node (node (lf 88520417992841) (lf 9371954882630858309662) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638441930803) (lf 1062965522885083192) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 8560172052492199690288) (lf 2023623) (lf 2023623)) (lf 8523849825)) (node (node (lf 12550660251) (lf 112163071557696) (lf 12550660251) (lf 12550660251)) (node (lf 11732696719620923932726) (lf 7674638242969750470664) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 1013431976714764496) (lf 3424567)) (node (node (lf 12282290311) (lf 950356287928270862) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 792727003643379754) (lf 44535120437257) (lf 44535120437257)) (lf 15638257865) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 11543273516) (lf 1204357) (lf 1204357)) (node (lf 15637815433) (lf 1004410478975811604) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 97867272781874) (lf 1663051) (lf 1663051)) (lf 7315497005)) (node (node (lf 11476787339) (lf 94568200896536) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731336846) (lf 1004407181917274154) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858284177) (lf 882796790993616934) (lf 114912858284177) (lf 114912858284177)) (lf 16577880247)) (node (node (lf 10182981044251920580612) (lf 139649520484396) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 1062972120760156228) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 936856480001851452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293449)) (node (node (lf 8191210140627843072142) (lf 123158724870216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592317) (lf 8781713103371979554824) (lf 4362592317) (lf 4362592317)) (lf 1925315) (lf 3424585))) (node (node (node (lf 4630585349) (lf 1008916280780783688) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 14161281084) (lf 12550758539) (lf 12550758539)) (node (lf 14027432139) (lf 1062963872007028816) (lf 14027432139) (lf 14027432139)) (lf 17114718443)) (node (node (lf 17043571204107) (lf 9298113859841822457880) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466419) (lf 1004403883784994864) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1044928579018129450) (lf 1744981) (lf 1744981)) (lf 16846315707)) (node (node (lf 10671562903) (lf 9371873831031705026614) (lf 10671562903) (lf 10671562903)) (node (lf 138001528610987) (lf 720654014831771656) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 8707800059272789360708) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 8265006124671624741008) (lf 139653010145376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115221553312) (lf 87970862825492) (lf 106115221553312) (lf 106115221553312)) (lf 15906709733) (lf 3318163))) (node (node (node (lf 2617368583) (lf 17047249022) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 950356289404665892) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929432590) (lf 7231916400593078714404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449747505)) (node (node (lf 1187857) (lf 102265185058846) (lf 1187857) (lf 1187857)) (node (lf 16443138213) (lf 116010422599730) (lf 16443138213) (lf 16443138213)) (node (lf 103367511432038938879508502) (lf 8707691961886615994416) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523735103)) (node (node (lf 7969714099905612644488) (lf 8265069188806141919290) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1423205656265465900) (lf 7674584199774221926408) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 1826911) (lf 3309863)) (node (node (lf 1351813) (lf 1004417075240370184) (lf 1351813) (lf 1351813)) (node (lf 8412670170696942895236) (lf 7674728321559367811092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927463) (lf 3244397))) (node (node (node (lf 10268778631) (lf 7527172381168909221904) (lf 10268778631) (lf 10268778631)) (node (lf 16040583345) (lf 950360687585460262) (lf 16040583345) (lf 16040583345)) (node (lf 44535523123217) (lf 7674701308757696561188) (lf 44535523123217) (lf 44535523123217)) (lf 16443662515)) (node (node (lf 11879587985) (lf 100067101294636) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 116012436029500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 8781587024572645507120) (lf 6510288981) (lf 6510288981)) (lf 8523620417)) (node (node (lf 1269909) (lf 113262583201856) (lf 1269909) (lf 1269909)) (node (lf 140200686117051) (lf 7231952413996934955016) (lf 140200686117051) (lf 140200686117051)) (lf 843877) (lf 3309881)) (node (node (lf 11208532105) (lf 122605076447246) (lf 11208532105) (lf 11208532105)) (node (lf 99135164195684672269221896) (lf 882798996190953514) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449976939) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1008908582051905594) (lf 1204359) (lf 1204359)) (node (lf 1044931881714614408) (lf 1062965520469164052) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15772262603) (lf 936849888300892216) (lf 15772262603) (lf 15772262603)) (lf 139104127639725)) (node (node (lf 1187979) (lf 7379535382582227583000) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 1004417077522071594) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 6789194546121779052586) (lf 123709085524113) (lf 123709085524113)) (lf 1144050111280365750)) (node (node (lf 1220755) (lf 8264979114614571089974) (lf 1220755) (lf 1220755)) (node (lf 12953526425) (lf 1062972121565462608) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1044949469739221052) (lf 2056413) (lf 2056413)) (lf 3408145)) (node (node (lf 12953329823) (lf 123158993305676) (lf 12953329823) (lf 12953329823)) (node (lf 35738222010417) (lf 936836692953399310) (lf 35738222010417) (lf 35738222010417)) (lf 8929278100447367282850) (lf 3539277))) (node (node (node (lf 1122437) (lf 13691805772) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 116012436684880) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432133) (lf 1071984265401319528) (lf 14027432133) (lf 14027432133)) (lf 16040911055)) (node (node (lf 9731956875) (lf 139648178307096) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 950367285326413872) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704738771141) (lf 7674701312056231444522) (lf 134704738771141) (lf 134704738771141)) (lf 8389566525)) (node (node (lf 12282159239) (lf 138550679928886) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 738678308946083848) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 8781713142954398154832) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 417827) (lf 1004384089891045384) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 6494019607249497178132) (lf 1663171) (lf 1663171)) (lf 16443613413) (lf 3473761))) (node (node (node (lf 13355786375) (lf 9371720687753653223440) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 1004407181514620964) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532717199) (lf 9002803831672416895012) (lf 131405532717199) (lf 131405532717199)) (lf 893009)) (node (node (lf 44533509398537) (lf 9298023791147809767454) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443187349) (lf 1071979318806954034) (lf 16443187349) (lf 16443187349)) (node (lf 2023641) (lf 1044931877553012784) (lf 2023641) (lf 2023641)) (lf 140204578824383)) (node (node (lf 1269787) (lf 9371954898024021098554) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 6494019600652427411464) (lf 69823350956091) (lf 69823350956091)) (lf 778271) (lf 3244331)) (node (node (lf 1324114368157466630) (lf 1071979315988381704) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13893181639) (lf 882795697656070180) (lf 13893181639) (lf 13893181639)) (lf 16577847527) (lf 3482023))) (node (node (node (lf 13490069641) (lf 7600977371862391160848) (lf 13490069641) (lf 13490069641)) (node (lf 16040419495) (lf 1004410480183771174) (lf 16040419495) (lf 16040419495)) (node (lf 5436448841) (lf 8560226089090658467876) (lf 5436448841) (lf 5436448841)) (lf 1675407238955417700)) (node (node (lf 7674638256168252850312) (lf 102266124582956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015642841255) (lf 129756532932668) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 9003074054247129382960) (lf 6510288921) (lf 6510288921)) (lf 794689)) (node (node (lf 120957017735316) (lf 9298113881832055013440) (lf 120957017735316) (lf 120957017735316)) (node (lf 17114341567) (lf 936823494652952584) (lf 17114341567) (lf 17114341567)) (lf 942183) (lf 3277117)) (node (node (lf 15637815463) (lf 1044957718626762766) (lf 15637815463) (lf 15637815463)) (node (lf 119311039013061) (lf 1071950180540858410) (lf 119311039013061) (lf 119311039013061)) (lf 16846266603) (lf 10939924496))))))
set_option maxRecDepth 524288 in
private def p23547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c5ae8b65000e2dfc16b8b931bae2e3c2fc86c31bb21c0c3bd83569baf275c0e0836f044616f46ed85d70bfa07543148ddd1bae18aa6eec52f0d561b7c2cf8643077a0a342314ddb97220dbc32a8b6e9bb306f43a7875b03be373e004822e9b732dfc5ae85d3172215f43858b65037a001c6dc822d045e1e040438dcf170d36e61b78b6f16f20e7c6dc875b0e061dc41894db98e162de42be8b5d0ba62e441798b8716ca06f40038db90e061d6c11780871b9d375e2a886cc9b732de45ae82f116ea2dfc16b8b930ef60dbc5b7839f000e36e26eacb911b9f0a3459d4dcd86522dfa6dec5fb17211c0638080108e170dbc5b7870b16f236f46e3c39f16fd36f66e68b871b8e02440dd8dcd170e1c2c5bc836f05060a0459d82ef0e9e1c0c3bd8dbd1a8d37363858b791b9a1c0c3a78dce9ba72dfc5c986bf06a13736048877b06de36f46e686091a8d37363bd81d5000e070411d8323069e2dfa6dec1d903aa0704301823b0c521af4003832306a22dfa6d4c17106811f9e0dd82f105790bbe6e88057170e0bbc0ef470b8fce182438547e7841e2e341b78dcb16dd1c2e38581d506460704048823a8e171c2c3f347678b8618a2385c70b03ea2d740dd82dd05b62e4c59e867102060b02385c1f516ba083c5c685d10ed21c143a882ba86a71b0c1aa42bb837607740ef82f500ae2e1c1408b3a800f0dbc5b78dbd047a0dbc5b781c116fe09041278b65171e0244301823b0646001c5c982e105ba0b5c59e8b7916ea040c15d8dcd16b90aee0df82f105761da438287511ba207745c382ef8ba60a0c5c84007847a2dfc1b78b6f049e2e3c1208b650c060704048823b064627546df8b89000e0bbc5bc81f5041e0b3c16d8b5d081e2dd459e81bb1b521c2a177c0910c06070411d832306a61c0c3a7876705de2dd41998b871b9f37446e78b5c9ba306ec17981dd03b6174c02b8b91050a2cea6e7c36f16de37360fc827f171a372e3288b9085df06fc33882ef05790d4e1b78b6f073e024430181c104760c8c3bd86bf06a5001e002800700762cf417082d517262dd42d8867105821d9c38187e11b931afc33f4dbf808e0eec22383d90c5e04ac3458dbe85df0bbc1788b871b8f09ec5ae4dc5896e12e45c48dc38776370622383d887970ee42d884b9079536fe1dd83d90c5e36c42a6850509911c2e33881030e160b026dec5c3171e093c5bf4dbb8fde1d9a3f3c2cf16e91b4e34181190e1e1f9a365c6cb0a3e1b4a6dcc6bf06ad36de03284f49b6b0eec1ec4db38f1e1f6c3f24dad85122e1a3ecc7110fb136ae3f7874e8e131c243a94d9f8bf208b23eac6270d3b17fc300853483e3167c01781f10b3e00bc34e813f06111f3e3a887f10eb91e061938b7e86df07cc1b7470b8ece1c0c393811886df2dfc3e78b870e162e4c1b7832505ae2dd21b7cb5d0f9e2e1c3ea8b65040e2de41c982f3037609b41358b911676174c02b81e30ea61c243c086d706dd1f561038b790f9e2e1c5ae82f30e162e4c0dd8d9f167a0c9c10582d7171a2dd42e8810305761da4382875103b91f3e5bf870b17262d740dd8d9f167a081c5bc826916ca082c16b8b8d16ea174408182f106520aec3b487050ea2364c13a8b3a8e172d743e7870b04162e32385cb7f0d7e16946cf8b3d0ba21f542f683eb1b521a143f2870b0f1e36ac6d64db18776013c2e483d49b5b09746d68daf8cb22e3a6d6c5c30c5617f43268b909b57367c59e84271b562e241dc803b079536ae32c8447171d36a625b84b91712363e1dd804f0b920f5a3eac20716f216941798b871b3e2cf43e687050faa1f8c342867f096e12e42c08b890776013c2e483d9084e2dfc2238b8f0c3609241348b648f9f2d746cf8b3d040e2de41058b8d0b4a17446d484b709722e241dd804f0b920f5c1f585ed0f9e1c2c3ba8d8f062536a61058b8d040e2de42d28b7f1b1e0c4c3b987050fc61afc342472f83760772387c70f0e5d369e3f7875a9b4b1d446d1c7f10ed1368607b8b489b3f05e45a44d9d8a0a366e2a784c89b331fac3a34d978b5e00e40e94d958c1a027411d46318a86140c2b8462d8c5a161c3184d93837a015c0ef4d918e3a36363fb873690f321e4246847f1b1921e66c88d8d08e221e26c8c48708fa263a685cd911a160e5c6834d9187360e846884d8f96fe0e845bc4d8d90fe11d443b4d8b80aa17440ef4b8b877200f41e583c717160fb425c8b3c97172e4c1f68b8a9b13088c10d85bd0be5361e04e85349b0b19dc2dc868e9b0715842b686e30a5e11826c0c5610a12127c2b84d7f8046004c2e283d69afb1584249841d08c535ee0b181909ac3158c6b04d7995822afc27a4d779ade190a35bc6b90d6e167a20ac16d005d103e20a84dd081d35d61dd84c30b8a0f626b9c3bb087e172409583d89ae316942f64d6f8c0e181429a450d8a1a056a6b6c16502ce00ba6b5c7f50f5135a621184689abf14242b084951abe14742b74d678ac60f7c20e849108c535963578d6384660d0a6b0c3df08cd357e1ef8561092a118a6aec6b50dcd356e2b0849b0a8a15ba19fc6af0da10cf619f8533067935662dc85f29aaf163c2c28d558152029c3154d538c3a18842cf4d518c3e188c2cf4d4f82de064a6a6c64f0c92349a6a5c32102b535260b181929a8f2e445c7864b16dd351604780930a69350e0de83270459) (ReplayFast.packedGroup 6 0x180c048825b047527560858b6f000e2d5c11f8de30e861fbc3ad89d505162cec6d68b7e93ab371c5b742fb805a2de40038b5702162dbc19182fb170e0e645bf824b1bd11fa617985d31bb50bee191800716ae042c5b781b906662d9411f8de30e861fbc3ad8dcd000e2d5c0858b6f16ca08fc6f187430fde06e414487e916b9026e04d85348217071c4ea810b05f62dfa085c10b04d22d946f187430fde1d6c08582771b7a001c5ab81b904ea37aa4eac10b000e2d5c191833316ca2dfc1228dd31bc523ee2df86cc821723ec6e0800716ae27544eb816916fe09441228b8f16ca0cec6d78da1021600b45bc800716ae06e404880b3006201245c485b51b962cf659e874e9bdb099c1a88b649bd31c446f14dc191f60c8c0038b57037237a45b28dc116ba37b43f44dc19bd22d9447d8323000e2d5c0dc81ff171a16a41398dc1172137be2ff8dae9bdb1fbc3a18de291f70ab40e38b7f05f600b45bc8b870726042c47d832716ca37a66f187430fde1d3c6f442fb800e0bec5ab4deb9bc22cea6f4c02d1b962de26ecc5fb1bb1379e2fd8de08217042c5ae82711676094c5b2808702162d745bf826f1bcd378e0038b570372378a6f3c23d000e2d5c0dc8b87064e08ac3af87eb0e8e07342d78261171d042e1298b65047a00b45bc800716ae042c13a8b3b1bcb015c0dc8de503be15dc2be81cd0d0637826f2c1b90e9e1d443f787f10e861d740e685791bc1042e0038b57047a06e45c382f316fe042c3f787431bc707343c081cb0b5e2e4c6ba8b8e9b07137426f8d828eff1f6c3bf4de1810e08ba6ecc5d31bb1377e39687db0e9137762a184c89bb706e40ee4dcb84ce09a45ae8dd1170d37162df8b8b8aaa1b3259ec7ef0e8607423c8c54d0d99042e3a7875b02150d460038b57048a06e46a1822b1722021c13c8b3a85a315f40f1402d800e2d5c1688b8f005a09445bf402d800e2d5c6e582d1171e001c5ab82d3172616cc01683230372074c3a387eb0efa1e445b2833316fe2e1c361839706a11e463a187ef0eb60b445c7800716ae00b419181b91b3d1a0e6d3874285a300b416881691b890b460168683000e2d5c0dc85ff06761abc5bf8b6505a20b4c1228b3d172600e42d981d30e961edc3c88261000e2d5c5c985b30c5218b42e085b7084e2e245c58b8c9b8b27544eb8daf1b89375e3db87909b8b1a0c1308dc50c061a0c0038b570372099c136826b16ba2e4459d85d300ae18ac2d085c1171200f40e881df1b9336ac3a14dc5800e2d5c5b28dc5048a2dfa6e2cdc500622d9401683230d060d0c6e48dd38e861fbc3ad800716ae06e413b8dcd9b7a08b26e4c6831b9208545c64dc59b8a18b26e5c03905a22cf26e4c0070e0a2d5a6e2cdc513aa275c2aa8d449b8b1a0c6d080b29b5f10ec22485348faf0f84209466f887214d217ec5d10bd900b634181c7000e2d5c5bf802d05f709141288b65171e02443018dc8805b001c5ab82d3172616cc1688b3d00722dfc34181c70372074c3a187ef0e9e1d6c337802d059a0bb417d82fd170e2d740858b6501223724304826b17222cec2e983d980ae078a085c327045a08ac2be800903c500b60038b57037216cc01c81d30e921f6c39681c70202042c08c802d002e00944ea89d7096e12e45c483d90fae2d921ecc2531b9236542c3860b07b2111429a47d789722e240038b57037216cc01c81d30e8e1fac3eb8dc50b7617046d78b8c9b8b12e45c484b7005a005c0038b570b660f646e28427171e1b0c2fc861a8cdf0b4c5c982d1167a19bc5bf4dc984a608ea3f2c3e3005d19be337800716ae06e42d9803903a61d243ed87e51b9136e61dc84b907911a0e5b786831b722dbc341827f1b8f19545c84dc18bf63704116470b810e1c2a6e0c75f0fd61d1c0e64dad810e36b26dccb6516fe001c5ab823f1b721d0c3f7875b1b5a021c59d828b050e2e445c38d438bf6350a6d6c00716ae092c0dc822f0e1617ec1938dad17211a0e5b786830fde1d0c5bf8db9800e2d5c125878105a62e4a6bac5bf000e2d5c018803d00722e2459e83bb098637023c0c1b90b660732341cb5d16de071c0038b570e9e1d6c16882d3167a2dfc5c9824b0f0235d45b28db90d7e001c5ab81b90072072c3a487db0fca16cc341822f0b0219fa341c00716ae16cc0dc800903be15fc2e88683171a12e42db8b89009237126dccb6f0cc22e3a6bacd750c12180c6a34d7596fe001c5ab81b916de092c01c81cb0e8e1fac3be80910476096c5c786c31a8e0a0c5c3839506ad1e060038b5703722dbc1258b3d0072072c3a387eb0efa2d7419187e90f022d923f4c75b0e9e08b4115857d0012077a3c0c32306662e1c1ca834e8e231d1c3f5877d069d1c2e0dc823f04551c160dc85a903a51c0e0268d7486df1c443f44007800e07e45c6836f0cce2dba0b9c5fd0c5105c60b98171005d001e38182cf16ea2d743858b65037a0dbc381820f171a1744003875d0e0a1d440ee82f5170e364c59d8b6f051a372a003cb5d0e06083c5c685d10e162d940038dcd037a08b41158581001200340ef8da505811c0e3858b5d16ca06f40038b791b721c0c5ba82f103ba1d44382875d0ed22dfc19487e70b0208b2381c70b16ca06f45ae836f1b722de46e38b8705e607743a787030ef62dbc1cc800705ae1e046e94dc786de2de45b78dc71b72)) (q (ReplayFast.packedGroup 6 0x1ed428b47af8f62145a3d6c7b30a2d135e3d784d68e0f1eb426b40118e0e00426f5c5d103c306ec0f04de9826606162af81849bcf13fc2b5c5590ad50d462b2835085df159417743cb80760f2a6f1c1bd1bcd35ee2b38d7a9abb15946ae4d698ac635a21e8c3bb07a10f5e1dd83d68cf712cc33d410d896a04322bac5610ae915ce2b085728ae315842b8456f8ac215ba265c4af0995131e25784c6884b0efc21243d387760f4a1eac3bb07a9118e2b1846287d30ef41f4423b838a08ea232c56308c911862b1846088cf158c23344698ac611a2375c5650dd51b8e2b286e28dcf15943734b57800e2d5a166c1c70599065e2b381969a93159c6a441918ace06426a7c5671a9d064e2b38192832b159c0ca46e58aca1b92374c5650dd10fd628483f49b4307146d04d95838a36526adc5091ab506662b381988f83060c28a845283c713fc2ac814d0f82078a1a8c69906a113262a784af025613226eecb75023e04a46edc09f005d37662b183df09e9375625c8ad287eb15842a2849b0ae10f661ec83f49ba71514249844a9ba3157c09681849b9f1cd40a64dcd8d5a1aac2cf47978a4214cc368473f8fda1e5a090c73f02420e9a6e5c56105dd1dae3f5876a897b12b425e4dc78bfa2e226e0c1c105c91c3600887b70e19052e096814a8f13123467947258f121c923d0c7350e41053e3fb87a0828f053c267814683bb12bc0ee47dd8fbe1f726dec5510d9d049e25781268607107429a4301860213cc1814dad8d362d762b28b5c89931a2c2644d9d818603fa5c9c56117250dee2b286a90d360dec3724d9b895e36723bcc7f50ef135d625683c30975351e01f80b29727142c2b94b918c6e2e2216fc2df02fd2e360b48b7497131a5434c859e970f1b3436785fd0b7e18aa5bcc4af1b352dd62aa817e8f4b1f7c3d24b5d8d521b9259ec06b02991e463458790824f049c2644b3b896614d24eac6ab0d991fce035814889fb13f4245856a8f9312bc6ee47418f121d023b7c7ed0edd1f063de87358fda1cd23d4c5550d5e1b3239bc5650702064c29986e48e231c4439b47958d661ac42cf4787895e13223c2c5b70c51131625784c48edb06bc2b947698bfa074a3b0c12d0b011d76354875b8a8e1b323a9c6370c7a167a3a7c2c306791d1e2aa86ce8e670b0c1a047118fee1ee2090c7c10f0d0476090811d005d18c63fa87f28b03157c1ae816103090f663d487f50f290f363d487f50e650d462eb86e285f702ec07142ef8a8e15ca168c7370fee1e1215dc5610c61078e27f856a839f00f40e741dd8a960f34263410b80de1d3c3f78712801f001c5ab800f16de27546f1810b170e003c5b78b7f072a00b438841d38b6e18aa016c10b170e00b42c08b74801f042c5c3802d16ea16040168b7503a62e4c338800716ae16cc0dc81e316ca07745ae827304e20bbc5c88b3b010e08c43af87eb0ed61f24160800f05f6160a0eec1e316ca00b45ba81d3172619c40038b5702162e1c0dc82f5057a1db43ed87550ec20aec59d8279172217ec2e981dc8577021c02b82d10461078e0168b7503a62e4c338800716ae042c5c381b904d6099c1368b3b16ba2e4417a80570ba60af46d281e283a7001c5ab83d903a616842da85af17122e3c15d82550c06111c31542bb87b2074c0858b87005a2dd40038b5716ca0cb43a38b3b04e22d741a882f50ebe1fac15d435182162e1c0168b75065a0d4215dc57b03720aea3a3c10b0e8e001c5ab83d903a616a45c680b503fe0a623a3c3d903a615dc0858b87005a2dd40038b57037209b4139827916ca2d7459d832d05ea015c04381e30f9e08c21ecc10b170e00b45ba800716ae06e42be82ef16ba0bd41ec8b9104da09e45b28b3b065a015c0f187510fe21d741a8c35116fd0f660168b7502162e1c1ec8581864a2dfa1ecc00716ae06e41778b5d0afa00b45ba810b170e0bd42fd8b6504d62cec02b81e30ea21fc43b4858105790bbe13382731b7a2d920e9c10b170e00b45ba81d305de0bd45ae827317220bee2e781ff17190bbe0858b87005a2dd40038b5703720bbc5c8826d04e609e45b28b5d16760cb402b808704621d7c3f5875303b50bbe2bf810b170e00b45ba800716ae06e42e98b5d04ce09c45b28b3b065a021c118875f0fd60aee3b582bc83a7074c5c782ef05762e42177c10b170e00b45ba800716ae06e4136827304f22d945ae8b3b05de0bd402b875f0e12078a177c1b9065a091c6cf42bb83a6191c5c741d39aea042c5c3802d16ea001c5ab81b916fe074c1228b6504d6099c59d8b5d00ae0bd459e81e283a700b45ba800716ae042c5c383250372074c3a187ef0e9e1d6c1168ded16ca2d7413582f507b22cea0eec1e3001208c2085c00716ae06e40858b5d04de09ec144828716de2d945c88b3b047e379c3af87eb0e8e378a085cb7f02162d940038b57048a042c6a38b64821700b45ba800716ae09a41418b6f1722174c15d874f0fde1d0c4ea8de2805b001c5ab81b9005a2de40858de30e861fbc3a782fb16ba07745c38dad16ca0a041778b3a9b5b07745c382fb16ba042c6a3cde30e861fbc0038b571bb237946ea41dd85f62d740858de30e861fbc3ad874f005a2de40038b5703720bcc6e881dd03b62d942be8dce8217042c5b7800716ae27561258b7e85f7042c17d81c713aa2d9413f8d471b43) (q (ReplayFast.packedGroup 6 0x3104609865d187d395e2aa8e569d770b341744eb9824a131a72bc6a90aca3aec72b83bf16ba139475c85349d7b0fac2f94ebb9d5216642c686a91d7618ac3a34ebb8d5215443678b5d09ca15946d78eb9863a05d41d943cd8b820f3275bceb7196e31b411f8cde9d6f3adc120824b189d3ade62d8245194d3ad62a886210d9d041e175810705993ace07a84a69d6303ac07d84629d5f0c747274ead8d521d1a66cc443094d328e0108023171131566518c55048a3362755ceab1d5a31ec1278c669d5b092c1268d149d573154675825119b13aa618e8ea785660ec2420c83708ea2102752c31d07613a8e751832d064a32da751cd130652330272cc4f71cb13a86249856e836b06d46e54e9f828a039203dc07b00ee00ba74ec01900362e2274dc4551d3314442b54e978dce1ba434c87949d2b19046ae4e939aa21b3a211c423005d077628281dc9d23011402484c69d1f16dc10f44159d06065c0ca813d08293a365c486e8817f02fc061802e9d171e545c8c6e517221b9a0f1c48b03c53a26297844a9d0f05bc0ca4ddb814a376a6f0c19f1bc13a1672283c69b3f05ac6cf437586ea0652741c1391a913a060b1817e9cff06b41da47d18e2e1f4273ec45d094d39ee20c84549cf31abc1a04e778a5e1b9a730c12f1cc137fe09e8dfe88a311fc20c83dd08a11cde2a28e768327064c2b984df09c21cda0c9c5210a3e0e040c983810dc939de24e85749ceb16543154e7382ca109429a4e719c6a062a721c53f0786390a737c23b050a1acc3754e6d847e09341258cb89cd709141238ce09cd301346da47ab819203fa0f1c06b03c50f6629f841907b219643d54e678bb6176427a4e639cc6118a732c8b509fe26ba731c28d08c112f61e184bc9cc304b44664e5f86e6358a726c1691c9939663888898802b00540414e5589f21eaa725c097005d1d9e30187669c6b383c22b4de99caa155435486cf0b7e15940b483771aba0d0c5ae85fd038a13945c48911877e14d2486c5c70d1d240618e822291f31bbc48b48c386f20ec244cc5390ad5201648181b11009224e1d8829b01c9217e2798198900f0d9c0b087b91b1a37a2402c9031c8e244c379880506f6245a402c85f100a201c44c837f1cad217e4498e5f121a244442f88c311f2240429c848f02c20d9c2b587111ba12436449890d121e392c24785391c6a396272fc91706ee206440a8e5680fb01e403e802e9cbb17bc2f8859e9cb7079c10d4e5986f6206440a88f71cae0d641bb8de902c223fa72bce550d52155436785bf16ba371c3734e558d522e2a729c5bf1ca317f42cf4e4f855a0ec2726c6b5068138ae05d8e2b08a9392e0cf88c09187067c4614e4984720d0a710c0bb030537be0b08e2090bf06b442f490d835a217244ac41f0aa6112c0ba8dee9127225444984ff1219225627d84f71129391e48986f9122939163c9874c9c831b8c372863306b2390422b4e4389761e7421a4e418f4e1d040c34e2f9c5e060a71fc6b50dd538f61ef84609c7701241e94e3989e6056271bc0bb030d0316062802e819f0664065c0cb019e00ba3e0c3dd0f8138d6388856a9c6717246da4d8585c636141754e318f4a1efa717c4d508a538b61b381611bd138ae28a81829c5317f431547df8a061f7a713c05d0439389635786ce9c4713bc2344e2186d6374270fc04907a9387604680b2832713cc0c94e0787ba02ec703873f07f1386e28485729c3313540a64e178086020a34bc1690d5e1a5a70ac05901051f0605d87c09c271ad43724e118dca1b8c1ac863303121154707c7a50e7938366e685348d2f1b3c36685350b7e1804315467b888602ca1e6c5c50d95051e1e68146858f1a5c163867a846f08dc1a14e0b9a8a02ca704c33b0a6937e62dc8d590b231644347413b827637e2703c73b0f461f02702c03f016600740414e038a0a132222fcd6f08be1092700c3df08c51f4e2df8628827f04fc3e947ab878612f4217879d8f3a1eaa1ecc53f07860f6425e476d8a921db26ffc139005d37f62708d7a9bf70f0c6184df9858a04326fbc5c507a937d620e84609be7151c2ba4df18a9215d26f6c51508a537860b18b749b7f05a40bf4d9f827204326cbc6a90dcd35ce2a385090add1fde2dd83d48feb079418447f18a86140c2b747ef8d521b8a3f6c2c306011fae2a2856e88a318d422847e383b2075c6da47df8a8615ca3edc05f09e91f4e09d802e8f8f11c430987c5885e11440a787988f83156c3e047b784c636fa2acc0471ae513f62ac84fc839f16d40e7476d8ac21db23dac1bb1bc11b660de8d9e857f06e46cb41878abe061a0edc1bb03b506fe0df82be857b06fc15e42c1837e0b020efc1bb03bd08be0de822e845706f4115422d837a08b2118c1bd04610f1e1dc83c687930ee41e441cd83720732229c55b08a512ee25684ba8317157c0c541838abe060a0c4c55f031115762ae86d888af156c22b44518ab6114222ac55b08a907460dc81d0839706e40e540118fd60042395c7eb0e551ec63f887b08f671fc43f1478d8fe21e32394c7f10e511d163f887448f3b1f7c3ce47238fbe1c8a383c7ed0e0d1eb63fa87ac8f371fd43cd47af8fee1eba3c1c7830fa51e4e3c187928e371edc38d47178f6e1c5a3bac7db0ee91cb63ed872c8b071fbc2c147018fde1c022c1c7c50b051ec63e385828a2f) (ReplayFast.packedGroup 6 0xc9c1c88adf16220bfc1c740ab95262aac3e78aa31b1629c4144828b152e27b41ca80d9054900c6001822b053608d40ea803104ca08f40738aab13be02ac11e80891406379454385630ac208145958669052b336459140898ac6159c04440e78ac6159c3e780e71546276414a808913fd0a563e78de501162a0a073c5a9039a1d0c6d380e7138e274414a89bd1bca1c2c4e183270512274a14ac5610cd2003c22180ed1cf9039e2b1856701160a540738089811a022214ac5630ac2110c75940e78cd22a7c4fe8de51501022e2fe85630aca178c321403184b6000c1158235047a00c404587431b5600244ef80ab81e22932018c23d0ac6158404587431b5600244ef8b310cba198c5958b23080e12a2004c5630aca182413f8643050a17342eb80090cba28045288a8480132a0c52889fe800b158c2b28b011606197430486430bae2bf2001c22b046a000c12d80050012192c01889dc8013002432589dc811706e40e781cb039a1e0401c85a90b5e0a52004c0f5001100c62b185610c96194400484a9080e2c9a006c39507322b8a002c25b000a002632b864b163d001611e803503961d2c38b825b000a0fac058800901ae03b4037864b00a62802004c5630ac2129a002c0b10155000e11a822b0536075411e8265000a1d0c3a58dab1b4e375c38b8003001a16d401e80310116039c1f78009088602aa004ca9f15f217ec6f18d43045e27f458580091db20a1c54040e78ac6159c1e384270156039c06b80d901be27f404680d500a2018c76c8a8081cf01bc32b8009153e17ec11740ab8ac61584250408b80d2158c274856109b60fac2068443094e035c07c80ed00de014c4f24031847a003401e85b50c1e022c3288030811708f432b808b088602ac07342ab8ac6158422184a281cf158c2b38a9f13ae17ec6f1822f13fa0214767408b8ac615842b3865709422a7c4eb85fb1bc608bc4fe80850113039c7674031801a0fac1e483c7095a14fc2ab80310bf6378c116822f0012022c0448ed90cae10cc3cc87af065e0cac57889f7050e29ea018c9c71546101c16c400d855617ec54d4003800a012422385c11b860f540068651000500160e580050399000e2e08049088e0f542bc85fb1b861d0c3a48da70e5a08bc0018031025617da006c6510af217ec01a800d0d06072a006c03503961d243a5872d0e2e194400685799546100416cc657153d00361f584b7045e0034004806f01be04ac50e840114350aae54d8af51bc608bc6a189fb00122c2476c828714fd00c602484471b860f5425b800d138e1014551400d845e003408c40058b6616a42da857b0af216840188003000a00d401c82ab045e1d7c3b5861b15ea285c58c82d915b60ca4160461b888e0f542fb8703165a3b0c4f045f7937e101450e42ab953628245578447098639a214ac5f7164d08ae30d8253046a186c14a87431b4e08ac11e82ab10d621846f2886713f209e4588486784ee09d4501486190ce2182435ca9704ee2aaa433c23d010e08bc2fc82611d950aae14a87431b4e36ac11e82ab0bf6378c11780091db22186430827504de27a2430c9f904e229f230dc22b046a075411e8abd10c20994545861b0e8636ac6d3886715a20a241468a751bca27c2433c5fb1bc608bc4f88009050e3b6453a486184562af411a823d04b62b342d781cd0e8636ac140827b050627c453a8ad10fb3015c76c422b8a4e14941ac8d6304550d4e18e821c845708ac12983528d83015c0ed4353845608d411e8abb04b62b342d781cd0e861d246d5877f0d8229d43ec82f3156e218417a8ab305a60d4c56a48618aca159c1b4836706b60c7447047d98e5e076c2e9805715a20a144f846c184b62b342b185650ace09fc13e8ad113e2079436087d910c223a41b488c890c3158c2b2836b06ce24da3ecc565089e2b143ec836b06ce02ec51880f910cd1f661ac85650ace18d4468835b1da91b062b285670d821b5c46c46c18aca28c436087d9017621841b6886a8fb3158c2b2895906da246a360c0f90c922b12115c23503aa08f41538abb04ca2a2c193861b0e8636ac6d38d4315a208b4115857d0012021c0ef89f1051629d230dc1b909d213ac27684db039e072c3c08d7900722b54223870314190a560dc823d039e072c0e68035007216a42d985af052a09842fbc9dd14422cd458b84c31d890aae155823d0ac615845498261154e16bc2fb81cd0e9a1f64360861b084e19242538a9e94a3015c0ef429584c22c9a11ac1d5046a299c14a8a6d14a21f3c14d82648f9f175c2b185650bfa190a14ac7cf052a29461538a58852b18cc2b1856705360a54148808d00c63b5c06a47cf847a29543e7865514b11f3e13787cf0ba6294276cc5d303bd299e0ea8a67046a3b6453582610cce296276fc08d01a93b6630782a704c91f3e137827704ea294453689e71b261f3c6f1423583aa096c1298a6b14b208d476c825b14d6299c129865d14b13b7602b8edb8ba2077a76cc5630aca192c53685d70c853b5e0748a269dab3aa44704ed38f72226627b88989d973b2c5874ed18f061d62767c05901a93b36293851902fd3b2e598828915093b26341822e931f120c4c74ec788e211d44c8498f88f212244c74e0d8aa23832762c4050b76010c1eb4e4389f2390a761c0430b7610141ea4ec18c06170c12c862a9d7f)))) (q (q (ReplayFast.packedGroup 6 0x240c00685f70642089c0018009120600342b08567036e03e405485230529155e52f8af104962af2291c0090ac615844c182c592ee11bc4b74295858a2992113c0090a4e13a42b084ed0ace07040eb8523044e0c8416782db03ea08340db810d01d2027c0338830844f075c0ec80030012240c00687b7052a0c1416b85570f7e2aec54982431602370c113897c8f7f1f9c5458aaf1412093c5538dc30f7e2a6a3f3c2410492283456a8acd1b861efc56042958a461edc0eb80030a4e15942b3809110660a541c787e70276231214ac833000636840048903001a08b416b85250a321b4414a48338a461edc0eb81c11066002404887e7106320b401747e78ac213b42b384db0fce06dc03b815a8fcf03c40748836860b1494293834500060024481800d09d615942768567045a0c14183838e8f6f05e4291c1d900060024481800d0a4628c451c8241049e28b452486031b421edc1918831146a3b3416a82e1146608b4527827b05060a043388a29149a27943f38da50fb120c651e80090a32136c16d82dd140a131c52787bf897225f2116c5270a4a0d04116430580060024481800d0a4e14942b28567068a08b40f2838e845b13ac276830505b22af44648af0844f284c58384b915e9039e5328a9f048a2be2006c2ad001a00242b086f313050036156800d0012089c116826913f2039c07b8a3a845b089c001800912061efc073822d13d91efe2b2856312f615844748986845b15942b1897b0ac2261c157887501ce11ec4fb89fd049208ac500422780060024481800d0a4e14942b2851904ea09ac54b8af1068609144a68a5f06520d2c56c898d05ae1b32006c5270a4a0d64113826b0019089e0048565055a158c418897b0ac2261c2b388e1044e0a6c001851909b6218c48c891b10ea11ec11689fd046a024407087230f7e22644c08e91098e10fc059491b923203dc4f2491980120ab441885650ac625ec2b0898701ce23a623c80f701f62902431c009044e0ab441889ed01ce03dc5164831855a20c42b3800911b920c6156835900120dac418857b129520c61ac85270a4a0b641a1826d04d615841b689270ac6249431a8479149a280c59180bb01fa218a116c61b04d628b2113c3590a4e1494113800d86860032115c5630ac23362073c5630aca159c470897b017621d2006c35909d613b4156800c801308b4115822d0012039a3fac289044501ee0e381c506890026116800907221584276856709b603dc0db82351066056c10482e3038e01ea2fbca311472092c513422d91d20c841c885610ace1fd400488e90722149c29284e90a32136c054809f014a08b40bc80f101f203a441988370bee1b343c882d30d1236d41a2840d038a00bc48c891b10622b141d18af89237272c1d189d0923313a427584ed09b635e41d18af4837706ec6c5483187de20c241bc4e909da079c03348338a4e13b4164810c9063158c2b08833106211bc41b48e986420e442b08567042a084c0fd8207055e06dc5148a27138229140dd80350b52362c469cdc903a11f3e3e78340858b2b141258af880130e442b3856500120b1418c838e918b071411d8597005d210611f8a5c8feb06dc11642c58ace15941c88009071e13ac27681e5060e071c16280e7055e08ac03dc3910ac61584276856709b608d40db815b010212a43fa8879014601ec37f88408feb2be41d08aea80f70e442b084ed0ace136c11a81b700f6056a1cacb011576093452e4009872213ac276800915e2003616c88c50fe90026004800d072a28ea006c0090722231451d4009872215842b3800d118a0c840db80f70011232612782411191231618c82d8801b0e44275856109da159c26d800d01ee06dc11a814302b6231416c81fd0611231600684eb09da07f410b8309161a082450a8a5f05d60b8c01c8677059a16a408081d11bbe0452006c00d11891dae3b581d091932c3c6d08a96918b2bc455e839f15c921ae3a181d090cf37240ed4861846a056a3e7c26906891ebe0b08dd08f031ca438a476b8e2e1d2a399c58f0c5515e616e86cc852b15e42b28561130a1bcc4c640e7852a039a385c12302b51a0e02e8059052517de2b285610bee1bf437889b68c3702ec4f242d98aca159c16c861b015600c601888e08c370b642b28567118e24b42fdc36b123117e62fc822e8bef15942b0898913761bdc4da45798dda15942b086fb0af115ee29385250e6515e637c89868aaf146426d82d505ae1e1a1cccdc90fb100360068abb07262ada1cac39314690cbe338867e85b3159c16c82ff86ca0d8c1af88c485b315942b382d912460d7446842d98aca159c1ad836111b100260048abc852b0e841d18ab6846b15842b38123036d08b651c83a3146108ae51c83a11469039e57183a5157502ae1b6836911a5018e02a8ed880630d9c4a6400585e61cba001c1d5046a08ac0018031047a00d40e587431b56369c3a2876500c6096c002408b80aa0782004c3a315e1001600482a507460012004c0d900120a143308b3080130024501406380d20a6c0dc823d04ca02ac031808b0f9e087a045c5630aca15842b38b03150e01540ed81df05da15f41168323064e2c441c78391054a035c06f829480c7158c2b3808b011a018c06a80d705160a1c1528b03072a2c42045c5650ace022c5818a0301b21c2c15283230652) (q (ReplayFast.packedGroup 6 0xe0e18c81e50705299e08782d89443140c7488a2094cb028409f4433890e185c2194a5f9b220382268c55f09a1279634d86e289a3106405d847313ca060c26887ad8f5a1ce252ec4950add29662db85f290c70bac2df886294ab079c10f4a518186079c1578da10525293e34486870ea51a363468b788e1b1c343ab481b8b36165c1df881a949b162c2c985f294930c7415983b687a30f341e84a4583620eda51ec7a101c51eae00e81671bb90b9624b87aa820f041c1724a3b8b0e162435d4a018a9e132c6cd8a011c3d28d66d0828e946716342cc862a9453161434f4a279a5e33fc1258c869443140c3e48df705b128760bb853492bf162473a45118c0608ea21ac2251cba2872218c4310a2210d249ec95f06d60d9c49e495f92be0db448f4a1d844a086c2ee8d588fef10043fb4a1b82d21ad41a143e387c601e42084a178932109250ac2630c59284e2c385950d1d28360968e2093cf153c16e89e694131a6c37444db89b614d2502c5651b2a024429a86b3047528062df85c1099522861a588a093ff0f8c20940c5812202ca060c0c1018927f62a789e79b36279a4fdc6a90d9d27e604b829681a30344017437786ee35724fbc2251c4e020a09dc165027527c630c8432820b058c6a48195011a04124f6c0bb1c8127a670180e7081d1196232846907be12aa4e0c5650d6a361c1a1431f86ee05a435a83430352048c18f89c1075e09b471f49e79b62132a491c1c105c523666b68ddc83d707ac111435f86c20d7449142ff85fe0d7c46c49e5883202ec0c18e0f08a527862a486a90d9e2e2c30f86230d0e2e243a986e287070e0c3f644c78a92140c26349df871636b24eec5030991276662e88c31951275e6678d2f048a321a196c3890d6a0cb24e9cacb164a1944597432d82d2358a192c325198634141948d14864b0cb465c832519590cb619683271a05274601284b51ce515362b284af0a9a1aa46a249cb84e609bc37549c7826a04324e1ccdb18ae094467849c189be38e24dfccdb19ca12e45e3435f86ba0d7a4dec413081a16ec6da41258a46153c28381250b8a3a441ea498182ca071c166859b1ad92216243848308e222124b6c4ad0a7e1eb249bc2eb05c619dc1664927819a35a2092c12516f1246e1c38e8692330e1c6a748f98d520e3437248e9825605fa468c4971c0112f62a4850302561e1a09ec53f0979041609e8105005d0d7e1ad835f11a1232604b8e6e8987180c26140ab86c602aa462c4791d8d230e11f8e6a860b152418242c58b8a0b1222fc5451d41073e0dc81ce8847152446142d98a060b62004c1ab001106d628581b4832706940c943e788ce11941f3842283db0b0c0ec81d703d9026629a809908bd230e0d78d808f8b10643e247c7883215043e3486385d60b8c33b868e90c30eec2a784c78256131a420c84f0dfa20b241bccc919ea090469043b586fe0ed2291c54f0a4520ce1dd83bf1ba520c61df83bd09320324231482f87760ef4284849f00fe1032414c5450ae520961dd852290371aec29a480d8ac6128a402cd3b19e6192c69e47fd8b2e162c6aa47e78a661b3a3dfc2a911851ede299851f035a05fa19ac3350a6915ee2408e42894715541df84b10945155e1b58e368a47141c75c43958d5215941df84b10aaa058c29a437b8b3e0e5437c86ff0de6213c416859f0a46215c72b838106ee0d641bd881d108e208c40881330aae05840c24557891e120c40180a9107d148e3c886a910ad14662a784c6830b39640c244ed8aaa128a261c2550c55128e35781690a690e56425859e86670dfc72b41ed860207ac0f681710d6e0d02182c499035e15d216cc543098d0b1626183d6845b0e2470942278bae18142cf40098a922e4a001c22d00ee00341db8003001a08b403b81a9076d000e00182c5001214944028791044e2452162c22d00ee003404482ab046a0ec2155c2ab058a2a4c1258a54858b090442042ab957629641228a8a846b0dcc6d0422d863a01da113c5650ac223e4489415d802600740594089872a022412582511599022652c824f14d501de044807681cf01242e08dc28113003400180091206089c0738abb14b209141288a8b01122b32073c0030012240c11380e714ba09041278a55011229aa073c00d000600244818227049608fc1ca8a93011336841c1857a80ef148c00680030012240c11382d9046a0224073808100ee158c2b080a309460a54162887112da12044b440e789da136c430815c811315842b387be80ef003400180091206089c16c822d060a0ccc11a82c9038e148c293856109da159c28c84db00ee086c0f3882d005e01140ad81b702fd01de0e3822700060024481800d0ac615842b3803f011201dc0178825105220343fe861b08f602ec0db80e713e2279c04082ab1cd901de11380030012240c00685610ace01da182c00d00060024481822705b208d411682cb0592071c29185270a4a15842b3855706860c1404882390f6e00fc017807780ee1efe0db85f68f6f089410d85dd03ce167c01785b9008a0baa16cc5650ace0e3c16c8556846b00240528235045a071c164809f10610c162b28567105e20341b6881a846b148c113800d00e6396a116c523044e000c0048903001a0b8c182822d04f6086c11a80f10bed08d611380030012240c00682350bed148e11380030012) (ReplayFast.packedGroup 6 0xb0e44786ef1115075e16183710fda0cf413383ae81373654301809b047505c6112822303ae079c0b8492186c20d74490415782ae084c0ac4d03950214d204ac09502c60352092c12507a52a5e2c28a969893312467fcd4d1a3e19146904c499a4634a432d8d2c832303dc07581909187312473688c3194131266298c6f048631220b6c16d03212c0e01985a507e212e41e48b030bd90dd60d2837481331aa42aa81630ace068417784d909be138437180991af533c618e83b6820b04a40824cd986fa067c1d74ccf8eba151c35786cf0b7e2d746e38d5c995315240d08572979b1abc0b48bcc98af159c0b18dae979b36bc3e047e78aaa1f9a5a3cb890fdd2cc627384d91a95261e2d88b46930b2cc44c386ed130910ae2dd83d6878f10ac1f783c6977708f43154b47897236e46d986848da719c408186d2967b094415f4b359082212a1ccc39903a12c8e21380b28ec711a4252471b8e3600e401e8bcc8e372eec01d8c68822f040c08b45b38b6600e40e840bd810e378c05e871b0ec52c2e2d481d093630bc44d84afd949e1d72578c5011679121629d84851bcd0e061c08e5682d705ac0c84ae5884e12dc1e18e3b168d051e0a3813c95c7040c08a4adb87c2104256ac029003602ca555c027003202ca210c42108d127e64fc86f50dfe26da4fccb351305270647986ef11e126c66d58dbb011615fc0df4995835e1f7a082c179020926062d381bb12f70f1c3c6875092d32f7411f8bf492b31ad42b289c090bf026442f450793f208ea093c507024d2536305823a921b28fc52085349127159c0b18910910f15242b747c382c606523e0c5551c491be60a78d8d15b51a5e2a481b10ae51a360d08d488aaf035c436848d12d114e648682e6830b06140d48b3489fb1a6c320838b0dd1134e269836b06ba25ea269c94706ca2562266c6351299114e0a78d8d15f90f6639e8ad50f4a133422b435f96621bf462b407b8ad2060406b8143036e0614199807a85ff05a44c041ed86be0bfa09ec4f90279078e0e081ec83bb11d41ec41838aaa1a5a0a4c4770f8101ee0c2814915c6052403d80d70306077423d888683bb36343dc8de703ba26c20c1c161025a134a0a4c07b09fe04b40c281810ad2035c0db8453091e060c39d8d8d0e6a1ee46f3853d136221344cc806b0292043c1bf86410dce1ba4359868c830710740b0812d0f5e060c1ac80b503c5114e0b0812d08a6134e0c180bb0df226a2229cd8d0f72114c4ca89a90a7a13f2229cd8d0f7213fc23d84531bce14f44cc407b80f61be44b041e38c82061e71186e8830b1bcc45f8185163e1bcc2ab848f030e36343dc88991c0626ca0c2c6f3091e06042b480d7036e04b42ab8161133601ac26989b30a7222640c281e30f860d6418687251125134e5858b1e8917134c2ae4453891602ec229455780f614563798962817302dc05c41878a2a2aac0c345158aae26ac6f788b2830f05840c3818306d6145233cc67905cd155e05d81610aae060c28ac12d117d01ee59181a7035201ec267c6ff10e501ee0b485150d5e01ec59181a90aa62b942b284a31d6a1b3c30e8b890dc618cc2678af10dfe25da578c56515e12b9659181a919512a6e23d81891da5115605d8a9b08a9145659181a91959133e3728359017611ec57284cf099a384428a8e7088a70f74229418988f60622656c6ff167532a637f8b3498af262437b89ba97270e2471f4887891e221a59dc6f913112cd6379898a964702a45914b3193161bbc4c44b2d8df22232595c8bf0dde22f2593c6f3117d2c8e0c08569162e06da58fc6f90de626ea58cc6f313552c5e1b98eae936314f429c89b096232afc29a4189829e363405d8189030e13546f64b0f825a0622586c5c303aa18aa53fc04714fd1a3626f88610d1924462588910921b2434171486d8912123c4364923838e248a181c56306050346221843b08c1033606680d096171a2c2a9812b09962c2622386ca960f13bc0334b038f1a1f3257ec0bb15f90c2609f83088277047c09d4afd9c56135422b400f80d6003a57cc41d092238f257ac38917212bc620e863b15bd2bae073840a86370de418d8e4e88a71cf46c687a50f723a642294ae58dc61b94319835915aa061c28985150ad638c422a4ae3883a12443208e3c95bf167c35b8b3a95b702ec7174ad9830638ac289814f0f72379a0eec12b03b92b5639e8d8d0f4a1ee474d4a018d1604ac50086ca846f0abc6ce417182e208dc0174ad182d201ea55ec24717e92ade01a8ab38b5e0742364c5af03990b161a88a591ab21b22026c04d05892abe099836103110d7e1b2835e91b3029446c4aab816a359a553c1c7038a0cf21e6c3cd1b692a8e1c48d5c898b17042df84c495371e9c3a08182952f163c314494f891211e44a74a938b3218a2545c059005d2a1e21f8e3a950b36440714a5f94be061a541c69b07161b92474c54f11d12a066a28424942f127450b4a678782299a2fdc36d0bf51a363468b889383270429a49f395d22ad406e89f294ff095c0624a7d847a382a1c2c69b070a38fa3cfc6890d0e167a0f2c1e5043d10ce243879f086529762848a5c93831ad44e0834314f7183421240b981721c0253ac4e50dc51f2628187c894e314241ef849508191f961de87e494db1204072479f81c21c943cf4a6b8d5e0d0c6b282390c55))) (q (ReplayFast.packedGroup 6 0x1f460048845101620443b0873b0e7a1cd4391880308ee1f423f9c50310c11f8605d86a708fa115a3d2c1611419156e1bf8ea689a30dfc1d84451883205842ad8def0e721cf44b687a508a220d2245c12d09a1115e3a087f90e7a1e9431a836b0916115a1e2c46f07891f4609680bb18ad1f362b0854902d224423e3c56702de2442340c5431049160e2c186808f87166c2ce858b0b2e164c1bd47b38a56149427a435f86be26da2acc12d0ab11ec62a3856e8edf16941f8808a8e630f741e187c68e0f19cc514868e858b1aa416243cf8826103c1e787e48d2314d421b8e0a858f1a1c1634137826e24622d5c27904ee1f0a18bcdc90375075e18b81d685ef0f7431a80bb1c6a388215cc5010fe5053615c891705ee1bd4481814d08e70ab452242b98b56240c23982b88cdf142434b45ab855a16aa2eac4df0dc516ae17b81b1029a0eda2acc50100d6381a239c5590d520bdc2a384730eda06bc26f8737170e1fba239c2f708e6026665484d9013111ce42e88c108e616ac48244738baa242c05d82f70012225c09686a90ac2356c484841908e60a8c70884e50d36060c49088ff0beb058452f45d585ee151c2d58a5d120916ae17b8009112e04b42d588ff0ec21cec39a8af1061e277c47b45ab85ee206440a8389199d168e20384aa8b2b06b41db42f78b2a391c17b85598666240a17ccc89191e0ca4646414d829a156215cc6fb1229053618e890305720be42a3814d16ba1aa437386cf0bfa1a6440a88190f3e2e2a2cac9170de6244a2b5c06b147a2bc225dc1af1be10f1629d856a829b053417cc31d12060bde37f8912829b0c74481814d11820e3415cc6f5122d05362af81810ab20c64190831d1206151c1ac830d102a205c40c8813112e23dc7308595122e1aa41c488ff0ec21ce439d8d6b0e6a1dbc3c8890f095a13ec0a68b8b0d9e2bf433e86890fde2e2434885f50c3a0bdc17c870712120ae402a85d50a7e077c25d8751078a1ec22cac31d0dea240a2acc915063a1bec481454f8bfa1f4a17ec43f0fed01362ca804d0c1e1a02047c5bb1c3d013617e804d0486092411e8c23180e082c613808f0cb630922a5c145006601c2047c04701f610fc71980b30ab2153c047817e86df01243378e0a865f06f404380530e010bf60268243049216543078681180e082410581f3168a309c5f582e787e200dc30b8980811700ec6dc404d8b2a2f640268b4104121f42026c2e717e616545ec804d07d6022c60082e105ae2ecc5fa8bf100660514127810317de07cc5f380550f650b9e2ca8bd9040e1f42045c59517b2022c5f381f30fa1022e2d5859517b201341f5805501162ecc019814500e21c643c18bf5049e2fbc10582fd17f5045e08189b0811716ac2ca8bd9009a0fac16a8bf517e2093c1788bef04162fec2e882e71bd501362ca8bd90e622d043e8820b03e6081c5fd8be717e6168c2e8832f17ee172402783d7096e0134600811705aa2fd45f886c305e21a1404581279b561f8208bc04f0b9201341eb8db10a96049c5d9814506de22ba026c04f0b920f5c25b804d05ae2ecc5f88033028a040c08b89b10e4d0cbe3e8859517b2082c5fd81f317ce17443988b4100aa081c5f9803707e22fd41978c0105c20b5c5d98bf1028a040c3d9c07113621c4a197c3f10b461b0c58185ed17661f3416a87b3065e2fc2398c7310fa32fbc1278bf48e6316541048bd8824b100c092808286df10fc1b746eb80160452340cbd917ca09245ee467f84ee1fba2e6c04907aa366c6da45838b0616561288abc8b072ff41228c2886df0fcc5fc43278bda1f4403842e79da217b2118cc3d07e230c2042c08504621bac1208968856f0fac0414231810a2fbc5ec824b17e90216042823d1652011c2e180b3145a28ac114c62d0c5615543568d44810b08f402380b31652170c56a8aab010a04ac0be82d505c20b6c7348231045209045188a2f180630146a283290bfe18bc35783b70742252a114c3b9037a170c11e8c07146e28e460d8c17185a351433885b10bfe18bc35e86af1b9a0edc2e683a50cfe252c3f082290b05021611e80470166059c59485c316ea18bc042817f0a9e284a042cb29047a170c02380b302ce2dd431785fd0bfe17d42ca89fd1c660214118cc0b0482308a042c16716ea02340428025056e08c41208bb7182e0b3c61684b911120a741db897c84632e645da8c13182a300c01d84b9059e301c60282e70ebe08c41918347064e0d2c1668c0906f225fa173c7090e561f6408d8be9028a07dc5a142b782ce0adc1b78bb5182a16c436984b9068a301c173834d06960c744a4436f84822edc61686710b6200ec08184b902321cc41b7868096532ca46aa8bfd048230a26aac24f04862fd2594cbef1822092460346d3897200ec3694b09807e020a500c3dd08ee115a345c64b0cba2ca2163c6ab058d01d603a8dda89971554345812b09962c245004d4f867238220c3c6411cee061a1d3c1a51b950b461d382d10ec1315e0358af1074a038a04cc5550d52026462b86ce8c0f181c2124619878618646184d4b818e246a57ccaf9051a359a6a1c1b10fbd34f66a48d0589c232a2180c1c703860c023dac26104ba32022becdab1b4e364c2be87b496cb33141f88b648fdb0fc463e46eb97de301c1228bda86e30e3406986eb0a5e14cc23484f10331) (q (ReplayFast.packedGroup 6 0x14f6544853d13d60a2c2bbc655155114f606c8205138907361c98a891522092c0e581cd099a16bc55244d387262a24548824b0392134c132814c89a7134c51544cd895e00f426644d3895e039c26989c515422a641768a6f00ba0e4c5448a91049616a40e687490eea00fc0788179140e14f41f580830ad3050c18a453d87262a24548824b0b5207343a58dd705da29bc0e184b3096219440458aa9155a178c72944d395420e4c5448a91049612bc29e83f1099b039c54c4393855a2a441768a6f04de2a541c9852d0a560d0c2738271033227ac271852904e611a455484e51396133426986d711c1134e269836b1456113c05d8a9d01fa21d2266c4cd128d159e1f583f107e62a645438a9c8a7b00d40e5874b0e2e0bb45378651069e2aa414589ea869f014c06c806e862b0e9418a42ed895e15dc29e856704ea15a42d682f1151a12cc17684b5059a2a4419187490efe0d3a2b3c5690b5a0bc454684b305da12d41668a9106461d243bf8567069f2a241cf824b069d159e2b48567153200f44f58399155209dc29e45ad8ad21d0c6d5853d0e5e076c2e9805715520a344f545678e9a1e0c3a58717095e01242fd8a9d0b5a2a84762842b138a0fac01a80550366159a2fdc049095e0bf421f8aa107a617441f585ec8b5b12bc073865b154915a62b484af0aed14f6257853d0aef16d42d78a9901ce2a9229ec53d0ea21d142b4c1d10072159e503854382f228aa29eca9505e612bc29e8dbb0e86150c6f581e1154215dc0e8803d006a2a6476289c48a8712bc000805503a22c2c4e285b515423b1454c453d952a0bcc3978a9505e615fc29e8a8d037e002c0ed453d952a0bcc0e381db00ae01544f589c50a7700fc25884b5011a2a2a29bc4a510f22a72291c4ff14d2092452944ff84a2091455244f9942205144e744db941605144e444a389b2136a08bc1170e2511ee27c8d7488df1bd437d89ba86bf0d7c4c2445388a6121c241887a88a721dc247899086bf0d7c37b86f113690af63a88da305790cde3a2803503950cd619b833488a3114467d865919f91146323864d19f110ce1f88b8e87b30fc41e443c78076261a1e2c6b515e90ebe01b898083bb0f740ee41a5807a06921d3c5b10da50e162d683c6804f00a4013438184b21d9a045c5b101150dd64188136813b027453d4371906604da0f8c30103e10c7e150843283c70c640f141dd89f20772013c0270f5508de29f8e5480e701cc11b42f78a862882177c3650bf5075e09589e6836b08740aa821e8367051403841a58b6a3a140e741a3894a20a425441939d7e064c32586511879064e6088645181d062632083708303006c0148b228297137c3f740c5847a031209bc14b015204da0a5c7c3029604dc0c4818110ad06260d9882f1076142c41f83bb0b2e162c177884f0d02189c3098dfb108d06060d9850b0dda372c427414b907e064c41181370302212c0a581ad0311052e40581931046052c0c4c84100ee128a0a5c84509fe0f143de87350f761e6c237853b083204dc0c988231a9620441588373075e0c340a5810f171a029c42789f11031060641f83bb0b2e162c2b084a3014e06bc211884f0fe62064317883b0c32211a09bc1371006064c411884502d206040c480b501760dd440841898326208c0c08373026e1f3435a8857036205a40eb881d0052008c0c48d3d01a906261ba881106da2e720c0c1370ac2064c41184a30f9a1ad442b884f0de220b209bc19310460604408816f026e02d41c3891b033213cc0c4884f033e20b411686f110ad06260c98823030220442b384a2826f06044088567026e21140c98823034a202c425880308f6062435d83871ab9062631985670946213c29e8de70f72053c73d883f0aa61f1c35a86ba830304dc4228193104600a4011818101aa200c405884b034618cc0c08189036e186c2518840834704b405d847b07b22b620c4c8031016062442b80bb0346280c25186ef109d068e401880b0312068a0d2c4a3109d06260b4847b0aca1ad46f48911109e14dc2a98de7107e1eec20c879b13e20cb440c41379006064c4118845077604dc40880bb0012212c23d8523108e22643dc8d8d08a606240d2881d06da2abc42b831f105906963198385034718d442b41378326208c2b4884b034604da0c9c5970b3616742c9858b06f62114346819305ee20441c088570c6a165c2c98643036a0e9c0d28509149a20ec3ef88470776006c0118c33187e0f0c1f8883f169a1cdc04142f783261a3442281610aaa15a442581b10fe606d42ba8e1b101611ac41d812d0666215c353845105ee20fc39b88028d771bbc42b41938f86002434681b1108a006c014802310161cc41fa883b0d76064c40887371006020c06a806b01762cda35dc8450d1a06c439883f5107611d42a485610646165c2cd84b10b26215c32186bb103618d4449815f102204b461c82f7093a200a398c68d0fe6211c0d88549109e21142cb858b107e189c30983bb1c36293441d87310786193469c4815863a2912409ccb5194a092c6264473863a11ca3fec5491c351a363e1882d0d1a20bc401884508fa0a8c2848ca910220d740b087f78176297a2b4c5690f851a3634687c28fa30c3c578468d8d1a20b437a88568d1b20ec416868d0fa2152435487fd0d9d1f4637d884e8d1b1f441c68d050d19) (ReplayFast.packedGroup 6 0x14bc36f846886b72484466835b11ad13fe3248657182113de272885e89a718fc23244b18f3e37345c543f78a021cfc39a8e1907ed120624080dd01be2cda240cb4301b62e6221ec209087a363c105841287d3161439943af826e3a2c32143ad9cca13dc27d88b8874f1ac435987531d190e162f083e886af3a8c68043278a3e15ca18ac5c31d1d0c4e13288c302990c46406813684b3096432586631641096659786571639078602b870c8367287c59984b91629049e12c814c822f071425984b10c06170c2cf40198a5629d2000c5431522045c544801914a614b429584af140e049c000839f069a0d2454782cf05ba0d1455686c3154a098c07388fd09722a62000c1270002281c548811715120064529852d0a5612bc0ea8903049e0d2c55280e7153206cc16782dd068a2ab425c894883672a4409380010032294c0ea89030696281c296852b09ce136454781b3154208444e2815b028a0784188889c83672a3c257811715122a44000801914a60754481824f154a039c09386bd09c613642f481b30626102c2218a148627045c544801914a6070429d89eb03ee29bc76e87550eea1d443c684af152200040ea8903049e2a940738a9906260fb454e80f5088615a47024313895e045c5448a910002006452981d51206093c55280e71532049c1a58a070a5a14ac4a2808b06230d1416b8aac836717a45478a070032294c27384d9138a056c0d98145075e2292093c0011522045c544801914a6049c552824f06222a3c1cf81d512050c465038127154a045c5448a91049e006452982cf151a0b74556814d00320c9c5294127940e006452984af01ce2a6409382cf05ba2a341d38aac824f006452980011522045c54484e509ce2a3c1cf812705ae2a3418881f714de0c1c17889288623281c0008a91022e2a24547839f09ce13644e2815b028a22a2093ca91022e2a24547839f095e039c54c8001140e139c26c8aad062612e42d888a7024e056a000ca070032294c29584af09ce146c26c831d00020b5c556831106260c5454c84b90b62049c0ad86cd116d049e00c8a53038214ec10881f713d62a845378edd024e1a1218ac01914a6045c54484af0fc6039c21f8aa50cc62a72189ca8f022e2a2400c8a53038214ac257851b028a2714515853b01e227ac1898a991b1e039c20186d1153a03744464313955a00645298a91022e2a241898aa5049e0a92189c1171512006452981c1028a271429d89eb145603c425784b91112037454e814304c6110c70283eb078d0c4655681e18d7e2a42000ca07151a000418e8a8f0722006452981c1028a271429d81f7042227ac5378aa105e206fe76e87550eea0c4a000ca07151a040c18e8a8f07220c5453782f106221dc43b98dab1b761ca40df8ae30afe00040f04315951a281c18e8a8f022e2a2400c8a5303ee27140198ae30e1e1ddc18a4327895e0e9c54c80b10fc50a960ea814c839b139c26c870a836712bc27184d90822104c21f87e2822f07344e2801914a60a941708a07006607cc103820b14de2a3c55080550ba2045c54c83f103661c4c6d581e105e20b5c546411780aa006452982e1140e00cc2578d8f07d60b5c0d9811715190a960e6801914a612bc27184d9155a0a940f98207041629bc5478aa10b4a0c9c3f18d8f087e104a193caa10ba2271402a801914a62a641f885ed0f9636ac0f082f105aa2a32152c01914a60a941038a8e854b07344e28a070066006452984af028a07cc1058a6f154201542e885a516062a646c783eb064d073600c820914a5006600c8aa10a7a0d5a0e4c3cb0902022a00cc019039a086454741a58e96375c1e54019834a006454481cd042a2a3a0d2c9c515420ebc55081a50c9a2aa20d2caa1034a035c4e2803509fe1d2c38b8019151207240e68a8f0a5a139c15289eb00a601c45158143075a06dc13b8198854b006454489c5006a13fc3a18dab09a506964e2803509fe1d2c38b8019151206941d789c4834b01bc029805513d609c45374019834a2a7400c8657155100660d28a9d003219a45504019938a069454e80df006a13fc3a58717095e175c15285ad03860064537805500de0fac1f7842b15310a964e281a5153a00d427f874b1bae0a9425784e309b22a941c28a990b7601241eb80b1137906964e281a507d60ebc29b861b1542175c52c4537938a06941d78537154106964e2803509fe1d2c38b834f13d6072407681a51cfa15da0d2c2a5047a06920e4c9c50a7a072455083578cce2a220e4ca8903920d5a29bc61915510d5e01a84ff0e8636ac1ab85fb15510d5e01a84ff0e961c5c1a789eb0ace375c3a4877f054a08f422e828b14de015403780d7145605e450383570a6e0696213843f034a2a621abc2a5047a12cc25785f108022a640458aad0d1e1af454883a306ad186e3308aa483930fac30c8aa90bae296415281c904c9186601a84ff0e8636ac2fdc1cd151e018c1018a6e8acf146c26c856e8a7b0a9c15244ff854a08f40e544d384f209c4554806314dd13362eb85ac81fb146c26c80fc875f12bc2b342ed87e20eba07ec57301fa15ba152c2ed099a0a940e68a8f042a084c0fd8aa1138a29bc1c9c31716150bb60a684ff15210a965448a91049605320e6c2ed14de2a441c98a89073e092c26981cd0e8a1d9429e82a48b5b12cc25885b71ca1))))) (q (q (q (ReplayFast.packedGroup 6 0x34522f9c179103115f66368247196d12a664c8b5b01b62e82250caf7114e30921ceccb5048e31aa189c247191508ce14183a68313062444c84a10466155436786ab0d963ab4670839d0af908ce250831319c208cc254863d06fe190431b83af0b7a15f632c8cde895312841898ab919c22aec32c8cdf0bae16f410781f9042217cc66a83b1076e323c5b583eb05060a340d4805519422e940ba817b02f235dc5e38af9028a152c409857d0e25128648a831399c208cc4fc86590cbe3ab466f8cdd166a175c18985bd0f2a190425080a70152053440d86ff1019128655c8abb094e154c4858c068627338432c8cdf13f23ab459a865f19ba08cc189864105060e9c2f884a1015212a2302c0db174908ce0e081c50625062644c81890d963ab42aa86cf0d5608cc1ce891a89a30a3475743b585c21eda1cec5c7038218142eb8211044e190c6ac83bb14e20dea119c5550f820c4c2fd86cf0c0a0a0c75686cb1d520c4c14289f91236175c3218d5f1ab1062611980a9073a06241da80b109a205320c4c39d016205340c4837f0762053418e8189854206221cec0b1015205341ce881509a30a7c1508872873b0a84161423384660e7444c43b583620ed21cec91b0aca175c1ce81c10b7a083c2f984d10a921ff452e81370f2a18dc39f84b31221134626886611a120e9459d8982873b175c18981c50c1224841ce82830c820ebc2f8876d094a21e43308d208edb02443b680a709be08b411d492186fe3a921cec0910c12071459a86610cd634841af80a7047619041e285f109410d7e32084a684672264119814d073a0d7c40a82a1053e246c43985d70b7a108c2f9435f829a0d7c150891b0dae0b0a1cec3130c120a0c1428eab073a248440a82a1123621cc2eb83050c8524861af8e7f124108ce11981d504c908ce053860905060a1411989210ac21524330866b12362bfc69085d70c86297422c85f3185228ec453492186be0b0c330891b07622eb410c80d91705246e33089198cce349a48bcdff1af506666ff8198922b0c4c1418ea4922705ec4884189831221ca488ca81114d1fd63fa83b0921f1bbc4d248b191622dfc06e8b38906b20d45cd42f78fbe05e417b4817902e0892485c047016205d4348490985ba3352483c2d719a11dd63ba84dd08bd241606a80611b6d1cde0d787369207029c0a648ff863a165247ec38b1411075e0eb87e291ef137423442c385862232030c06101a923be0c681b68e231c4424248e1960a2bcc25c8a10906b03645a24189831222320f7c1ef1069235e1268d2691ab0fac25248cd850234522e7c5cf0ba6326a465c0b1029923261cc8c9c918b09f464e48c38c8a337a460c3eb07a922de3288d2690ef21dc66e8ce10c92338a458c0df01b22eaa453c17b02ea14d2452c1c50d6e253244cc87719c2225e3238ce29127051457148778cc21954696486197a605e4614485f99aa05146038179178d21762da803d00aa0fbc4bd8ed8908b0a241d748418f221f8a3b7c5b31c8a1dba241c48f090520d609d802e891315f43a181ce8907120c24488769067170470f4831847a02ca417c54713f520a6462899308fe2672412c47f1101207601f8e0a8f5b05843d6481b903615644d0481b8c2a184c4834819809a30a240bc03f13ed204e30a86171161203630a861712e11cbe31a872e879f187c6a88e5d15b501f672e849b00fa0f3a3b9c5b503a10f9e34283e68d3f177c34f43d98b4e0f62382c281119110d601a870485fb012417e41718ee605c2114c7730869028605082288fab0fac57244578d4e115a3e6c6f5117d1f2e37a89aa8f8f1bd444747bd917a0c3c49f470b877a0efc38543a7874e2e423ddc3611285003e246800e898b12bc26287d48f73118c09b47ab8386071414747a38d3a18a205fc137017d1dde30787e68eeb124c6fa47738386070410d47718df6223237ec29f054621720cbc5510d523ad436786cd0c3a293c5a341898dfa222a069c5c1081d032e1c680d31d0604dc06540d3871a062406984f3032d1d9e37d89b48ecb1fbc30f8b888eab03e42064753886e110429a474d8e9a306a340c2650d011d361d28c068e7f190409b87528e670a9c0a647319936196464e4475929e25444a7847512ad11de23b89728af3087c2bc82228e5f11c473d4725845a137c3f545598c2e053228ec52f0a62397a280c65d1869119623284a687f3147429786cc81c71234280806b01761564326848d07ba28043d187a70e7e1c941fc866701c51c3e684824d18c11c3637989b28e1711a409b46c38a9206842ba4335813a0cd216cc2d9087e1fc235dc8130d86091435d46c38d8631aa34fc6e10ce719cc34f46f789ba137c2f346f18d5e0d1236bc1ad0da7083c1db46c39026090462c46bb996a08fc66e468f8d1a1a3c122824b17dd1a3e5ed824117b11a365ee8bf5047e301a342c3bd077e118409b4681829a186e461861b0d0209041278c508d0331741248c448c37230c736825113b118661648da88bf702442f0cda1129a1b3a1b4c93d119623541b488ee8b63024411d447b8a7e11ea2d6c03d082b16d41cc40cb819610522d2c47f078610c22c8c5470946372a11bc419046d161661e8c3107da30da2bbc5850b2115a6119814c8a8718f434c8b928297052c6e5453d8ffa129217fc2e3126e05fc00f82fe8a6f) (q (ReplayFast.packedGroup 6 0x23c354802b0bc606242fe85650386079c3208289026e0ebc3108152811f023c4fc4095862a376a047c02b1cfe023c2ca8201075203fa047c0f919e100ae0c6802b0ecd02060c4806181520a9a015c061010209e40c480610056020404782610d5215942fe8095042e03cc01f854d04ee1b9426f84f309ca13bc20585550d9a382c2df843b1b5e328c453817702ae020a04ac18900c200ac0c68081011e098413686a90bfa02542a686410c7a09dc1be82550dca137c2778945082608842aa86cd0b7e0b4c714833d02d611d43328356812b0abc040408f81f6110c1af40818056018431e80810056159435481890c4a053403085fd06fa18840c78641026e071411940818636062403085fd00561aa41be85650c82020410f808f051a023402c86e51d9e155404a84f6811f062410f80d506a60634015828f011e095206ac25b0521023e1c68377036a06da040c0610056190418d81890bfa0634354837d06a615942db8769047a096c040828d011a1b9427984e5194603544898d4881030a3c1c6808f04aa181404081b706ef30942588c06811f023c43c8c991a2e31ac5d5848919690c6e1a9837700c20c6c0c4437d83822c342a886cd0f861e7a1a9c189088600ac030835f031201842fe8443161a03d410f831b814e1da218ac55502ca14d212ac4cf1115063e4a1843b114e1a320c6c02b06fe3aba015c02b13f21344030402b91f606340c485c3005601841318e2908860dda0c6c9f911f60d4c015c18d11f6246c4fc818900c217f42db85d704320c6c3218a590762020403c840907fa101c1be825508c614a41fc869f0055063647d80610312063418a85fd0bae190c52c8d671c52098c4fc821b031e19cc46882e50a3a0ea451a418f831e096c14743bd9a3e2dfc1f88d1686ef0ddc335866519bd0dde66e86671a3d0b164c7882882d7109c22384431a2e2dfc42e84a8827304e40b54255877a0efc3dc40618312018430182c504aa116c1bb85070a1f0c742ad450786fe141a22dc2c500c2251c14082c5031201843b3870b038a1fbc3b286950d32354c22d4255858a0624030860304aa226403082c504d2251a22dcda10c06116a258c0dd17350b160c482c500c1116e31583518b7e1ea200ac01d00290b166d08b1713f10a460488d468283098c046867a80c3018422d80d181a2338c3268cde80c30184108814080c3116c162829100c2116c16287670d5215542bc42c580c2116c0c6c90113f1034632a86671a51018622d814100c21b5c0a0845b00c206340c482930ece1aa410783511b1203b4068418d8282116c4fc80610da60a4a068c7ef0d2a13bc26f86a903821a142068d5310810186030845b052206240a08263008e018422d82930ece02343f7854d0166155426f84ef08861034162406188b60504149820f13f20ec41db818d123619cc0c485c30382011c131808d029a02cc0d481750996110c30e8685096217642f785db0a1e034403087b305422aec55c8dae8da703a4369445b855e06240a0825f0382011c3c8808d0166110c342845a8f2306240a0804704be0704385845b855a00344fc87670032065c35482df8aaa382a153c0a70c5905060a082a7052603a4053868d0299054e2aa89d11bb505060a082a70522054a0c7c9270435054e0a080190aca0a9c0c482930ece02346cb86a90fde13bc0a9861d0c4236bc0688ca3031e03520a9c1410ece1aa46cb82a70526116c2aa86cd02a605d46138c2b0ca2301a0a9c21f043a0b7c0da815285bf23bc16f445b82821d9c3f786991b2e0a9c149818914b2116c04088ef127d116e0c481410ece1aa41538293003215943c884a708b6229c49fcc2b0caa301a3c8c7ef0d32296427784df0d5210343c880e685230dfc1484673927e222a0a0c2a70312246c0a08625088605344a486ba828327e418e891b13f20a9c148837d0526023418d8189043608741db803f0d0616dc2d181a9016603542aa86850106187c2f784091c7a14a429786cd0ce600ae6ec8141005612c24a4c6530cd6338a153c2af055a0a9c13a88fb128f365c3b348fb855a27e20adc4e702b521761768d1e903b110c212c465084a155440ac52f11f51096315860108c90a9e15689f90ece1fbc27784df0d5200642b282a7031215342128443094e12ac2aa8815103a1042212c0190aca0a9c0c486a90fde137c277869908ce15344a2840b0aaa21746a288a70c0210ec212485d83120a9c2a687ef09e6137c35480190aca155436685bf128e109c30e80af1b5e328c0bb8157010630ac5f58bdd184a2d1442e8c22928f21e46124945842e103452c454d81ce111c024854d0165250e52d8ab9047e000249fc6f3111d1d963118764927b0dfc373492787521f6a458ccdb07e2337a302c8b10c0a2daa490c4f3160d20d65d68243174518163028cdc8fb720d4603405b80b61f6a2efcd6f0bbe1b6c321491b963e26dc37689b489f313e457049158c8e34a240dc64d0cb234b20c4c189055a206a488ccaf1a12091c630490b965a222a44cc26d01220ddc11d481b93f23ab43b3ccad0ece260a229c48d08a520561538ad515560f7c2f785f113f20e9c320879504ea249c37184211d3a02ca0a9c15302fd1ede3db8d1907e62df23dbc3ed07de2e022bec57d1a4d1db65a98b83048e2d821cec39d1a41197e6598c67048e) (ReplayFast.packedGroup 6 0x8fe000855b048208fc52d455b9572091452b4557992a2dec6878d1305ce34522a6c9b50696256a28ec54d0a3a33e22a6c241049e332a28ec249194d05f60be8a1c8a2b3484635824d19b9144e0a2876b00e108a61148c2917ba0934603450f8c12115a184c6a30d4e257200dc01b061107be00d81ee819b006c066450780363a5a27bc01b114913be00d89168333006c0cc43cf80360f3a03ec01b00f9065e00d819689d7006c3b240cf8036033a1d3c01b074d030600d80c082e3006c0b84075803601d21e2c01b0789135e00d8dda89a3006c52744cf80362b7a258c01b11b1041600d8104895b006c4f0413f803604fa113c01b044d078e00d81e28953006c70644a780363972242c01b1b99047600d811c8907006c5c4447f80361e520f8c01b03e111d600d8d6c88e3006c35b446d8036354a22dc01b1aa1115e00d859e805f006c01744538f36169221ec58d152510963e083a8882f105c64182451995105e1288249189d0ff61fe8c6d11ae337a1fec3fd0496094467c43fd9906093c62d43dd98e6321c1278c5e87b721b42ab8870877713942758dae875b2afc6ea8a0a874b228445d43758c2a0dd21cac03902350df630b861512610dee30b861512a90dd630b88e486e322141b8847908fa22021b8c88510fe123c4ce435f8d2e06c447b845286a71ad4568415781d603ec0ab432d8ff6123c40f4311836237ca144c12d161e0c0439d83a51b9d06062a481a11d0104de196814c8167147c744402980360714725401b8036165c2cd859d0b26162c3f9837a803700a437d801b109d00a601487c30036165c2c5882d107e02c43148370805320b43e1837501620602011c54714b9006e01485930b3a166c2c5859706f604dc2a38a5d0036008c1828009010620fc249883b1006003c4054029826e006c2cb859b0b3a00a42c9858b084e0dec1828289105a02c405942898b2616742cd858b0b2e0dec09b854714ba002400d8023060a020c18883bb0dea20ec40188231016211c42b847f078601ac1ca8b7d10220e841448760867b107c34e844a86370e2472642b5887e0f8a13dc29b04f60aa2159c2b319e633e43248cfa85670acc32d864f19f90ace1a98cf48553201432b86631a8109ee32886691a7d099632a86611a8108a6114824b04a23042114cbdb049e2f9210dc70f19a902c605882b511fd02fe06480be83ab0c6c241882510f502c61fe82a9063a1efc28783bd149206a41bb812d07ba132c1d6855f0ce615541af831d067a0acc75481d50162115c1ac81070d0e1a2410d861f04ca26dc4ad884b135e267c6f786930d4e10f411487e1095a14fc3a084d703d2269c1ec83db043a105c2d18e6284cb1bcc1be421b87ba0c742aa835f03aa041c34382b308ae3aa40d486cf04ca02b4356817904f60a04141893704360874385801f0849115e0bc892288a7151c6f98e1b09490cf619e8938887b3734749410793aa041a180ca85161d07be18081ee861302b453241ef83de0c22212ce5d01050f761fe83dc881302ec39743fd83622922008c113022200421eec50f12350aa618e82a919b10f662af87ad0f5d0efe32d8cde80f301e44ff435f863a0d7a1bec37d12c50ef61b188ea86fb22fc4d2837d12810ea628a895a86fb201c24243338666256a1bbcb2711710db61f083e509490d9648789a286c71bcc479435f86e63a9a1abc1c71b810cce199896086a7191467b433d8de62502199c6ef12c5038623880e0863f08f437e41258086049212ac46d04a90c6e06b8452828303b40a04315896a0c5217fc44710650bee6df82fe8143028c05042ef887a1f8a16fc6b91c910b4625c8c0a81c30a8405d841901c20c7c38e85130df10a9e1ae82d084ab0f0c29f8254851b0e2474a428b8066224a144c3f70e750a1e3e688a884ab0f743e242338e4208060358a6c83db22f437688be83872624376898a806307b401841b5911e1bb444640218f4a36440c740138026008c584401396120054009802100b2245a0c7c47d05f506362a08161091502ae0a28b42806302ac018892c8317237c1b6892a8313058422b818a81570bbc05588c6830f0d8c1b288ce82d72d0c60583f1181d055e2a481a11bfa15c2040c7b7077900ae0158081050e0a2c0a9802b01020a1c757409582d20d0a040c081012a00ac139826f02a7251c4fc4095855a020604a80810ecd03460bc893681030254015808104020ec41bf891a8103025404081891216246c302837f0886061c25340958056054c0f480810386062404a89f90aca1aa401f80d10e1600643f787650d2a354c16f40d193f21aa42fe8dc502ad02560158153040202541d8828901a1054e040802b038606240a989f904aa181422184a70c821c2c3b2842482a702540408189066619cc302831d088608943fa82630849025604a802b040a07fc04081c30312054c38589f904aa1d9c30287651039054e04a802b031216dc2fe815713f10256015820303fe0ec4144837f005607fc38582050312177404081c3123619cc3028443084a119430f879f07f102061578080811f00dc1ec40818102054c015808f04060342047c1890056023c0a987ef0bca070c38586951aa61d9435489e51b2e00642b281e7071205ac3158601012905ae2e185bf020d054e0a9876700560a2473f41578bc6070c320884482a7))) (q (ReplayFast.packedGroup 6 0xd3c34c8a7f01220d5c07680f50d2207e4208407589c6136408c800b06be138c26c80750822102c0bc80f514fe021203ac35f0382138c26c8211099a07e42068ec102820a4a005c52d0a56138c27384d900160b5c16e81e10a4a1044286853100ea082c0008345156a2ac426d8329114514c629284d909c610440f0820b1571149629282630016149410485c706be070427184e5042207dc31485e7022e14ec1494525854a082403a869883c3002c16b829b0a4a01d400081e10d2a0a920f0c1c10a7606f41318241042207dc5088af315f62b5c4fa8a7900760ee4081808703c23b72292c07509b2138c2068411053607041528699099a05040fc829287d314b428d817e80170d3c005807500022b4c1f48b04869f138c26c811984160824208400b87d60d3c1d68a0b157e022c01d878b0f1e36ac3968a0b02360464005810315620b3c55a84db042207dc5638edb14e50d3e03a8001069e0fa4579434f87d61494508808b00761e4c38c834f06ae03e451b434f80ea011c1af83eb054a1a6433585c30c5227d41a7829303ee273a292c07500020fa612082a480eb0d7c0e0852d096a138c28d84d914fe05fc03a875486bf232c1ab849b038214ac023844306be084410781f904161a64048869105021d1c1d8876686bf0d5c22180471196070425a84e309b21044104869901220f8c017435789c61364206821108150b1e36b8a36846b1aec3328eb6801b0c7405882350b2e1554006835707d21b3424285c30aaa1ea41bc8106846b003405885970aaa0fa436683b30a5614940bc85e105d5003605885bf058e1554363800d076e16541d88a45033e05d411a815d0c522eec1fc835f1dbe19ac2b18047047e14d21afc3f908ca1c1401582b185621a745628241153d0ac600082411585003600683ab1d5d003616385550afa05fc298852d001a0ecc11a85bf016218a436382b114fa09d4023835f08ca1c1437e457d801a0b1c1d982350b7e02c431486c70aaa01140bb82e10e0615f4300869d0b22128c271802b0002091438e80f301f63ac420682c514c51c76335870508ca298a2bec57d01610b1e2cb80b083e30b1c0f8470f972a2e041248b668e1728fc521864f14951c1623583711ac2075237ecbf9184a09145f046f397c230dc1288c248ddf188c29a469189ce138c25a86908d4f137427080668cbf1a9c32f439d873a1bbc124825118991bbe664824519011bb65a7824916b11b5e1228a24864f1ba437384df064d1b4e6668d2d048a321235cc10503010fe62cb860107f215f62df8bba882f105c2be45938c06170c2c946b78a8e128c3d840258cc2296200bc025002e20c2356c24b18951a9e3538249048a31ea353cc4b04a2330a2d2ce250bf504f609e879d0b491a8e1d0802a883f161c20f4149838a05220a0c047028114160e3867708ad1326131836b888e0bfc07385050992165a0b8c61902e101f6284807c83130dac0c4461b8b1a07042cc85930c351a7e03587d48d33000434ac6950482092456546959572090c57f447788ee259a348c067005d1a36488868d188e0944658468d848a092463246858d0a26241a389608d0b0d341a5894a8c0f143c52b852394d2093c52d450f8a1e092c1288aca8a1f2bfc1268ab88903148c0008aff048e296a22fc4f706dd11662408c0d173e03645a4412988b233d208fc129023e00ba218c45f0a1e10c45a8450f849a093c5a9445f96e62d641258b8288b3094462c443184a22daa18fc11f025200a2085c0550216018a0c7cac11621056e5638ac90a69053e26c815a8293175c287404188b2181a00ac3eb01ae050c0c7400f80d604b406b831f02921bd400789ab1086065a007c48d07d6158406b8143083a124c3ba845f001e136426e801509da35f425482791c2a010435d402381ae04b40a1802312d6038c4bb814f12de063e20e845f092613740078463015e38520a7c48d00d60a8430b80e50e3e1c843cd87350b4a10c415c8a6712f9008e0118d5b12ee03844b74149831e1c746c6814f0291123e2418b9288f311e44ba847d10e111e6247847910dd19ee086802e812b1abc04a44a98c1208ea159c5c3046d0aa6673865b19d105ce2e1817284f70acc13d865d0551107e2c7841f095117862e181c102ea05ec34e8b0d0c5e12146d7423d89a21d720c1c23d0305156e11e855a8b6308f42f0443d847a16c20b9c23d02e5053611e843c8037006c0a640b181620532335c23d1c39198611e8a9682bb08f40ae4291847a0a4227bc23d09ed0f3e1e7814c8c5f08f43d144eb89d605322acc23d0ab117ee11e85fa87d308f41f4409b847a026a316c23d0f09144611e85108c5708f434841d3847a074a314c23d1c51153e11e854e86df08f41b746258f6a0532311c23d1299187e11e8aaa8bcb08f43e945e3847a257a2edc23d1465176611e8a04895b12b40a645a3847a1c122cfc23d1c09167611e8d9488b7116c0a6459b8c3e0532131c2630299097e12f814c84af095c0a6425d84ba0532130c2610299096e12d814c815b02b40a6425384a605322cbc23d0c59164e11e862e847708f411d458b8c46053211bc23d0c51029e1e18c2308d605fc08780a701f608dc0a6824f1815030606083e683072f340c145798d5e0dcc04a412186ba04842c0455b8f521f042df8e290032060a0b6c16d005d) (q (ReplayFast.packedGroup 6 0xb6407b820b04121cc40d5870f170a19145c141ab834a196448a41a59a4e0bb468d40f78e36069407b80d10cfa0bac10982150eda105c17686591a350696637864718e103460688df9082e03dc58585d10e8636ac0dd81df0eda014458440f786263272068c9d7048e32ea012c0071ab6151421381510aca1fc43f5857509b2137c39280af02f205d42ec80f70dd21fbc371868504ea09bc29786b301a2111c2f2862f004a170c2d0871b034a06ac0e681e1036a193c69841e18c9e2f520e6c64f18e106d62d9874b1bae0f2c5d48d1d0732325a0d5cc99175631ac1cc8d2281ef001c2a287eb09b205442ba872509be05d42ec8179015e1fc46ad84270aca09dc5ae86e50d0a14bc06884470a9e18bc01285c3034a19945e78d171a4a03dc63541a598da34646958bd101ef06942d940d1889610ac6c7839d0cca105a003c0d1110e137c284850b000e06ac14d81510d8637c475681af045a09dc320868510f23484688880d07360782003c0d10fe2221c2848e3b0a16137c26e81ab02a21ba43f78b930dc609a428f852f0aea118407b88790b3e09bc1ce80070d0a082c6908c991a2e0b9c68f41ab8b2e073435487b10c521752068c565036a006408c80d10b2e0fe435488a70295046604882690dce357431140d19d5a04640a881b511fa03ec004861f002e0a6c068830d042a105c0d5838d0712053c0f0c80d06f6204c1ba8347054d06ae7568151064e141c6ae865f034216240d540d1823206d447e80fb002e07841938d5d01a1078608c81b511fa00642a480fb002e159413a8389126e01140bc8a7d0ffa15cc25284dd0a6d04660da80190a9203ec30f8565008e082c53f81f30cd629f414c86dd0232076423f41b581f6187c14d826d0c7a09dc32082730c6e0ebc25285890a12129c65481cd03b2286c004801702a2197c0da868d04420e6c034897710e6252c454802111b907362cb85bf0eb906d650d81511d5a197c18c81ab83560b3419281b386b6252a0d5c37b06fa0d9c1ba4151863a05420d3c00d0a8a110c2ba419b81f637c20a8c37f03620eca0a7c64d0da50506228866704c904661b685e681fb302c1d18c22819f18242fe868080f30d24153407580b200ba033c0670dea21ca033c6d5036a1b54339831100ce1584058869709b2060c22181b10aaa02c436587e702fe17ec170858280cf19bc43e831108d6350c44480b1001a220c36586170cfa390a026c19b034e06a402581c10a5212cc25784e3111207340a8853b00ce01d40268a0f1416288c4f1839f0b8e236c05d897308d218fc31c845680eb06ac015404d80ce069c2578889039a070429d819b035606a40a1804b0016363c0268abf156a2b4c4f7803b02361c9c35184af0016363c0258abf00760ee441388db01720b5c0818ab0809b07040d381cd0a7606ac02684af1112012c4f980751196110c1278aee80eb12bc444804b13e6002c2554067895e06a4025852b0a3619f40338ab515c21b341d186bf12fd019e25781ab035200ac1d0897c809b12bc0d4839f12f9012e1568209040e0734026825d0416011c0e0817900ea012c124800104ce02441358690809701340bc820b00ce012c10384af0016363c58a8aef164a276c50f83f1028a22b203ac04b040e12bc0058d8f15e6273c27c8afb07e222b2026c25d00ce0fa417082d500f20bbc0f0804c80cf146c26c8075019e05e40338570819f01d408c80cf040e08244e684af0016363c57380750096082c0f9806701fa2bb453b8ae91112121c1764119840e08240a7804b095e002c6c7852d0a3622b40bf81af0416019c444848d1636001c1f88b12819f082410381c10a5212d427184f9008e019c0678119019a118a08cc04b095e01d407e888904be07cc0238209040e002c0e0852d0a56139443c8477061e0d1c051869104d609d41a181ef1239033e50c8145000d01d64fc85c3038212cc39f8018809701d403382ad0095019e12f85c3001614a4271844301f6050431487628097012c296851b0ace05fc02382070412012c0a780f7038214b425a84e7036e033c1c689f8809701d402581790412082c0f9825f0b86002c0e084e309ce04643148597036612c407580668367138c418866b1ad2129443c8a3e823308240e0844301461a4413c870a80eb01d416a84af0016363c03a82d711c2046412e824903c2000208cc075095e002c6c782d505ae06ca03ac07904ba0784000811905c20bbc124807485df14ac28d86d103c2000456e8aff16660ca435f896082330784000820b040e12bc0058d8f0412053c1778b1515de287c56e8b2513b60fc40a281190652227a177c25d049204620f0c0470382099c048826b04121a4208cc20b040e12bc0058d8f09ca139c5708af315ae2bec10481f31662273c27c830714f20fc4178889a822f0ee401d808f065e1e2a03cc52d0a561f3a005c4af00161f8c03c88cb022e082c0f081191595045e27184af09b2002c177834f0bde045a1a7c4af01ce1a6203cc00b009e12bc3f181c1096a1364051843f00f200ba12cc4af01cd0786005829b009e12bc3f185c9038212cc25a84d90d3210fc048802f00f2052412c41198016183c02784af0fc617240e084b3096a136434c843f01222b0c017807902921924567400b80160a9203ac179146d002e005804b06be070427184d900ea) (ReplayFast.packedGroup 6 0xbd415e81de860f054c5dd42b1813a0952115cc5504821ab20eac23f114e1a3a0a9c5fd0c3a00340ea822b02a6052c007422b8aaa187407681d5009618042fe830709ba0ac413a822a860f187407681d5009618042fe82b104ea1194210853c8563180c0ea859b0c3a0214076c59901da059426b81690bfa2942076c61d001a155407680770d3903b60258599056203b407a809f0aaa07540bf8045096a1a440f384d6856315540ea817f008a17fc30084a3009618742cd85fd0cd608ae2b9846483ab012c30e800d0bfa155407c817504561a7400c800e809718042ff804b018315542ba81750d6d012e30085fd009638f430e800d0b36180c2ff855500ee380c07380c102ea06cc25184e3001608fc20582170819030630085fd009638f430e859b0c0617fc2cc8555018205741b8890d0dfa011c23a40c18bfe180430e800d00ee0c542cc807309ad02ae5da80ab1809012e30e800d0c0217f42ff859900ee0c5406084a10b3217fc2fe861d001a07542aa859b00ee180418a80c1009605d4023852d14fa01cc23a404b8c061a7402582b083ab18742cc85fd0bfe1804006859b0c0601dc18a80c113f2006445386fc8183030405281d481830b1406081d4860b13a418a87e4860703e411442f7906a2e92177c5b909ee14141a042ed820a08a203ac03f011a01d2020c43700810b7e2c685990c4e097a128cbcb178e09445dc40c5887e012406242998b7e089214bc7bb11e908de0358020844b180c11b4171844607a411281d908e205c2144c7ed16ad0a1e0e2861a84cb167437742558bee05f45128a2f049628da126c9d30d162b1c3228ace846732941248cdc8387093c1248bbe835709045b4419b978a09045e541898306147412782490cb632920c1c1830cc60efa0c1cd1f0cba33720afc7e307ea363a0a3c00111c209041d641438cb619a4670413f9b420cec6d7409b8a66149c29685210672026a084c109144d044e35a862282130f74128824d19c9033e10885d7019e190a07ec29b01fa1a04044810502120a6c1b98ea482130a6c07e8109022605d40448681020a04fc35a8753025205ec18180a9053e11e209fc109022602a41324109835e099414d80fd0d02022408286b5114e042421b872482130a6c07e8681011205ec082838902ea0422089c29b01fa1a04044817b020a05d44fc838902130a344ac41058122167431188a681fb143c29140a78b7e0e9c241867e8047016402e828f09520a5a009c13f0615003e4fc800f00120a1a007c9f90286029c00781c3131625bc6ad873712d6019c035801311ba008c46540138e6e356c2a48561030206843618ca90026232c051844309b2060c2d881ab0d95003e053814313f21bd44d288531ab61cdc4cd87c700d60a8c00788f3030206840828013015e028c5a1827509dd003e4fc87370f8e1bd46ad899b08de003c46540a793f2109c05386f508de214c2a380fd0f8e121c15181091336142452e8ca90f9623cc20c80e1017604b408989b30a7e051c4b181610042115437c848b00d2191c3cc86a1085e1b3c3ad83c10d0e0f3a0a3c9b309f6142465488f30a8e386c52e88530f821ea40568687079a051c1cd828900d20f3a0a3c59b0ac21abc0b4891304c2096c55a82d30de1044e4fc89dd08dd04264fc846f0dea04244ee89b2821327e407e87c700d60fac151848708de109c25b83c307a2042466d83a107ee08ca084c6f501fa1f1c151806b084e11bc1f584b707a2057c0d088f30786121c428885502262df41d083f716ee1cec3b0810912c5044e1e1821704260824089839b07423464687864d04ee3472089c12d078601ac1518487028e34342b58c630222044c2f580b910d5057e1e18c0b0faa308c1d08213183903f637a8427035e108c4ca8e3b133626cc1e1819b01f9029e4fc898b0286029c033815f11ba06843ef87fd12fa25ac009869e814f27e42a4898b0386109c0d78423060a26546f88e3b12d625dc4be8635014e1ddc12a415f93f215244c581c30046057c4bb8a5d12d60a6430782df12fa062433e87a9129637bc2298738853327e42a481c31316008c0af897714ba25ac36587c10cfa252c6f787391ad611ec14c42df93f227740e1429993ba25f20c4c42705ee15ec4be415f890e04b421386350812106405d87a708aa06243a0815f12962c3c3e083590b1629aa0d5c2e10355066e0d7819a84df32f45b183f119810996150829f01a1097e0e081c50d01091e2c1873282531454094824f049632020f7c47d091a25920f0c5fd0905033606683e6839b0e2450d41bb808e19aa0dac6af0c4506ce0bd869d1b5e244a0d5c76d0dda09441228b688317062c4c641a382f618aa0a7c94b0696262208cc38902d20b7c24741098f5205a41698e7904d21bc207bc5550f8216c2068c06710e900960d9835b11ba0d9c4944007800e1514012844313f6054424e8437087e124c6ad842701ee09b413b827302321ad435886db0d0a002405780a3029e15b40bc82d901a2042418c81ee81a314e41038213042a1c6c174876d082e19f40688c6905da310a084c2cd003e04241c287b2829f09b440c41198aca1b9426f84e5114e068a07bc151004a2a8c00384430232053c342800901ed053e0ff81f3029e105a07bc0250232001c24e843f088617cc07b414f8cb2053a07bcd5b084e)))) (q (q (ReplayFast.packedGroup 6 0x1e042a540d9855a097c2aa89fb01a202c41c886cb09961b3c06d86890a5e1214340831d05c20ed41db83b11bc20d641b1870d0ce62a6c0c28b190376134a068c0d901a1036e2aa85fb01610346156831d016233642ca83b7076200ac0d4817902f60d641bc837f019e036c16183a501a20ccc150834b11da26e43d783090d261cf43a087230ff2157432386531d3e066a06dc0b100561a0412f86cb0d9e10942e382d7136e222c47588b912721a8424281611bde0a840f4873905f21de417883310492334a06cc0b1087a0244304860b01ee24f448d40cf819e09241208cd681a324ec1a5891e819f327c1278cb0809f1544242804f0d0e1b32027c48508da36f2020c09b0006232c2a880a9014602bc06780d1009e06a40cf817902ea0bac49182e301b21a0424089fb1c4a0eac20f80410cbe04ec1bb83690ce601ec1de40d9819e013c0bc82e305d605d405780a30136000c465861d08761b1c6d78315047e15e41d58040809f013c04d80cf0af20ecc0578003119615441bc82fb020e05dc36380dd1b5d034604d88cb0362069c2c140cf863a026a053cd1f198e091463f409b8152033c04d86210c3a000c4658551088610ec06880d90d521b3401581d500061aa418a80a715060c2c06d893702f205f406ec2c70001036e1098215064227a40db86fd065a0d1c1ed40d9819e27e2068c0cf13f2026c35488f902c60eea067c09b088610ec021800e817b1aac3638eba813715444fd800e80eb110c21d80c0809f160c46540438d520302020c677059a1a2416981f0807311f43fb4029813604fa008c11d138d00161938005005600440a88873005600442a489fb000a0c9c3b840118672003a002c02b008200446708039175a30a40ba80290ada03645c1803f00120014696832715fe2c04021804f0106129402d86db0ea5013e01c8bad0052004467080d91706101c48c40438022338406c8b83000a34b406789188083001469683390c82003a01cc039034230a201cc029000a34b422e8549064e2bfc580808d008230a42b68175114e177c4824029802233840028d2d1a42037406f8bad17060a1434082110286349a008c011193a0014696832704da32e461480391706015403a8d09008602f410580471a4e013c2e8866b175a05e46c98bd30eae00cc0a2871700e20fac1f88028817b00e45c180750022327468480051a5a31bc110803504ee09e468a8bad05e6036c3608d210ea20bf40ac4043802232746848055000a34b41368cb904ba31bc0218d27017a2eb413a8d1505e6076c19b8750817b122406d8d1b05fa348203ac21500722e0c1038c6f006a004464e83931a4d013e01c8b83002232740028d2d084e09e45d681a501b610fc6904043862e10d201cc0051a5a004464e8277042609e410b8d151a122eb4693839b05e606fa008c00504e634b2002c0111a4200e40088d21000a082c6a640299b62346a008c0d1000a081c104820b03e634245c18d27193a173c02a80630eae1d6438b8783002200a468d85a707e217b2014c005009e1724189854b17a60b846b88d2e802300141048b8303e632741058427087e0692002cb0115fe0c9c008802900861a040468c29017a2e0c12f8075034601641408d15021632742e98ce118de232c0928d1b039e1d0c6d580051a1205540778407116d068e01f8179052205d408281a30676367c4e38ecf092203ba05ec10b193a00440148c6f064e00d403180bd0ea2025c0acc74503f904d6453833b0209042e008804304fa1a0205ec02918de018c6e480bc808731bc0218b83006a00a4008832704e2327403187510e8a02f40fe8097887e012433540438086085c69340438c66206a014c10b170600a41098d210073195c67040298022042c5c18d0900b231bc1938aff160207ec5e9803903fe025c67f82470b66072c0e88d2f0b4216d468d84051d8a010c70b84c1097e00a409a8e6702b205d422f4247802209f464e8c6f0e8636ac3f488cc83ff042c5c186331892085c34041fb8022042c5c1805902f20c7c12386808397072c637410b821633846908cff18de00441388c9d006a01b40fd82151a1101b603187570e2e0154038848d00d9042e034801105361a04085827d043d042e008829b0d0223146378d2101be00d408583eb07de346c2dd8049064a0f5a0fec7731a35004600880d083f7051443040d18caa3382008cbad00222e0c06882531972378c3af870903fa0cba068c63300222e0c0688217189103460088b83175a31bc19382171a4e07f42d48c9d03f6057409280d083f72eb464e8c6f087e034668d803d073100460348010817b10d469382fd039e346a008cb83175a0ce400880db1a4231bc01a80bd03fe0bf464e84151a3502f66378bad17060ce400880db185205e45e98d21006a014c69385a9017a07ec684814503a2144c3a483eb07e21cb468d8395096e2a1a05ecc6f1a4e16a45c1803511922eb2008cbad18de0c9c015800910b2004400387c701a1004601583271002014c0dc8253119632e404380bd1bc61134227875f1a42366425284350a121ff4693817905fa2f4c28c801111110ce601581b118510cbe3ec8c9c865316e42824327985206bc01543258fe200aa189c3eb07e20f5468d43118d6a151c3ad89fb0b7e0f12185c389154e0f12077c05901de2c2215ec5d100ae) (q (ReplayFast.packedGroup 6 0x1d243968203000a314c2d780350436217c3758512822300145598c5281170014340806304fe338c32283fc80c701b40bb8681018a022c03c81570862323c033800500c605e43ed8285112d018e033807900d62f1c62980350d02001455b87430e9236ac396811b15c626fc66885b90cee05240318ce2811710c46478055000a314c2d7803500da05dc34080c519b602441f58189106201145e381c901160f240848ab70a261d0c3a5821b1b5636ec38b82d300e23344088800d06460b042bf81de8393001462985af006a375c3a581d0831301b406fc49b005501b60bb80670c0a081c1188179000a01b4218868101be0a145e38c5319c609f401985af191e234c031406d82ee019c103823102ea05ec0bc81ff07d6001412f800b00ee08740f480d901be00cc0c4820f03f233540838c8f00aa01b406d854b19c60b5c38a8d6f19ca1e3425381c9025e0dbc66d4189843a06240024231968a037c603421d82ee019c302828510ed081e0ff83eb02ee019c302800519ba2dfc0948c25048605e465a8bcf050a348c13e8c9900aa018c3ab87170a961914683820f1a3d07fe0bb806703f701e40f8c2a1091a33720bbc177097600aa083c00503d203640a2810683d32dac1218b6082ef00ac0f4849f00f202a407c8177060507a605480f9000a003c756830303d2083c3a641eb9c061f8a0d1c9cf15e60fc457d40db978e334406d8cd4832b01dc27640518122099408280508323297403c41779b622d1461383f11845055e4588b6a82731424443411d89c612bc57540ed803a023409c40ab920603b45dd404b8b82111c481806100962eea039cc2518460fb4613406580a2050c0bf4051808e097c0b3816908ea12a4032805105fa01cc03382a1182613fc606405182ee059c0b48065041e011c12f847503ce0144254815701562fa46058bb51686304c76c80370ea21ca4571811b18060b5c08e4163991e338c76c87510e522b8c08d8cd105ae26fa0abc15700f20a84033842300f5055e0b481670476161c2c78ebd00c902fe150806680cb059c02381690476161c293825f08ea079c0b284a902c614cc296852104460b6c16e879700ca02a405f85cd0d4e0f8c03c815702d6093c61e82310ca22e5a0abc00501d6192c46140eb970a34741f88d2880cb088c16e82db01d629f40c880650502055c26f8787032a07c46c780250aad065615a84128323019c0f887da82af0a042d1803103e23082075c31903d50206207808100f1031e5178a37049e291a00cc09f014a031c0e281c112061a3c0b188e9038a070405480a51206064407980fb01d6055c27084f1032a26f413b85db08ce00620b6c1a70696068a09cc13902d9057e15d815e828f08fc1a782d5028d07861c386b883970f7c03c418b8a1201e2033c067111e07ec1c58067111e07843ff81cb03161dc20fdc1cb0ee221940fd8067111e07843ff84ac83f70784004885903960c3c033888f0ffe0a7c0fd8869068e0a9c42d81fd871a1ae20fdc1e100ce223c3ff81cb0df60c4444641e191161bfc0e5418b905e1d742df8b5d03c2365a001c00303150096001802483df000c0f7414f8006053a0f8c0030d0900c6001803083d3000c4064077800601da0eac0031055072e00188728387000c4bb41bf800624920dbc00312f906c60018978835b000c4c441ab800625c20d4c0031151069e00188aa834b000c4a541a3800622720cfc0031319066e00188dc830b000c46f417d80060e3a0acc00313150556001892882a31bdc3eb414b80061ef44c441438a9201ea09fc31905d504be33a86788243103c03c40cb800625ba03cc00f00f2052c4cb81810342011441c80ca80f3238c09786ff025e01e400789970df621f441c8999035e04fa03cc0790296265c00488ae80f301ec096812f0546003c0a1815112a624bc41c830f00f204844cc834709590546007835302aa0c444cc400f8006003a0a1c14302a2266a0aac6fb025d054609786fb13be26620a5c6ff025d050e37a812e827f08f40a5413b86960012097c00312d5049609787d0823b30541688bb4821711d433d40dd843a09fc34040c7818e13ba068cbc7137e040c483406f8d022dac02980b500de1f6c0bc8bc7137e152c484409b825a2bc203dc00300f61d9c4fc8197000607040e2809a80f7000c06e807b001e1aa42aa8ead0d9a16fc06886870215034600180d101ba003c2b2807b0056156c1a3895a8217212439f84ea81bb1bfc068c07b0aaa03443548ead0d9a16fc183800300f603442aa86a90d9a3ab441584d109d5034600189f881630a0c340407b80061d9a00cc2c50739000e757837308e6000a006c6810c0e02241764003855a000c00c831d076e067c0d681a901a2170c0e0800d01620ec402783590876110c1bf83770ce60ea41de816100f60a8401c89a707ca398a00ccea501a2000c67885c3001a154c058817501ba15940b980190c5d03766788359033e06b40d4802b01620e4406e854c80070c7408582ad01620344006823f0082000c1db410b9b420342001c443088e000c0bc88950bca0baa068c2ad01a1036606c80051782090c5e34107995e090c66a40ef81de06ac5b940ef8492093c5af40d98386066a068c31d076e0ec42ca80d901a2067c0d4835907220dfc06ec9c106660b0c59581850f5e1c441b240db8516) (ReplayFast.packedGroup 6 0x2e01380be80030844271800b000214ec231807900820a7412081ef15ed0106296852b157e2b0c1f6815a802f00dc01f80270062057441880930082005c3578087008a08340ca82d70016051c0268b08808b00c4155823f09d9005e013804102f200dc01f8831002e00c404f80d3055608fc6a286c7027e02f2020c0270062021201bc04f0062027c01b86cf0d0202440da403780f6013c01580270062027c02585fb0082057400b85db006e16dc2df875d008a0794045404583020684654804509c203b4017404b80f6027c35786cd0b7e012a027c1c101b6170c01b8197001d012e03a80368067103c03c8033009601bc5b7404b87da0fcc5b64033881e01e46798b7107de33ba013c0330062009c594809f0b4a009e04e802b02a602a45dd85c10b6e012c018802700f205ac040824b0149009e04e80310152013c0138511036a2e3402582e50561029659f83f117bd0276013804f0a222e340da815301522eec2e085b7009600c407a8255013a029403c807300a602041f68c0b012b092c5ef408197c6092c607405397c2092c606404f809600c4347404b8152054c5864033835e01ea018c031012200cc025844301ed012e0198031012206d407b843b018201ea019c031012203dc01884c306a23682018c0330062013c07980a900a6054c0e980ab0096170c0534053809e02a4079803100660e7406280810191013e018803300f60254020820b0412013c03c80d10192014c4ee8d8e81a301ec04a80310876010e021800e812b01ec0048031012a034c06881390b3d03460a981d3006200cc05380d105fd029e01580a7081e01e45b282450511034e2e18036812b00c4019839d018a0324104808181a601e46d88053810200aa018c07b01be03ec06d844302f214f404f80fb01b6037c0228179012a110c01b85bf0eba014c09188310cd617042e184951ad201e42cf8030812b13742b94031805609dc2d58273012a088418c803104de091463c8c7507e22d5206fc0db01f6110c01b85bf0b86005c2f182eb05d20c643d482cc81b7027c4fd800e8193331c69d82491a3d0316105839c814b032424b80c48067029403c82af006502861a3802a809f02bc05181c10416028426485c90872013c1f084850609013e05085c9041207cc0e0841309c21b2c17082d702161a9c13c8151009d034e10581eb081d03465dd81d301a503161ef809f1ac2118c40a8628814b01ec2358d7281430824105840e813f151c03d4097846620da047c49500f1022e0be8031045500660ce80188113240c03340838d0611d203ecc371872192c606401f80f608a4340809101ee007c007406d84fe087a00fc01f00da01dc34080910c0e041411c817504be0e242a1831b05de0b4c0b8401f80da10c403b86810c0e1524082823902ea05e4004801f00ce097c08487c905d203f4165833b04a20dbc4e184b9001e150c22b85cb0be201e403588b480db007c340829100ee02443038105047205d40bc825f01fa020c17582e9059604d4164806d00fa086421c812900f20ff41f689c28107007c340829101fa00fc3038077020a05e400482d91ab615dc03c80831afe356440b838313860ff416983ed063604a4383856d00b5007e11480a50152181c340809104be01dc0788179020a05ec0d7817501d203e400f84d70592043427980f70111007e34082390c0e097c03b801f14aa079c4908089067e1abc34486871a0605241f34089845a246a043c169068902065b2824900e310cc69b406f99da0fc4679406d888210dc09a817e80c704e403c40358b6a234a019c48d00cd00ae019802b000f001c007403380660dac01a4061882201e201ac02b006600d403185b7010216fc2e1806102a6355c04f85610846285c3ae849900f2190c0d1815701d613b43288da11d6d018e05480ab00c100d601a8067005615242b7850903f500d60338033006a014c150815719b600cc0298cdf18a62dac221859702a62eec2df8ce500c620c4022876f178d018e01984430b2e054c5dd85bf19ca1af4033808d0fb605e41e38bc680a7110c2db80379776054c2cb4035806601dc22180471062170c03382a115720282019c17700da00d403b8063006607e4044808b02ae01e4029803701be29fa029c089006a01dc031803303f2022c0ab807900da05dc06f81ba806f022465082f7010e2dac029817700ce1f6c0de808b006a01dc031803303f205e406c808f01122dac0298ca10116336c01b803500ee018c01981f902ae337c0378071022e217c08182cf19a1023e5b58cdb006e0ee466f87130e2a1c043c680d1011d022e0448b6b006a01b40bb8067012e10fc06287db05ee36c43f181d702f2014c1f583ff16f20b5c06d406382ee019c1508ab88067018c5948063006a011c036817702f205ec0ba862b011200cc045843f03ae088a045ccdf191e00140f482e719b500ce00281e90112323c02a80d9006600d4036825f05fa083c2de8107025e089c0b1408982ee02fa031c035008e01b40bb809114fe154c02881690c56044c007403582ee019c15081770c0e0224340806303a22f1c045843118a600d403680c500ce04443a4874b0e5a375c0ef81c919a22b8c03581888393177403383290c1a04d40e441df978e336c00281090ab20f2a0e8c06702f2072613e87da8313314c01a8bc70222))) (q (ReplayFast.packedGroup 6 0xa1406d8283010a004c30a8027005204a401880a700062b0c04a402981520a840068015000209ec00f82830026009c30a809101b600440248285010a042c03a847d0cb606c447383fd06c2029c49a4027802a00341544013803e003400a800104f6024406d8011009202a402d828502160a0c13f8439088a097c01b82a100ea2b3467a8acb192633ac06f853508fa334c2ef82f5002624d41a681be803f003400a800101520a8400f4011801a005400080a90542004400fc0270cca025a008c001001a02a41508015006600fc059827b04be024406d8283002203440174011801a0054019805f0059000605482a1002a003422380330022017c016800d01520a8400a84470066004402e8059000201d41c0848d002e31646768ba7192200f401a8edc8023003405482a1002a111c019803f0002024403a8381017e00bc25a801f091a035c14a80290021007e2238015001a007c016c05300f1007e2238015001a015c25a800100ce016c22484e9005204340bc80728003003400a8235001a02a41508015088e00cc01f843b089202fc06980d500ee0004041833c802b00544658215005a083c00f402d919602f403d85b70aa63af4084401580f600542a98109001a085c2b784dd01521b0c004829b018600b413a8d7d014a1cca016c0a9091a00340168d0b00d606a200ac553018601d400680a900f6042400486c3119607c41a5834701ce005404f40c3801a01ec061800e814b0c8c0524095812a0462042c08502310206040811881db0c8c079405186460142074c1170231039e19180f081bf353c08c40258646009206ec0ed0231036e19184a881a3186408c40c5851a0462061c725023102c619a8118815f04dc08c406f80de0462053c1e30231028e709811880cf0c8c6d0405b82d20462020c3890231003600688ca803b1ccc1528066801b01ec0538007015202bc02084430146124c00782a10012097c0fe80a501ae016c006801d04221b840a0405b8012158406b800d042202c402d856d032612a459440b18d3212a412640a7800e110c12f8437088205a4053807b0ac2003c0e685430472076426740a7800e110c00f40a58056002c08c80a10696061407882370361027e0d8818501c6069a04ec615027502562b286b5114d021e3a78118810b0e1c0b787ab033101b6465807b009201b404388c1014e171404282ba810f01ec0c5806d110d02160bc87c880ff09dc05840038006061c011406d810a01fc052809f054a1ccc0a0806d0d01021603f807b008209642a4808f0ac2021c07387df01ce05e40ba80f716f21b1c262408182d2256203fc07b087e012446080a70b8a12f203ec08f00f50186042809d00c1019e6c2886301ba0502032c5690231001e003807a80af1384278807880a7062c03d403180ae3034018825b00a60a1403e405784d6014e5cf805304ce09b461c8253147e29045f680570c06368413483230182034406f8c2f005230d461d8c190ce20af202bcc370de6082c3228c3480a72e7c60680670062095c12d8be1186e1b243a18dab00a62fb402b87d91dba076c61c8c350432307c1798283185d014e10286630a0100c6029803100ca1124039c11100f501960188b2900fa0a1403382a100fd014e01880c50102014c5948047012203fc03f806700ca030c08f4053810202540294031806201cc040c0c1045101ce018805300e6049c02381d9118101ce0188053001603a42e1804711820204120807281032fdc1f683ef17f608445a0405380163094029824f048230dc0748bf88063002c0188c2500a6093c1208c3707022fe2018c08101b600c4093c127049e01ce03982110055049e2c28c3104220fbc5a540db810202562e180db01aa195c615824117fd020634782290c06111c068808100e60fb404a407d80fa13fc60986631881048e6f8807a80cf1164033411d81f201ea021c54901f2010a08cc1a500f6208400786fb009e2582085c41d0215010e0c580430ae1045e0f08387154d044e0c58ca8822301042ba410b8396118a084c18b008215ba083c6a50319035e06b82b6820b035c46a40ff81ae20c2033c0ff00cd01fe03f806681fb126403340a98152019a07dc0fb00cd03d607a806681f306bc03340c38186019a00cc01900cd03de0ba81b281030204613405380a63092008c165002100a6014825a80470a5c0cf401d803a008a079c00b029d03c6005816c81df03bc01540ed86a60462075c00b09d503a62c9812681bf002c14c40db8016089206ac00b02e5034e00582b281a3002c31640c98016116a062c00b050d03060058596817f002c0a640bd80161982055c00b0b15029e1f583d280f3102c03c40a5880201e204fc40300f101fe03f8078813b17bc03c408b87f601e2043c3ff00f102161f0807880eb002c465406f8d5e2b44188404f801612b2026c00b09d627ea025c75f1b32073a021c079093e019a020c49b00f100de0c180048063057c03d40278a3a001466f8243196d002e00580da802f0a843c4400b806e009c018809f002e071406a80911b42180c3108447087606d40b480410422002c0c78077099e13b42ee85d70a7629cc4f78a570b5a2b3a020c02700ce0a8401b8027002e02446d0816901aa10ec04f81b50946111c2218031032a04740208078802f005c221843b008601ea022c00900f5) (q (ReplayFast.packedGroup 6 0xb40058843009d002e0b0803f009200e2002c003001e002c044800502860004028873b0e6a04b407182b915e2014c087830d124601344ef86411265002e0018009815e003a002c007008a00144484007804e0002002c07b0002000c004800f105e2024055815301d6120c0028089000218cc35480310c8222ca002c00100de003a001c00b0003006c0038017006e0014023804100f6000c01e803b01d20074000809b0f420042003c07b0012000c0448049003601ac007804b03fa02bc00e805100421cec01a873509fa006404d4003802a007400d8013003e000c01580328007006c00f807b0086003403480490006001c01580bb00420c040328359010e008a00fc07b001a01a40218049000e004c05780210069003600387330019006e03d8009005d0056089807a801b001c006801f00f6010c024818b0a9215842b78025002a2ae400d802909ea022c0f240298d36003a00ac07b031600f4654807b008601240038013001e007401a8015015d0096003807b031632a402180490026003c057801d006a009400ac16100710036152800780f6004c00385490ac2005c01b8005008e01046088acb02f200f40068eab002a1a02000c0290001014e0928000803300640a540238032008a008c201002101463b0800080970064426404985460002023c3470001010614f8000807f0d74000403d872e000201dc3a1000100de30b8010806b00644d44033803226b2017c0191179007600c88f0802701f4009807b003a00bc091880f00661ec43ae882f1b061a1c31d80c88067000437a88f2805f1b0c03d401d80f61b0c00c88f10027004c08e812280270074009802f000e0972017c0010022121c1518cf50c2e0a9200ec013002e098a009c01d000e01b4009401d8022004c243801d00d9004e00c80010022121c09182a30abe004c66e8ced18b200741dc85b5037200f40178033194a05e45e481cf0e861d243a58da70e5a1dfc6eb835506ba05841958a5f016e02e411781310836160439c873d12da1c8c1e48201023500ce0088487003a096a017c0110032000424382a3002633b462c803d03720ee400e8cdd024633d412f80ad02f22f2459e87430e921dfc1aa835d02c2339c52f807f017204040664013800e00bc1308012805b15240c840138022121c00380131a2e31ac5d58005016e18441298cb5009608ba009c011090e048c003801318fa2ec469b80b7002218440bc825317ae331476482be8027001c009801906aa1df43bd8d991b4e073c01640138002004424382a306ba058452f8033002200042438c81007a06e41dc8007039e1d0c05c81310b021cf43ee87231b4e0a8c072825300d200d40098de30cd900ce000835d006609a40088001085a10a405b816106ba121c09180070abe05e401a85f906561d7c6cc872b039e29845de851707b200ec3a081150262160201ac0110002121c0918179000e02b41ae8033077231345e181b9007a073c3a180b90202040c65581c700fe0f9a019c011090e001c5d78c771a6a02dc0e787431b4e094c2fc8cbe805f00040088487016a0a8c017835d0be900be0088001090e09d40178d1718d634441b0803316fe09c464c805510ce073a019c0010022121c13a82131a1500be00c80110002121c13a83550efa1dec6cc8da7005a073c1cb8d32805b0044243862504a61b64626401d802e04a200cc6fb0001004e2f4807102410006009802b02b213f40004013800201ec2a48191001206a400c8155026600ac0ac81d5003a1904062804d1c5a1ce439d8d6b0c621cd415c810f005a19f425e8012805b0044000802b02b2031403d854903aa190402681ad0d4a150430981910d8a11ec07681b700da131a00ec0f90059004e000802b02b206b400980190c82026c18682eb003a076400b809d01b9006603d800f0032140c654819a8033004400085490322066c0db81810132043c0d686130279000601a807b0032003c0198009033606b40e181a90002004c017812b036d00060088549020e000427280a2806b0064019807b001200d4281818b033606b40e181a9036e038c0174035802201ec00780330a9200240d480350ae603e402081c3020e06b201ac019033500be00880130086043c0ee401980f6068400c85490aea00bc089403380f60754027800e8063004420c848702c2115426a89ec805b03f4091402b8daa003a013c07b0132003a008c027002100a62b0854901f2022400b829f0aea03f407d80c71652005460440278df6009a009c0f90a9202240bf8017013a016a006c01301f2011c0c08561002e00b4046809101261a6406c88a7001a08440fb8141051e1b7c007400d81f20a8400b8003008e00b404880970ada1a640468093001605d42a480090ac200ac077800d012a07b40358145011e033c01481f500c235dc149400d802e002c04e80a1030a069c00680e100d6023c0d84013808e15242b08df10ae605fc26c816700b60a9400b802d01ea0144594401180f6003c0098011009d00060008080805f0004082402d800203fa014c00103ad009e00080ca803f000416f40178002030200ac0010161004e00089a28023000441e400d800206aa001c07b091a11ac03140019196001c00a800d01520a840008003091a005c32c8cf48007003400a800104f602a415080750022012421c801f0122) (ReplayFast.packedGroup 0 0x3800f00f60004001880f009d000e0018009001e01ec00080050086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23547 : (runProg 6 (evenMask 217) (s23547,get4 s23547 0) p23547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h60 h64 h70 h78 h84 h87 h90 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4039 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1023 84),Z6156,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1875,(R Z7330 u16 16),Z1875,Z1875⟩,(R u113 Z2713 113)⟩,⟨⟨(R u84 Z187 84),Z4878,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1188 87),Z6380,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2062,Z7475,Z2062,Z2062⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨Z406,Z5463,Z406,Z406⟩,⟨Z1407,(R Z6588 u94 94),Z1407,Z1407⟩,⟨(R u43 Z2251 43),(R Z7700 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨Z724,Z5778,Z724,Z724⟩,⟨Z1608,(R Z6851 u94 94),Z1608,Z1608⟩,(R u49 Z2499 49),Z3609⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4542 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1039 84),Z6220,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1930 109),(R (R Z7362 u16 16) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2777⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5007,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u56 Z1217 56),Z6430,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2096 u120 120),(R Z7569 u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3105⟩,⟨⟨(R u78 Z496 78),(R (R Z5660 u60 60) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6662,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2317 109),(R Z7783 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3394⟩,⟨⟨(R u78 Z807 78),Z5830,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u64 Z1638 64),(R Z7086 u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,Z2522,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,(R Z6272 u16 16),Z1097,Z1097⟩,⟨(R u70 Z1984 70),(R Z7392 u16 16),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R u87 Z2833 87)⟩,⟨⟨Z330,(R (R Z5219 u60 60) u124 124),Z330,Z330⟩,⟨(R Z1279 u26 26),Z6468,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2198,Z7607,Z2198,Z2198⟩,(R u64 Z3173 64)⟩,⟨⟨Z559,(R (R Z5706 u60 60) u124 124),Z559,Z559⟩,⟨(R Z1515 u94 94),(R Z6766 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2337 45),Z7843,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5968 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,(R Z7218 u94 94),Z1731,Z1731⟩,(R u113 Z2554 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4838,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1137 70),Z6325,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2043,(R Z7444 u94 94),Z2043,Z2043⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z5276,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1353 90),(R Z6534 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2230 107),(R Z7656 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3255⟩,⟨⟨(R u45 Z634 45),(R (R Z5750 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R Z6809 u94 94),Z1578,Z1578⟩,(R u109 (R u107 Z2409 107) 109),Z3522⟩,⟨⟨(R Z960 u20 20),Z6024,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1818 107),(R Z7301 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2613 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4110 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1027 84),Z6184,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1883,(R Z7335 u16 16),Z1883,Z1883⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z211 1),(R (R Z4891 u60 60) u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1192 87),Z6402,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2066 56),Z7489,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u65 Z446 65),(R (R Z5485 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z6604,Z1411,Z1411⟩,⟨(R u107 Z2273 107),(R Z7737 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3322⟩,⟨⟨(R Z749 u16 16),(R (R Z5786 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1613 87),Z6863,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2508 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z6240 u16 16),Z1051,Z1051⟩,⟨Z1949,(R (R Z7366 u16 16) u94 94),Z1949,Z1949⟩,(R Z2782 u120 120)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z5018 u60 60) u124 124),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1229 87),Z6438,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2100 u120 120),Z7574,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5669 u60 60) u124 124),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1471,Z6678,Z1471,Z1471⟩,⟨(R u109 Z2322 109),(R Z7788 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3413⟩,⟨⟨(R u78 Z815 78),(R (R Z5850 u60 60) u124 124),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1657,(R Z7138 u94 94),Z1657,Z1657⟩,(R u49 Z2526 49),Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4698 u60 60) u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1104,(R Z6280 u16 16),Z1104,Z1104⟩,⟨(R u70 Z1989 70),(R Z7414 u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R u56 Z2843 56)⟩,⟨⟨(R u87 Z336 87),Z5251,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1286 90),Z6476,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2204,Z7619,Z2204,Z2204⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z587 u16 16),Z5711,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1523,(R Z6773 u16 16),Z1523,Z1523⟩,(R u109 (R u78 Z2359 78) 109),Z3493⟩,⟨⟨Z883,Z5982,Z883,Z883⟩,⟨Z1755,Z7232,Z1755,Z1755⟩,(R u113 Z2558 113),Z3769⟩⟩,⟨⟨⟨Z141,(R (R Z4856 u60 60) u124 124),Z141,Z141⟩,⟨(R u87 Z1176 87),Z6334,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2048,(R Z7454 u94 94),Z2048,Z2048⟩,(R u56 Z2859 56)⟩,⟨⟨(R u70 Z381 70),Z5297,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R (R u90 Z1358 90) u94 94),Z6546,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2235 107),Z7662,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5756,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1585,Z6814,Z1585,Z1585⟩,Z2435,Z3555⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z6116,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1833,(R Z7308 u16 16),Z1833,Z1833⟩,Z2628,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4244 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),(R Z6198 u94 94),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1887,(R Z7339 u16 16),Z1887,Z1887⟩,(R u56 Z2737 56)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4934 u60 60) u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1196 87),(R Z6414 u94 94),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2076,Z7506,Z2076,Z2076⟩,Z2999⟩,⟨⟨Z463,Z5498,Z463,Z463⟩,⟨(R (R Z1434 u20 20) u26 26),Z6620,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2299 45),(R Z7770 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3328⟩,⟨⟨Z772,Z5791,Z772,Z772⟩,⟨Z1625,Z6871,Z1625,Z1625⟩,(R u113 Z2512 113),Z3639⟩⟩,⟨⟨⟨Z35,Z4592,Z35,Z35⟩,⟨(R Z1068 u23 23),(R Z6248 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1966 u6 6),(R Z7379 u16 16),(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z5034,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1235 87),Z6450,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7593,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z525 43),Z5685,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1492,Z6692,Z1492,Z1492⟩,⟨(R u109 Z2326 109),(R Z7794 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3420⟩,⟨⟨(R u78 Z819 78),(R (R Z5860 u60 60) u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1673 u94 94) u128 128),Z7152,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,(R u49 Z2530 49),Z3733⟩⟩,⟨⟨⟨Z88,(R (R Z4725 u60 60) u124 124),Z88,Z88⟩,⟨Z1113,Z6296,Z1113,Z1113⟩,⟨Z2017,Z7419,Z2017,Z2017⟩,(R u56 Z2847 56)⟩,⟨⟨(R u87 Z345 87),Z5257,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1336 90),Z6484,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2216 43),(R Z7634 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3209 u94 94)⟩,⟨⟨Z602,Z5720,Z602,Z602⟩,⟨(R Z1541 u26 26),Z6781,(R Z1541 u26 26),(R Z1541 u26 26)⟩,(R u109 Z2363 109),Z3500⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5996 u94 94),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1778,(R Z7260 u94 94),Z1778,Z1778⟩,(R u49 Z2579 49),Z3799⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4863,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1180 87),Z6352,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2052 56),(R Z7458 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u70 Z390 70),(R (R Z5310 u60 60) u124 124),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1362,(R Z6572 u94 94),Z1362,Z1362⟩,⟨(R u107 Z2239 107),Z7669,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u109 Z663 109),Z5766,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,Z6824,Z1599,Z1599⟩,Z2483,Z3581⟩,⟨⟨Z982,Z6124,Z982,Z982⟩,⟨Z1853,(R Z7321 u16 16),Z1853,Z1853⟩,(R u84 Z2670 84),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4360 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1035 84),Z6210,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1892 45),(R Z7347 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2754⟩,⟨⟨(R u65 Z233 65),Z4965,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1200 87),Z6422,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2084,(R Z7533 u94 94),Z2084,Z2084⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5653,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6648,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u109 Z2313 109),(R Z7777 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨Z776,(R (R Z5814 u60 60) u124 124),Z776,Z776⟩,⟨Z1630,(R Z7056 u16 16),Z1630,Z1630⟩,(R u113 Z2517 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4610 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1083 87),(R (R Z6260 u16 16) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u70 Z1976 70),(R Z7385 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u87 Z2829 87)⟩,⟨⟨Z305,(R (R Z5048 u60 60) u124 124),Z305,Z305⟩,⟨Z1267,(R Z6458 u94 94),Z1267,Z1267⟩,⟨Z2175,(R Z7601 u94 94),Z2175,Z2175⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z551 107),(R (R Z5699 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1509,(R Z6739 u94 94),Z1509,Z1509⟩,⟨(R u45 Z2330 45),Z7823,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5868,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7190,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2550 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4748 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z6304,Z1128,Z1128⟩,⟨Z2025,Z7428,Z2025,Z2025⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z359,Z5267,Z359,Z359⟩,⟨(R u90 Z1343 90),Z6504,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2226 107),(R Z7652 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3237⟩,⟨⟨Z614,Z5737,Z614,Z614⟩,⟨Z1572,Z6789,Z1572,Z1572⟩,(R u45 (R u43 Z2383 43) 45),Z3506⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z6012,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1782,(R Z7294 u16 16),Z1782,Z1782⟩,(R u113 Z2603 113),Z3817⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4869,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1184 87),(R Z6366 u94 94),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u56 Z2057 56),Z7463,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u70 Z394 70),Z5453,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1385,(R Z6580 u94 94),Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z7678,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5772,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u87 Z1603 87),Z6842,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2491 49),Z3591⟩,⟨⟨(R u84 Z1019 84),Z6140,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1862,(R Z7326 u16 16),Z1862,Z1862⟩,(R u49 Z2688 49),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4040 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1024 84),Z6160,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1876,(R Z7332 u16 16),Z1876,Z1876⟩,(R u113 Z2714 113)⟩,⟨⟨Z189,(R (R Z4880 u60 60) u124 124),Z189,Z189⟩,⟨(R u87 Z1189 87),Z6384,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u56 Z2063 56),Z7479,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u1 Z414 1),(R (R Z5470 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R Z6592 u94 94),Z1408,Z1408⟩,⟨(R u107 Z2269 107),(R Z7701 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3318⟩,⟨⟨(R Z746 u16 16),(R (R Z5780 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1609 87),(R Z6852 u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2505 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4544 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1040 84),Z6226,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1931 109),(R (R Z7363 u16 16) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2778⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5009 u60 60) u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u56 Z1221 56),Z6432,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2097,Z7570,Z2097,Z2097⟩,(R u45 Z3108 45)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5662,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1466,Z6664,Z1466,Z1466⟩,⟨(R u109 Z2318 109),(R Z7784 u94 94),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3395⟩,⟨⟨Z810,(R (R Z5835 u60 60) u124 124),Z810,Z810⟩,⟨(R u64 Z1640 64),(R Z7098 u94 94),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u49 Z2523 49),Z3683⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4662 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,(R Z6274 u16 16),Z1099,Z1099⟩,⟨(R u70 Z1985 70),(R Z7402 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R Z2834 u120 120)⟩,⟨⟨(R u87 Z332 87),Z5221,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1281 90),Z6470,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2201,Z7608,Z2201,Z2201⟩,Z3176⟩,⟨⟨Z565,Z5707,Z565,Z565⟩,⟨(R Z1516 u94 94),(R Z6767 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2356 109),Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5976,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,Z7221,Z1742,Z1742⟩,(R u113 Z2555 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4839,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1140 70),Z6326,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2044,Z7446,Z2044,Z2044⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z378 u16 16),(R (R Z5282 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z6536 u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2232 107),(R Z7657 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5751 u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1579,Z6810,Z1579,Z1579⟩,(R u109 (R u107 Z2419 107) 109),Z3524⟩,⟨⟨(R Z962 u23 23),Z6102,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1819 107),(R Z7302 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2614 113),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4112 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1028 84),Z6186,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1884,(R Z7336 u16 16),Z1884,Z1884⟩,(R u113 Z2725 113)⟩,⟨⟨(R u1 Z213 1),(R (R Z4895 u60 60) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1193 87),Z6404,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,(R Z7492 u94 94),Z2067,Z2067⟩,(R u90 Z2991 90)⟩,⟨⟨(R u65 Z449 65),(R (R Z5491 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z6608,Z1412,Z1412⟩,⟨(R u107 Z2275 107),Z7742,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3324⟩,⟨⟨Z750,(R (R Z5787 u60 60) u124 124),Z750,Z750⟩,⟨(R u87 Z1616 87),Z6867,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2509 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4578 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1063 u23 23),(R Z6242 u16 16),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1955,(R (R Z7367 u16 16) u94 94),Z1955,Z1955⟩,(R Z2783 u120 120)⟩,⟨⟨(R u70 Z289 70),Z5019,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u87 Z1230 87),Z6440,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2101 u120 120),Z7582,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5670,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1475,Z6680,Z1475,Z1475⟩,⟨(R u109 Z2323 109),(R Z7789 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3415⟩,⟨⟨(R u78 Z816 78),(R (R Z5851 u60 60) u124 124),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1659,(R Z7139 u94 94),Z1659,Z1659⟩,(R u49 Z2527 49),Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4700 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R Z6282 u16 16),Z1106,Z1106⟩,⟨Z1990,Z7415,Z1990,Z1990⟩,(R u56 Z2844 56)⟩,⟨⟨(R u87 Z340 87),Z5253,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1287 90),Z6478,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2206,Z7623,Z2206,Z2206⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5714 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1528,(R Z6775 u16 16),Z1528,Z1528⟩,(R u109 Z2360 109),Z3495⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z5984,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1756,Z7234,Z1756,Z1756⟩,Z2574,Z3793⟩⟩,⟨⟨⟨Z159,Z4858,Z159,Z159⟩,⟨(R u87 Z1177 87),Z6336,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2049,(R Z7455 u94 94),Z2049,Z2049⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨(R u70 Z382 70),(R (R Z5304 u60 60) u124 124),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R (R u90 Z1359 90) u94 94),Z6548,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2236 107),Z7663,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3263⟩,⟨⟨(R u109 Z657 109),(R (R Z5758 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1588,(R Z6820 u94 94),Z1588,Z1588⟩,(R Z2457 u16 16),Z3557⟩,⟨⟨(R u84 Z970 84),Z6118,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,(R (R Z7311 u16 16) u94 94),Z1837,Z1837⟩,(R u56 Z2640 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4357 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1032 84),(R Z6200 u94 94),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1888,(R Z7340 u16 16),Z1888,Z1888⟩,(R u56 Z2748 56)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4960,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1197 87),(R Z6416 u94 94),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2077,Z7508,Z2077,Z2077⟩,(R u43 Z3018 43)⟩,⟨⟨Z474,(R (R Z5500 u60 60) u124 124),Z474,Z474⟩,⟨(R (R (R Z1435 u20 20) u26 26) u60 60),Z6630,(R (R (R Z1435 u20 20) u26 26) u60 60),(R (R (R Z1435 u20 20) u26 26) u60 60)⟩,⟨(R u45 Z2301 45),(R Z7771 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3351⟩,⟨⟨Z773,Z5797,Z773,Z773⟩,⟨Z1626,Z6872,Z1626,Z1626⟩,(R u113 Z2513 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4596,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1070 87),(R Z6252 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1967 u6 6),(R Z7380 u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2787⟩,⟨⟨(R u70 Z296 70),(R (R Z5039 u60 60) u124 124),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u84 Z1238 84),Z6452,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7597 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 Z531 43),(R (R Z5690 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1503,Z6694,Z1503,Z1503⟩,⟨(R u109 Z2327 109),Z7797,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3433⟩,⟨⟨Z821,(R (R Z5861 u60 60) u124 124),Z821,Z821⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z7175 u16 16),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,(R u49 Z2531 49),Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4726 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1124 70),Z6298,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2018,(R Z7425 u94 94),Z2018,Z2018⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨(R u87 Z346 87),Z5258,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1337 90),Z6486,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2222 43),Z7639,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z605,(R (R Z5722 u60 60) u124 124),Z605,Z605⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z6784 u94 94),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,(R u109 (R u78 Z2364 78) 109),Z3501⟩,⟨⟨(R Z908 u26 26),Z6000,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1779,(R Z7261 u94 94),Z1779,Z1779⟩,(R u49 Z2588 49),Z3800⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4865 u60 60) u124 124),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u87 Z1181 87),Z6354,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2053,(R Z7459 u94 94),Z2053,Z2053⟩,(R u113 Z2921 113)⟩,⟨⟨(R u70 Z391 70),(R (R Z5311 u60 60) u124 124),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1365,(R Z6574 u94 94),Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z7673,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u109 Z664 109),Z5768,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1600 87),Z6825,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2484 u128 128),Z3582⟩,⟨⟨(R u84 Z1016 84),Z6130,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,(R Z7322 u16 16),Z1856,Z1856⟩,(R (R Z2675 u120 120) u124 124),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4476,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1036 84),Z6212,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u45 Z1898 45),(R (R Z7353 u16 16) u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2759⟩,⟨⟨(R u65 Z237 65),Z4993,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,Z6424,Z1201,Z1201⟩,⟨Z2086,(R Z7534 u94 94),Z2086,Z2086⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5656,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u84 Z1444 84),Z6654,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),(R Z7778 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3388⟩,⟨⟨(R u78 Z804 78),(R (R Z5815 u60 60) u124 124),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u64 Z1632 64),(R (R Z7059 u16 16) u94 94),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u113 Z2518 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4612 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,(R Z6264 u16 16),Z1093,Z1093⟩,⟨(R u70 Z1979 70),(R Z7386 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2830⟩,⟨⟨Z309,Z5049,Z309,Z309⟩,⟨(R Z1275 u26 26),(R Z6460 u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2176,(R Z7603 u94 94),Z2176,Z2176⟩,Z3153⟩,⟨⟨(R u107 Z554 107),Z5700,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,Z6742,Z1510,Z1510⟩,⟨(R u45 Z2331 45),Z7833,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5872 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7193 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2551 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4781 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1131 70),(R Z6314 u94 94),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2026,Z7429,Z2026,Z2026⟩,(R u56 Z2852 56)⟩,⟨⟨Z360,Z5271,Z360,Z360⟩,⟨(R u90 Z1347 90),Z6508,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2227 107),(R Z7653 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3248⟩,⟨⟨Z615,(R (R Z5744 u60 60) u124 124),Z615,Z615⟩,⟨Z1573,(R Z6797 u94 94),Z1573,Z1573⟩,(R u45 (R u43 Z2393 43) 45),Z3517⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z6014,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1784,(R Z7295 u16 16),Z1784,Z1784⟩,(R u113 Z2604 113),Z3823⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4871,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1185 87),(R Z6368 u94 94),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,Z7464,Z2058,Z2058⟩,Z2942⟩,⟨⟨(R u70 Z395 70),Z5454,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1387,(R Z6582 u94 94),Z1387,Z1387⟩,⟨(R u43 Z2246 43),Z7679,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5773,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1605,(R Z6848 u94 94),Z1605,Z1605⟩,(R u49 Z2492 49),Z3598⟩,⟨⟨(R u84 Z1020 84),Z6144,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1869,(R Z7327 u16 16),Z1869,Z1869⟩,(R u49 Z2694 49),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4062,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1025 84),(R Z6172 u16 16),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1879,(R Z7333 u16 16),Z1879,Z1879⟩,(R u113 Z2718 113)⟩,⟨⟨Z194,Z4884,Z194,Z194⟩,⟨(R u87 Z1190 87),Z6388,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2064,Z7483,Z2064,Z2064⟩,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5478 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R Z6594 u94 94),Z1409,Z1409⟩,⟨(R u107 Z2270 107),Z7708,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3320⟩,⟨⟨(R Z747 u16 16),Z5781,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1611,(R Z6853 u94 94),Z1611,Z1611⟩,(R u113 Z2506 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1041 84),(R Z6234 u16 16),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1939,(R (R Z7364 u16 16) u94 94),Z1939,Z1939⟩,Z2780⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z5012,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R (R Z1222 u20 20) u23 23),Z6434,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R Z2098 u120 120),Z7572,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u78 Z498 78),Z5665,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1467,Z6674,Z1467,Z1467⟩,⟨(R u109 Z2320 109),(R Z7785 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3399⟩,⟨⟨Z813,(R (R Z5836 u60 60) u124 124),Z813,Z813⟩,⟨(R u64 Z1643 64),(R Z7109 u94 94),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u49 Z2524 49),Z3684⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4664 u60 60) u124 124),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1100,(R Z6276 u16 16),Z1100,Z1100⟩,⟨(R u70 Z1987 70),Z7411,(R u70 Z1987 70),(R u70 Z1987 70)⟩,(R u56 Z2841 56)⟩,⟨⟨Z333,Z5247,Z333,Z333⟩,⟨(R u90 Z1283 90),Z6472,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2202,Z7612,Z2202,Z2202⟩,Z3183⟩,⟨⟨Z579,Z5708,Z579,Z579⟩,⟨(R Z1517 u94 94),(R (R Z6770 u16 16) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2357 109),Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5978,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1748,Z7223,Z1748,Z1748⟩,(R u113 Z2556 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4846 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u94 94),Z6328,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2046,Z7449,Z2046,Z2046⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z5290,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6540,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2233 107),(R Z7658 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5754,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1582,Z6812,Z1582,Z1582⟩,(R u109 (R u107 Z2420 107) 109),Z3546⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z6108 u16 16),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u107 Z1827 107),(R Z7303 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2616 113),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4216,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1029 84),Z6188,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1885,(R Z7337 u16 16),Z1885,Z1885⟩,(R u113 Z2726 113)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4901 u60 60) u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1194 87),Z6406,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2068 56),Z7501,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u90 Z2992 90)⟩,⟨⟨Z455,Z5494,Z455,Z455⟩,⟨Z1413,Z6612,Z1413,Z1413⟩,⟨(R u107 Z2277 107),Z7749,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3325⟩,⟨⟨Z758,Z5788,Z758,Z758⟩,⟨(R u87 Z1618 87),Z6869,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2510 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4580 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1064 u23 23),(R Z6244 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1960,(R (R Z7368 u16 16) u94 94),Z1960,Z1960⟩,(R Z2784 u120 120)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z5023,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z6442,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7584,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 Z519 43),Z5671,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1477,Z6684,Z1477,Z1477⟩,⟨(R u109 Z2324 109),(R Z7791 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3417⟩,⟨⟨(R u78 Z817 78),Z5852,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1668,(R Z7141 u94 94),Z1668,Z1668⟩,(R u49 Z2528 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4722 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z6284 u16 16),Z1108,Z1108⟩,⟨Z1996,Z7417,Z1996,Z1996⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨(R u87 Z342 87),(R (R Z5255 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1306,Z6480,Z1306,Z1306⟩,⟨(R u43 Z2212 43),Z7627,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z590 u16 16),Z5716,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1534,(R Z6776 u16 16),Z1534,Z1534⟩,(R u109 Z2361 109),Z3496⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z5990,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1768,(R Z7258 u94 94),Z1768,Z1768⟩,Z2575,Z3794⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4859,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1178 87),Z6340,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2050,(R Z7456 u94 94),Z2050,Z2050⟩,(R u56 Z2863 56)⟩,⟨⟨(R u70 Z383 70),Z5305,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1360,Z6550,Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z7667,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u109 Z659 109),Z5763,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1591,Z6822,Z1591,Z1591⟩,Z2479,Z3559⟩,⟨⟨(R u84 Z971 84),Z6120,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1849,(R Z7314 u16 16),Z1849,Z1849⟩,(R (R Z2652 u20 20) u60 60),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4358 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1033 84),Z6204,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1889,(R Z7341 u16 16),Z1889,Z1889⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z231 65),Z4961,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1198 87),Z6418,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2080,(R Z7531 u94 94),Z2080,Z2080⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5506 u60 60) u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u60 60),Z6638,(R (R (R Z1439 u20 20) u26 26) u60 60),(R (R (R Z1439 u20 20) u26 26) u60 60)⟩,⟨(R u45 Z2310 45),(R Z7772 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3352⟩,⟨⟨Z774,(R (R Z5799 u60 60) u124 124),Z774,Z774⟩,⟨Z1627,Z6874,Z1627,Z1627⟩,(R u113 Z2515 113),Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4600,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1072 87),(R Z6256 u16 16),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1969 u6 6),(R Z7383 u16 16),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u56 Z2795 56)⟩,⟨⟨Z300,(R (R Z5044 u60 60) u124 124),Z300,Z300⟩,⟨Z1241,Z6454,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7599 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z542 107),Z5691,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1506,Z6696,Z1506,Z1506⟩,⟨(R u109 Z2328 109),Z7804,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3434⟩,⟨⟨Z822,(R (R Z5866 u60 60) u124 124),Z822,Z822⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z7176 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u49 Z2532 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4727 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1125,Z6300,Z1125,Z1125⟩,⟨Z2020,Z7426,Z2020,Z2020⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨Z348,Z5263,Z348,Z348⟩,⟨(R u90 Z1341 90),Z6488,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2223 43),(R Z7643 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3211⟩,⟨⟨Z608,Z5730,Z608,Z608⟩,⟨(R (R Z1544 u14 14) u26 26),Z6785,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u109 (R u78 Z2365 78) 109),Z3503⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z6006,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1780,(R Z7262 u94 94),Z1780,Z1780⟩,(R u49 Z2591 49),Z3811⟩⟩,⟨⟨⟨Z174,Z4867,Z174,Z174⟩,⟨(R u87 Z1182 87),Z6356,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u56 Z2055 56),Z7461,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u70 Z392 70),Z5312,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1371,(R Z6576 u94 94),Z1371,Z1371⟩,⟨(R u107 Z2241 107),Z7674,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5769,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1601,Z6833,Z1601,Z1601⟩,(R Z2485 u128 128),Z3585⟩,⟨⟨(R u84 Z1017 84),(R Z6134 u94 94),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1858,(R (R Z7323 u16 16) u94 94),Z1858,Z1858⟩,Z2681,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4504 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1037 84),Z6216,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1918 109),(R Z7355 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2768⟩,⟨⟨(R u65 Z239 65),Z5002,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1215,Z6426,Z1215,Z1215⟩,⟨Z2090,(R Z7535 u94 94),Z2090,Z2090⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z486 78),Z5657,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6658,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 Z2315 109),(R Z7779 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩,⟨⟨(R u78 Z805 78),Z5818,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u64 Z1634 64),(R Z7060 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2520 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4638 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z6268 u16 16),Z1095,Z1095⟩,⟨Z1981,(R Z7388 u16 16),Z1981,Z1981⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z323 u23 23),(R (R Z5054 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1276 u26 26),Z6464,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2177,Z7605,Z2177,Z2177⟩,Z3158⟩,⟨⟨(R u107 Z556 107),Z5701,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1513 u94 94),Z6758,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),Z7834,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5960,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7196,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2552 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4810 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1133 70),(R Z6316 u94 94),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2032,Z7430,Z2032,Z2032⟩,(R u56 Z2853 56)⟩,⟨⟨Z363,(R (R Z5274 u60 60) u124 124),Z363,Z363⟩,⟨(R u90 Z1348 90),Z6518,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2228 107),(R Z7654 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3250⟩,⟨⟨Z616,Z5745,Z616,Z616⟩,⟨Z1575,Z6800,Z1575,Z1575⟩,(R u45 (R u43 Z2394 43) 45),Z3519⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z6016,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u43 Z1789 43),(R (R Z7298 u16 16) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2605 113),Z3829⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4873 u60 60) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1186 87),Z6372,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2059 56),Z7468,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2946⟩,⟨⟨Z399,Z5458,Z399,Z399⟩,⟨Z1388,(R Z6584 u94 94),Z1388,Z1388⟩,⟨(R u43 Z2247 43),Z7682,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z5776 u60 60) u124 124),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u87 Z1606 87),(R Z6849 u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2495 49),Z3601⟩,⟨⟨(R u84 Z1021 84),Z6148,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1873,(R Z7328 u16 16),Z1873,Z1873⟩,(R u113 Z2708 113),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1026 84),Z6182,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1882,(R (R Z7334 u16 16) u94 94),Z1882,Z1882⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4886 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1191 87),Z6392,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2065 56),Z7484,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u65 Z440 65),Z5483,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z6596 u94 94),Z1410,Z1410⟩,⟨(R u107 Z2272 107),(R Z7735 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3321⟩,⟨⟨(R Z748 u16 16),Z5782,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1612 87),Z6857,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2507 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4565,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R Z6236 u16 16),Z1042,Z1042⟩,⟨Z1943,(R (R Z7365 u16 16) u94 94),Z1943,Z1943⟩,(R Z2781 u120 120)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z5015,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z6436,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R Z2099 u120 120),Z7573,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u90 Z501 90),Z5667,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1468,Z6676,Z1468,Z1468⟩,⟨(R u109 Z2321 109),(R Z7787 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3412⟩,⟨⟨(R u78 Z814 78),(R (R Z5844 u60 60) u124 124),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1646 u16 16),Z7112,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2525 49),Z3688⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4684 u60 60) u124 124),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1102,(R Z6278 u16 16),Z1102,Z1102⟩,⟨(R u70 Z1988 70),Z7413,(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨(R u87 Z334 87),Z5248,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1284 90),Z6474,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2203,Z7618,Z2203,Z2203⟩,Z3189⟩,⟨⟨(R Z586 u16 16),Z5710,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1521,(R Z6772 u16 16),Z1521,Z1521⟩,(R u109 Z2358 109),Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R Z7229 u94 94),Z1754,Z1754⟩,(R u113 Z2557 113),Z3767⟩⟩,⟨⟨⟨Z139,Z4848,Z139,Z139⟩,⟨(R u87 Z1175 87),Z6332,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2047,(R Z7453 u94 94),Z2047,Z2047⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R u70 Z380 70),Z5296,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R u90 Z1356 90) u94 94),Z6542,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2234 107),Z7661,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5755,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1584,Z6813,Z1584,Z1584⟩,(R u109 (R u107 Z2421 107) 109),Z3553⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z6112,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u107 Z1828 107),(R Z7307 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2626,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4242 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1030 84),Z6194,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1886,(R Z7338 u16 16),Z1886,Z1886⟩,Z2734⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4902 u60 60) u124 124),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1195 87),Z6410,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2069 56),(R Z7503 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R Z2993 u124 124)⟩,⟨⟨Z459,(R (R Z5496 u60 60) u124 124),Z459,Z459⟩,⟨Z1419,Z6616,Z1419,Z1419⟩,⟨(R Z2294 u124 124),(R Z7769 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3326⟩,⟨⟨Z764,Z5789,Z764,Z764⟩,⟨Z1621,Z6870,Z1621,Z1621⟩,(R u113 Z2511 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4588,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),(R Z6246 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1964,(R Z7371 u16 16),Z1964,Z1964⟩,Z2785⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z5026 u60 60) u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 (R u84 Z1233 84) 87),Z6444,(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7588 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u43 Z522 43),(R (R Z5677 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1481,Z6690,Z1481,Z1481⟩,⟨(R u109 Z2325 109),(R Z7792 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3418⟩,⟨⟨(R u78 Z818 78),(R (R Z5854 u60 60) u124 124),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1672 u94 94),Z7146,(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u49 Z2529 49),Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4724 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R Z6288 u16 16),Z1110,Z1110⟩,⟨Z2006,Z7418,Z2006,Z2006⟩,(R u56 Z2846 56)⟩,⟨⟨(R u87 Z343 87),Z5256,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1335 90),Z6482,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2214 43),Z7628,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z591 u16 16),Z5718,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),Z6780,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u109 (R u78 Z2362 78) 109),Z3498⟩,⟨⟨(R Z906 u20 20),(R Z5994 u94 94),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1770,(R Z7259 u94 94),Z1770,Z1770⟩,(R u49 Z2576 49),Z3797⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4861,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1179 87),Z6350,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2051,(R Z7457 u94 94),Z2051,Z2051⟩,Z2893⟩,⟨⟨Z384,Z5306,Z384,Z384⟩,⟨Z1361,Z6554,Z1361,Z1361⟩,⟨(R u107 Z2238 107),Z7668,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5765 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1594 u23 23),Z6823,(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R Z2482 u128 128),Z3575⟩,⟨⟨(R u87 Z979 87),Z6122,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1850,(R Z7320 u16 16),Z1850,Z1850⟩,(R u84 Z2664 84),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4359 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1034 84),Z6208,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1890,(R (R Z7344 u16 16) u94 94),Z1890,Z1890⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z232 65),(R (R Z4963 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1199 87),Z6420,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2082,(R Z7532 u94 94),Z2082,Z2082⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z483 u26 26),(R (R Z5507 u60 60) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),Z6640,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2312 45),(R Z7776 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3357⟩,⟨⟨Z775,(R (R Z5808 u60 60) u124 124),Z775,Z775⟩,⟨(R u64 Z1629 64),Z6878,(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u113 Z2516 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4604,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),(R (R Z6258 u16 16) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u70 Z1973 70),(R Z7384 u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R u87 Z2828 87)⟩,⟨⟨Z302,Z5045,Z302,Z302⟩,⟨Z1254,Z6456,Z1254,Z1254⟩,⟨Z2155,(R Z7600 u94 94),Z2155,Z2155⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z545 107),Z5692,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1507,(R Z6732 u16 16),Z1507,Z1507⟩,⟨Z2329,Z7819,Z2329,Z2329⟩,Z3460⟩,⟨⟨Z828,(R (R Z5867 u60 60) u124 124),Z828,Z828⟩,⟨(R (R Z1677 u94 94) u128 128),(R (R Z7179 u16 16) u94 94),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,(R u113 Z2549 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4728 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u70 Z1127 70),Z6302,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2021,Z7427,Z2021,Z2021⟩,(R u56 Z2850 56)⟩,⟨⟨Z353,(R (R Z5265 u60 60) u124 124),Z353,Z353⟩,⟨(R u90 Z1342 90),(R Z6498 u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2225 43),Z7648,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3220 64)⟩,⟨⟨Z613,Z5733,Z613,Z613⟩,⟨(R (R Z1545 u14 14) u26 26),Z6787,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,Z2382,Z3505⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z6008,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1781,Z7272,Z1781,Z1781⟩,(R u113 Z2602 113),Z3813⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4868,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1183 87),Z6362,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2056,Z7462,Z2056,Z2056⟩,(R u113 Z2928 113)⟩,⟨⟨(R u70 Z393 70),(R (R Z5451 u60 60) u124 124),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1383,(R Z6578 u94 94),Z1383,Z1383⟩,⟨(R u43 Z2243 43),Z7675,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z5771 u60 60) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1602,Z6841,Z1602,Z1602⟩,(R u49 Z2490 49),Z3586⟩,⟨⟨(R u84 Z1018 84),(R Z6136 u94 94),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1859,(R Z7325 u16 16),Z1859,Z1859⟩,(R u49 Z2682 49),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1038 84),Z6218,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1924 109),(R Z7356 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2769⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z5003,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u56 Z1216 56),Z6428,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2093,Z7568,Z2093,Z2093⟩,(R Z3047 u124 124)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5658,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1451 90),Z6660,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2316 109),(R Z7782 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3393⟩,⟨⟨(R u78 Z806 78),(R (R Z5829 u60 60) u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1636,(R Z7062 u16 16),Z1636,Z1636⟩,(R u113 Z2521 113),Z3679⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4640 u60 60) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1096,(R Z6270 u16 16),Z1096,Z1096⟩,⟨(R u70 Z1982 70),(R Z7389 u16 16),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u87 Z329 87),(R (R Z5055 u60 60) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1278 u26 26),Z6466,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2195,Z7606,Z2195,Z2195⟩,(R u64 Z3171 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5705 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1514 u94 94),(R Z6764 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2334 45),Z7837,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5964,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7215,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2553 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4812,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,Z6320,Z1134,Z1134⟩,⟨Z2038,Z7432,Z2038,Z2038⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z372,Z5275,Z372,Z372⟩,⟨(R u90 Z1349 90),Z6524,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2229 107),(R Z7655 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3252⟩,⟨⟨Z618,Z5746,Z618,Z618⟩,⟨Z1576,Z6806,Z1576,Z1576⟩,(R u45 (R u43 Z2395 43) 45),Z3521⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z6020,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u107 Z1815 107),(R Z7300 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2612 113),Z3830⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4876,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u87 Z1187 87),Z6376,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2061 56),Z7474,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨Z404,(R (R Z5461 u60 60) u124 124),Z404,Z404⟩,⟨Z1397,(R Z6586 u94 94),Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z7683,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5777,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u87 Z1607 87),(R Z6850 u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u49 Z2496 49),Z3602⟩,⟨⟨(R u84 Z1022 84),Z6152,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1874,(R Z7329 u16 16),Z1874,Z1874⟩,(R u113 Z2712 113),(R (R Z4038 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23547 ok23547)
