import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26848 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 3547567) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100066833784966) (lf 9297933719155262193694) (lf 100066833784966) (lf 100066833784966)) (node (lf 114912724033677) (lf 113262583201856) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 6567806592340562624548) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767399556) (lf 3178869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062946280693907620) (lf 136350717116456) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353681) (lf 7600977402648716738632) (lf 132506252353681) (lf 132506252353681)) (lf 132507192058063)) (node (node (lf 97316511015053) (lf 109960827043856) (lf 97316511015053) (lf 97316511015053)) (node (lf 136352328237224) (lf 6863008545114027376684) (lf 136352328237224) (lf 136352328237224)) (node (lf 14564368537) (lf 720652915320127496) (lf 14564368537) (lf 14564368537)) (lf 16712130803)) (node (node (lf 10268893333) (lf 138548666662936) (lf 10268893333) (lf 10268893333)) (node (lf 117111478853765) (lf 136351925076026) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 8707655913298387664908) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555360443547838))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 105563719991326) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 123159127523406) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960523) (lf 127554355527716) (lf 7449960523) (lf 7449960523))) (node (node (lf 5167521805) (lf 3359103) (lf 5167521805) (lf 5167521805)) (node (lf 11216124826914660876304) (lf 7600878305864728363048) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762089264516544363790356) (lf 8855446073854818779212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13577312605488242360368)) (node (node (lf 7674638256168252850316) (lf 9298023783451228373008) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126002723126591642) (lf 9150485875051465343020) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 6125057697579801018376) (lf 1007643) (lf 1007643)) (lf 1693419988264484952)) (node (node (lf 10671579275) (lf 7379535382582227583000) (lf 10671579275) (lf 10671579275)) (node (lf 13893165191) (lf 116561923440716) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 747685509006147604) (lf 7315726437) (lf 7315726437)) (lf 3375377))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578930204810) (lf 9371765731446508404766) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 53331750412361) (lf 139654620758136) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930637) (lf 8781505956480817807402) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 86871082516496) (lf 1171471) (lf 1171471)) (node (lf 1378133375436873746) (lf 9298077839840896450600) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 974919) (lf 1004392885984198664) (lf 974919) (lf 974919)) (lf 16577896691)) (node (node (lf 5704425477) (lf 92369177608216) (lf 5704425477) (lf 5704425477)) (node (lf 69823216705591) (lf 9150666019036560490540) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 127552476479496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 114248139091603013227069498)) (node (node (lf 8191075032088930599054) (lf 9298077831044803428376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455598217) (lf 139652204838996) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 114359142055956) (lf 7449944167) (lf 7449944167)) (lf 3522845))) (node (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288702989) (lf 8265096195010743402526) (lf 3288702989) (lf 3288702989)) (node (lf 114912858317001) (lf 9371846811632964010042) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127590573) (lf 8707908152260916215888) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 9371720687753653223440) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388723) (lf 102266124582956) (lf 16577388723) (lf 16577388723)) (node (lf 2023575) (lf 14966620196) (lf 2023575) (lf 2023575)) (lf 139104933028083)) (node (node (lf 10268893331) (lf 7822194189957278826520) (lf 10268893331) (lf 10268893331)) (node (lf 1144019871287656606) (lf 102266795671606) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980353237) (lf 6493992581253686394892) (lf 16980353237) (lf 16980353237)) (lf 139104664527069)) (node (node (lf 1008894837821472912) (lf 7527028273677414498334) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758980235) (lf 116560447045686) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 12751994942) (lf 1908841) (lf 1908841)) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 126456052375686) (lf 102265185058846) (lf 126456052375686) (lf 126456052375686)) (node (lf 8707854109071898132676) (lf 139650862661696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 93469494558756) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 9298077857433082495048) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1144046262788374758)) (node (node (lf 114909770817679) (lf 131951059927056) (lf 114909770817679) (lf 114909770817679)) (node (lf 4228341811) (lf 9150404810258172526636) (lf 4228341811) (lf 4228341811)) (node (lf 16711885001) (lf 6493884492663606050824) (lf 16711885001) (lf 16711885001)) (lf 17114783987)) (node (node (lf 10268876937) (lf 109961363914776) (lf 10268876937) (lf 10268876937)) (node (lf 1026937276964864197) (lf 136352327729216) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1013431976714764448) (lf 8707664920497642422284) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3539279) (lf 13221666949) (lf 13221666949)) (node (lf 11342749833) (lf 116558836432926) (lf 11342749833) (lf 11342749833)) (node (lf 131405532717199) (lf 123159530176596) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726091) (lf 8560081975002093977638) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 132504104607917) (lf 7527109343968265453608) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470204565) (lf 9372081008709192351820) (lf 134704470204565) (lf 134704470204565)) (lf 132507192074449)) (node (node (lf 3422773267) (lf 9150666003643397701648) (lf 3422773267) (lf 3422773267)) (node (lf 1024059) (lf 8265060173910305767468) (lf 1024059) (lf 1024059)) (node (lf 1810635) (lf 8781388844198808289288) (lf 1810635) (lf 1810635)) (lf 16712114409)) (node (node (lf 837756402512576650) (lf 8264979098121896673304) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729259987013) (lf 138552156323916) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 10738630676) (lf 7852564517) (lf 7852564517)) (lf 3522833))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703019) (lf 9371783745845017919518) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412305) (lf 9298023804341949300790) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623630630956) (lf 8560145030894435418160) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9961593089371192508422) (lf 92368640737296) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133603213631667) (lf 9150512894450206359592) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777875) (lf 14966390792) (lf 1777875) (lf 1777875)) (lf 16846315699)) (node (node (lf 954846693886673028) (lf 7822176175558769311768) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691405495) (lf 1490998) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389402717) (lf 6493893502061884063756) (lf 8389402717) (lf 8389402717)) (lf 16980598971)) (node (node (lf 8191210140077751713934) (lf 8265096191712208519192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7969930299079227113608) (lf 139653010145376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 792723705108496420) (lf 7449927719) (lf 7449927719)) (lf 3473695))) (node (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234853) (lf 9372026940224896368670) (lf 7315234853) (lf 7315234853)) (node (lf 114912858284177) (lf 9371873833230728282170) (lf 114912858284177) (lf 114912858284177)) (node (lf 8855504637150434525356) (lf 129757942218856) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44531361898505) (lf 105562780467216) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 136350985551916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 14966669354) (lf 5973385289) (lf 5973385289)) (lf 136905641205973)) (node (node (lf 10671546515) (lf 9371720692151699734552) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 116560447045686) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 8707601870102859120652) (lf 778319) (lf 778319)) (lf 139105000063196)) (node (node (lf 1315075283132653572) (lf 8855193846986918133790) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 59928551710789) (lf 138550679928886) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500738633) (lf 15570567272) (lf 66527500738633) (lf 66527500738633)) (lf 3424567)))) (node (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 113260301500446) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 136352864600136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063144) (lf 96768029491236) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446957) (lf 113260972589096) (lf 62126769446957) (lf 62126769446957)) (node (lf 942163) (lf 9298276015816687157320) (lf 942163) (lf 942163)) (lf 1144045712696983758)) (node (node (lf 97317584773261) (lf 6863008529720864587792) (lf 97317584773261) (lf 97317584773261)) (node (lf 34638576115755) (lf 7527109346167288709164) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 720657313366704136) (lf 761931) (lf 761931)) (lf 16577781943)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1026937276964839556) (lf 113263120072776) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1594336947366314084) (lf 129751768203276) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (node (lf 15637749897) (lf 138549069316126) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125297806) (lf 131956428636256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030800529) (lf 9297996775047603634216) (lf 132503030800529) (lf 132503030800529)) (node (lf 9002984002601856041108) (lf 9298239990318203011150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085498367919587504)) (node (node (lf 12013707411) (lf 9372080975723843518480) (lf 12013707411) (lf 12013707411)) (node (lf 1024045) (lf 8265069181109560524844) (lf 1024045) (lf 1024045)) (node (lf 2056415) (lf 8781397851398063046664) (lf 2056415) (lf 2056415)) (lf 2056315)) (node (node (lf 1279072873453092876) (lf 7527172385566955733016) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 99135754527527676485877828) (lf 131955220676686) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 91269397528596) (lf 15638241445) (lf 15638241445)) (lf 3408153))) (node (node (node (lf 13745036271621) (lf 3473761) (lf 13745036271621) (lf 13745036271621)) (node (lf 24741897609229) (lf 9150485867354883948574) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 9150539923744552026166) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639725) (lf 8560226095687728234544) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113809185431687) (lf 9297915697060171284496) (lf 113809185431687) (lf 113809185431687)) (node (lf 133053122240658) (lf 9150593959243499175976) (lf 133053122240658) (lf 133053122240658)) (node (lf 1777815) (lf 14161182740) (lf 1777815) (lf 1777815)) (lf 66528306159701)) (node (node (lf 116558434312324) (lf 9371702677753190219800) (lf 116558434312324) (lf 116558434312324)) (node (lf 140200686117047) (lf 1671244) (lf 140200686117047) (lf 140200686117047)) (node (lf 761941) (lf 747685508469276684) (lf 761941) (lf 761941)) (lf 16846315707)) (node (node (lf 106113677910161) (lf 9298275989428408090648) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560262142083443753096) (lf 138555109113976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 792727003643379754) (lf 15638257863) (lf 15638257863)) (lf 3195173))) (node (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292621) (lf 9150359772062875484200) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 8855446063959214129210) (lf 123709085556937) (lf 123709085556937)) (lf 1957999)) (node (node (lf 44533509398541) (lf 116557896908816) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282306713) (lf 102266124582956) (lf 12282306713) (lf 12282306713)) (node (lf 8120967257) (lf 14966718512) (lf 8120967257) (lf 8120967257)) (lf 1117027414004498644)) (node (node (lf 12282159239) (lf 105563317338136) (lf 12282159239) (lf 12282159239)) (node (lf 12953460897) (lf 138550679928886) (lf 12953460897) (lf 12953460897)) (node (lf 1827023) (lf 6494019602851450667020) (lf 1827023) (lf 1827023)) (lf 14093884496544902529118)) (node (node (lf 94569275629700) (lf 94568603549726) (lf 94569275629700) (lf 94569275629700)) (node (lf 100344827939109294114947140) (lf 112162668904506) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500509225) (lf 16375873652) (lf 66527500509225) (lf 66527500509225)) (lf 3211583)))) (node (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 138549069316126) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465414) (lf 131955086458956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 8781505953182282924068) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140957195) (lf 3277179) (lf 1140957195) (lf 1140957195)) (node (lf 62125695639569) (lf 136350717116456) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728659) (lf 8855365009061525962828) (lf 1728659) (lf 1728659)) (lf 62129856913457)) (node (node (lf 114910844559497) (lf 8855274904083629555728) (lf 114910844559497) (lf 114910844559497)) (node (lf 855786745484361882) (lf 7527172396562072010796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007699) (lf 747685508200841224) (lf 1007699) (lf 1007699)) (lf 13872496543863466164312)) (node (node (lf 221195) (lf 139648178307096) (lf 221195) (lf 221195)) (node (lf 13893181639) (lf 136352864600136) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 90169483231246) (lf 1925351) (lf 1925351)) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 129205167038635) (lf 7822239229252087496734) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523156041) (lf 136355548954736) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 96768432144426) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 7822104113566684741648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564830864) (lf 9150485872852442087464) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 729111) (lf 9150666041026793046100) (lf 729111) (lf 729111)) (lf 1085497268139327664)) (node (node (lf 1677893651) (lf 86871619387416) (lf 1677893651) (lf 1677893651)) (node (lf 35738356211743) (lf 8265096202707324796972) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 7674728314962298044424) (lf 1728667) (lf 1728667)) (lf 8389615675)) (node (node (lf 10551960982613777399822) (lf 9298059816646293913624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 96766955749396) (lf 16443547845) (lf 16443547845)) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964941) (lf 9150503881753393463326) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 9372080996614564446262) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091597) (lf 8560145031993947045938) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927828394321764490) (lf 6715389541134645952528) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437512780695877238806) (lf 9298275998224501112872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827015) (lf 1004393987374891044) (lf 1827015) (lf 1827015)) (lf 66528306045013)) (node (node (lf 1677910023) (lf 6862963498122637312024) (lf 1677910023) (lf 1677910023)) (node (lf 140200551866527) (lf 1966192) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 1062937482385784844) (lf 15101305045) (lf 15101305045)) (lf 8389615733)) (node (node (lf 123705863905425) (lf 92369580261406) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302214667) (lf 105565330604086) (lf 5302214667) (lf 5302214667)) (node (lf 16040911015) (lf 1062946279820984368) (lf 16040911015) (lf 16040911015)) (lf 3309867))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 109962437656616) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579089) (lf 9298059838636526469184) (lf 132505178579089) (lf 132505178579089)) (lf 69826438291535)) (node (node (lf 10035389090457605750792) (lf 138548129792016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16711688361) (lf 131952938975276) (lf 16711688361) (lf 16711688361)) (node (lf 8120901657) (lf 15972810835) (lf 8120901657) (lf 8120901657)) (lf 8121147507)) (node (node (lf 10330573011789929414664) (lf 116558433779736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11953940561512800755716) (lf 113262180548666) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 12986944728738600517712) (lf 93467883945996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718)) (node (node (lf 125355869642884) (lf 7379472335485979164702) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114897932) (lf 136351925076026) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 8560036937906308562980) (lf 132506789404841) (lf 132506789404841)) (lf 3408193))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 126456052383911) (lf 9371720695450234617886) (lf 126456052383911) (lf 126456052383911)) (node (lf 130306155323533) (lf 131954281152576) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 7674611236765148987428) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739467) (lf 3195253) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907596) (lf 138549740404776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8855446076609906966728) (lf 8265060189303468556360) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 140203907735759)) (node (node (lf 114908697059469) (lf 112159850332176) (lf 114908697059469) (lf 114908697059469)) (node (lf 136352328237208) (lf 7379517379178834346028) (lf 136352328237208) (lf 136352328237208)) (node (lf 15101272265) (lf 6051162634893771505672) (lf 15101272265) (lf 15101272265)) (lf 17114800375)) (node (node (lf 10805780631) (lf 139648178307096) (lf 10805780631) (lf 10805780631)) (node (lf 125908377247941) (lf 138550948364346) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 8781442889593360089100) (lf 123709622460577) (lf 123709622460577)) (lf 1148555359906676926))) (node (node (node (lf 11074117765) (lf 3408207) (lf 11074117765) (lf 11074117765)) (node (lf 15637749927) (lf 109961766567966) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 131955220676686) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960491) (lf 129753378816036) (lf 7449960491) (lf 7449960491))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124835161333628944) (lf 8264961092519480180776) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974726248130400632852) (lf 9150666036628746534988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850312) (lf 7822320286348798918672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9224227823600260169882) (lf 9298059827641410191404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 6272631650169745866760) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988130267224)) (node (node (lf 12550660251) (lf 7527109335172172431384) (lf 12550660251) (lf 12550660251)) (node (lf 1035941177416278150) (lf 123158993305676) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7852597349) (lf 792721505279934484) (lf 7852597349) (lf 7852597349)) (lf 3440913))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 128655344099466) (lf 8264979101420431556638) (lf 128655344099466) (lf 128655344099466)) (node (lf 62127843434569) (lf 139654889193596) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930605) (lf 114360618450986) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17043571204107) (lf 6715326490739862650896) (lf 17043571204107) (lf 17043571204107)) (node (lf 1378164162030911539) (lf 9371864816135868874792) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 581655) (lf 1004393985495842824) (lf 581655) (lf 581655)) (lf 16846332147)) (node (node (lf 117108257235091) (lf 6862945483724127797272) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705567) (lf 9298276000423524368428) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (lf 17114833147)) (node (node (lf 8191210140627843104918) (lf 9371864807339775852568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906181) (lf 131956428636256) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 127553281785876) (lf 7986815079) (lf 7986815079)) (lf 3359007))) (node (node (node (lf 110510650499207) (lf 3211625) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315267629) (lf 9150539910550412492830) (lf 7315267629) (lf 7315267629)) (node (lf 123709085573325) (lf 8855355991966666555450) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127393965) (lf 127557308317776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854093) (lf 1179664) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819292327) (lf 105564659515436) (lf 12819292327) (lf 12819292327)) (node (lf 9076798002143725928598) (lf 1004399485067329574) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664576213)) (node (node (lf 10671562903) (lf 8264916047727113371672) (lf 10671562903) (lf 10671562903)) (node (lf 1144019321196298398) (lf 109963377180726) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16980353229) (lf 6567779557548658819084) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703836)) (node (node (lf 1008911880453079192) (lf 7600815249972386922526) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15772278987) (lf 123157516910646) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642343) (lf 1044942876427747396) (lf 66528037642343) (lf 66528037642343)) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 105563719991326) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 112163608428616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 7674638258362913259556) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 26941055115281) (lf 105564391079976) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855446076609906933904) (lf 8265069196502723313736) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1080995317913796814)) (node (node (lf 114910844559503) (lf 136349106503696) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228341803) (lf 9297978762848117375020) (lf 4228341803) (lf 4228341803)) (node (lf 14564270233) (lf 8559919828922833928200) (lf 14564270233) (lf 14564270233)) (lf 16577880247)) (node (node (lf 14563877013) (lf 112160387203096) (lf 14563877013) (lf 14563877013)) (node (lf 954875284611965060) (lf 138551351017536) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1013431976714698912) (lf 114358605185036) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 15637749925) (lf 123155906297886) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 131955623329876) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726059) (lf 96768163708966) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 132503030833297) (lf 7600896320263237877800) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406084) (lf 9150539936938691559502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192074417)) (node (node (lf 82814444134824463330082835) (lf 9298239956233342550032) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 532525) (lf 9150503889449974857772) (lf 532525) (lf 532525)) (node (lf 2056413) (lf 90169080578056) (lf 2056413) (lf 2056413)) (lf 16712114393)) (node (node (lf 221205) (lf 8855274908481676066840) (lf 221205) (lf 221205)) (node (lf 57729259986953) (lf 139651667968076) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 6272631656766815633428) (lf 15906709733) (lf 15906709733)) (lf 3358995))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 9298023791147809767454) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 9150503894947532996662) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016382146554406048989228) (lf 8781505959779352690736) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365067) (lf 7822176171160722800656) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 8855392010868080934952) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827033) (lf 1004392886252634124) (lf 1827033) (lf 1827033)) (lf 9224480056519836713138)) (node (node (lf 116558434312338) (lf 8264898033328603856920) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691405471) (lf 1523770) (lf 106115691405471) (lf 106115691405471)) (node (lf 794717) (lf 7674485122781442850828) (lf 794717) (lf 794717)) (lf 17114816755)) (node (node (lf 88521357598865) (lf 9150666008041444212760) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560226109437932765320) (lf 136355548954736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 1062939682751217700) (lf 6912794663) (lf 6912794663)) (lf 3490079))) (node (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 9372062969021915398174) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 8855392020763685584954) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007368015970476) (lf 134155988795496) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44533509398543) (lf 109960827043856) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953510057) (lf 138550008840236) (lf 12953510057) (lf 12953510057)) (node (lf 8120901717) (lf 1044957720908464176) (lf 8120901717) (lf 8120901717)) (lf 139104664461525)) (node (node (lf 12282159251) (lf 1245208) (lf 12282159251) (lf 12282159251)) (node (lf 12953575601) (lf 123157516910646) (lf 12953575601) (lf 12953575601)) (node (lf 1040479) (lf 90169349013516) (lf 1040479) (lf 1040479)) (lf 1139548161054703836)) (node (node (lf 1315106069726691365) (lf 9150341752166807830558) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 42336231399437) (lf 139650191573046) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 1071986464424575084) (lf 66528037642313) (lf 66528037642313)) (lf 3506487)))) (node (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 123155906297886) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898083468) (lf 138551887888456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855486620552901755048) (lf 8560090981101837107236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672337) (lf 116559507521576) (lf 62125695672337) (lf 62125695672337)) (node (lf 679955) (lf 9372062992111659581512) (lf 679955) (lf 679955)) (lf 1974385)) (node (node (lf 114909770817677) (lf 9371765723749927010320) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911276715) (lf 8264979109117012951084) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 6493920521460625080328) (lf 1007709) (lf 1007709)) (lf 9372063017957968363702)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 134149814779916) (lf 1892581) (lf 1892581)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (node (lf 8560081976655523119240) (lf 139648580960286) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092566125265038) (lf 136354475212896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 134151559610406) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835717) (lf 83572547584016) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607889) (lf 9371783751342576058408) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002017000365523092) (lf 9372026966613175435342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8892402629997261095088)) (node (node (lf 12013723795) (lf 6198817661073102192664) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656265441324) (lf 9150512896649229615148) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 1826971) (lf 91268592222216) (lf 1826971) (lf 1826971)) (lf 8523849851)) (node (node (lf 1302559) (lf 7822320290746845429784) (lf 1302559) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 136353267253326) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 93468420816916) (lf 16443613413) (lf 16443613413)) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 9371846796239801221150) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192781) (lf 9371900852629469298742) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 114361021104176) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124972175) (lf 9371702673355143708688) (lf 113810124972175) (lf 113810124972175)) (node (lf 133053390676114) (lf 9371954888128416448552) (lf 133053390676114) (lf 133053390676114)) (node (lf 1728711) (lf 122607358967856) (lf 1728711) (lf 1728711)) (lf 68727329415253)) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 1687630) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369933) (lf 765699906978791436) (lf 8389369933) (lf 8389369933)) (lf 16846250171)) (node (node (lf 123705863954577) (lf 9372062965723380514840) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663051) (lf 139654620758136) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1062942981286101034) (lf 15638257831) (lf 15638257831)) (lf 3162407))) (node (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577771) (lf 1376296) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724066449) (lf 9371954898024021098554) (lf 114912724066449) (lf 114912724066449)) (lf 69826572574827)) (node (node (lf 44533509398537) (lf 123154966773776) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711606441) (lf 112161729380396) (lf 16711606441) (lf 16711606441)) (node (lf 6510288921) (lf 13959323728) (lf 6510288921) (lf 6510288921)) (lf 1135041812513980628)) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115624206496) (lf 139650191573046) (lf 106115624206496) (lf 106115624206496)) (node (lf 2089183) (lf 6567806579146423091212) (lf 2089183) (lf 2089183)) (lf 14093884496544902398014)) (node (node (lf 125355869667493) (lf 94568603549726) (lf 125355869667493) (lf 125355869667493)) (node (lf 100344237589254090412032012) (lf 113262180548666) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 6272640672762163413028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326271)))) (node (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 139648580960286) (lf 57727649128485) (lf 57727649128485)) (node (lf 100948774286038799349235726) (lf 136353133035596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 8560226089090658467876) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167489035) (lf 3391869) (lf 5167489035) (lf 5167489035)) (node (lf 62126769446929) (lf 138549740404776) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 9150512914241415659596) (lf 1744981) (lf 1744981)) (lf 62129722695729)) (node (node (lf 114910844690577) (lf 9297996761853464100880) (lf 114910844690577) (lf 114910844690577)) (node (lf 1126004372998078634) (lf 7600959372857044434988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 679963) (lf 792721504474628104) (lf 679963) (lf 679963)) (lf 1693419988264583272)) (node (node (lf 483355) (lf 6863008534118911098904) (lf 483355) (lf 483355)) (node (lf 15503794375) (lf 138551887888456) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 7674638246268285353998) (lf 1990887) (lf 1990887)) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 102266125508746) (lf 8264961087021922041886) (lf 102266125508746) (lf 102266125508746)) (node (lf 53331750412365) (lf 138554572243056) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930667) (lf 8560090984400371990570) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828891648401546) (lf 9371630615761105649680) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 9298059825442386935848) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 9298276022413756923988) (lf 680007) (lf 680007)) (lf 1990771)) (node (node (lf 5704425491) (lf 6715326495137909162008) (lf 5704425491) (lf 5704425491)) (node (lf 69823350956087) (lf 9150593961442522431532) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 107761266884616) (lf 2056395) (lf 2056395)) (lf 8523833459)) (node (node (lf 10551960982613777367054) (lf 7600977376260437671960) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035271) (lf 131955623329876) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 104463537258516) (lf 16443547813) (lf 16443547813)) (lf 3375389))) (node (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288703013) (lf 9371864810638310735902) (lf 3288703013) (lf 3288703013)) (node (lf 53331750363153) (lf 8855337977568157040698) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091565) (lf 127555295051826) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927828394321764486) (lf 6862963493724590800912) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544503480342) (lf 9372062974519473537064) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023647) (lf 1004399484933111844) (lf 2023647) (lf 2023647)) (lf 68727329300565)) (node (node (lf 3691192343) (lf 7379472332187444281368) (lf 3691192343) (lf 3691192343)) (node (lf 140200551833759) (lf 2031736) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 1098966279404814348) (lf 15101305037) (lf 15101305037)) (lf 8389566573)) (node (node (lf 123708011454617) (lf 6715371534432717832222) (lf 123708011454617) (lf 123708011454617)) (node (lf 12175328513094859710474) (lf 109963377180726) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16577781927) (lf 11812470832) (lf 16577781927) (lf 16577781927)) (lf 3178801))) (node (node (node (lf 7379454313395251101828) (lf 3506545) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 113260972589096) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353737) (lf 9298077853035035983936) (lf 132506252353737) (lf 132506252353737)) (lf 13503584176538450182222)) (node (node (lf 10035389090457605734408) (lf 139647641436176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16711688345) (lf 136350985551916) (lf 16711688345) (lf 16711688345)) (node (lf 15101272277) (lf 15973736558) (lf 15101272277) (lf 15101272277)) (lf 8523817079)) (node (node (lf 1261056275853262868) (lf 123155503644696) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11953940565910847266820) (lf 116560715481146) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 12986944728738600517712) (lf 7010555458514021908492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578889919)) (node (node (lf 1368103) (lf 7527046288075924013086) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 138550948364346) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 8781397866791225835556) (lf 136904835915977) (lf 136904835915977)) (lf 3440961))))) (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 126455112851590) (lf 1294366) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306960629957) (lf 136352327729216) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 8560054952304818077732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 1062944631225090188) (lf 139649252048936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8265082710607389065360) (lf 8855355999663247949896) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 140203773452495)) (node (node (lf 88520417992841) (lf 113259361976336) (lf 88520417992841) (lf 88520417992841)) (node (lf 136351657033880) (lf 7527091331768779194412) (lf 136351657033880) (lf 136351657033880)) (node (lf 16711950553) (lf 6124949611188743929864) (lf 16711950553) (lf 16711950553)) (lf 16712130791)) (node (node (lf 10268893321) (lf 100065759117336) (lf 10268893321) (lf 10268893321)) (node (lf 117111747289221) (lf 139650460008506) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764496) (lf 96766418878476) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1148553160883421374))) (node (node (node (lf 13221601413) (lf 3440975) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 112160789856286) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 136353267253326) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 130852890460196) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 3408255) (lf 5167751181) (lf 5167751181)) (node (lf 106114751766697) (lf 9371765736944066543656) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704738771093) (lf 9298276018015710412876) (lf 134704738771093) (lf 134704738771093)) (lf 132507192107241)) (node (node (lf 7674638256168252833928) (lf 9371873810140984098832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 532539) (lf 9371846803936382615596) (lf 532539) (lf 532539)) (node (lf 1827037) (lf 6493992579054663139336) (lf 1827037) (lf 1827037)) (lf 16712130805)) (node (node (lf 12550627475) (lf 7600896311467144855576) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 131955086458956) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1044923084413141012) (lf 7047258181) (lf 7047258181)) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 8855274911780210950174) (lf 1417261) (lf 1417261)) (node (lf 44535523123217) (lf 8264979114614571089974) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722466349) (lf 8781695107665167712298) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204103) (lf 6862900443329807499280) (lf 17043571204103) (lf 17043571204103)) (node (lf 1378164162030886930) (lf 8265069178910537269288) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 974871) (lf 1004399483054063624) (lf 974871) (lf 974871)) (lf 16443662515)) (node (node (lf 117108257235077) (lf 7379454317788934766616) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216672799) (lf 9372062976718496792620) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 134149546344456) (lf 6510321749) (lf 6510321749)) (lf 16980599027)) (node (node (lf 8191210140627843104910) (lf 9150512885654113337368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668971721) (lf 136354475212896) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274567) (lf 130851816718356) (lf 7047274567) (lf 7047274567)) (lf 3408159))) (node (node (node (lf 110511187370119) (lf 3309929) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 9150666011339979096094) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178595533) (lf 9298077849736501100602) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167116) (lf 8781713142954398154832) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44531361898509) (lf 100065222246416) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282290327) (lf 116559775957036) (lf 12282290327) (lf 12282290327)) (node (lf 1777753) (lf 1044957720237375526) (lf 1777753) (lf 1777753)) (lf 139104933028069)) (node (node (lf 10268893319) (lf 9150359763266782461976) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 7674584201973245181964) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139105000128748)) (node (node (lf 1008911880453079184) (lf 7822176178857304195102) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893197963) (lf 131953610063926) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755017) (lf 13154648132) (lf 66527500755017) (lf 66527500755017)) (lf 3227955)))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 109961766567966) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 113263120072776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835670185) (lf 8560081973902582349860) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672361) (lf 109962437656616) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609772716176) (lf 8855365006862502707272) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1144046262788374734)) (node (node (lf 88520417976457) (lf 138548129792016) (lf 88520417976457) (lf 88520417976457)) (node (lf 8254906427) (lf 9371765739143089799212) (lf 8254906427) (lf 8254906427)) (node (lf 16711884953) (lf 720654014831771656) (lf 16711884953) (lf 16711884953)) (lf 17114783975)) (node (node (lf 10805780617) (lf 113259898847256) (lf 10805780617) (lf 10805780617)) (node (lf 1026932878649892996) (lf 139650862661696) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1013431976446263456) (lf 127552744914956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 131951999451166) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 136353669906516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 8560226090190170095654) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751733905) (lf 8855274917277769089064) (lf 106114751733905) (lf 106114751733905)) (node (lf 8117540287063797563540) (lf 8855446074954330406990) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507057856721)) (node (node (lf 10134659219) (lf 9372026932528314974224) (lf 10134659219) (lf 10134659219)) (node (lf 8389140525) (lf 9298077842039919706156) (lf 8389140525) (lf 8389140525)) (node (lf 1810587) (lf 6494001586253917896712) (lf 1810587) (lf 1810587)) (lf 16712016089)) (node (node (lf 221197) (lf 9371783742546483036184) (lf 221197) (lf 221197)) (node (lf 57729259970569) (lf 116562057658446) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 6493992585651732906004) (lf 16443580645) (lf 16443580645)) (lf 3391763))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926672416811) (lf 7822320294045380313118) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395977) (lf 9150512902146787754038) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 104465416306736) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113809185431691) (lf 8855193839290336739344) (lf 113809185431691) (lf 113809185431691)) (node (lf 102266796662930) (lf 9150539916047970631720) (lf 102266796662930) (lf 102266796662930)) (node (lf 1777863) (lf 1004399483322499084) (lf 1777863) (lf 1777863)) (lf 2007157)) (node (node (lf 954846693886673028) (lf 8855193843688383250456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117051) (lf 1572928) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 81373255860236) (lf 6241820749) (lf 6241820749)) (lf 17114816747)) (node (node (lf 106113677910169) (lf 9298239960631389061144) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262138234951729288) (lf 138554572243056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 11007164452) (lf 16040927463) (lf 16040927463)) (lf 3522847))) (node (node (node (lf 110511187370117) (lf 3260783) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 9372080983420424912926) (lf 7315234829) (lf 7315234829)) (node (lf 123709085573265) (lf 9298113878533520130106) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298226494919463764140) (lf 134156257230956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175837705) (lf 112159850332176) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953510041) (lf 139649520484396) (lf 12953510041) (lf 12953510041)) (node (lf 5973385241) (lf 1062972119417978928) (lf 5973385241) (lf 5973385241)) (lf 1135043461982863588)) (node (node (lf 10671546503) (lf 100065759117336) (lf 10671546503) (lf 10671546503)) (node (lf 12953575585) (lf 131953610063926) (lf 12953575585) (lf 12953575585)) (node (lf 778271) (lf 6494001588452941152268) (lf 778271) (lf 778271)) (lf 139104597410012)) (node (node (lf 10773348923201055662084) (lf 9297915704756752678942) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 44535388872717) (lf 105565599039546) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 15839002732) (lf 66528037642281) (lf 66528037642281)) (lf 3244349)))) (node (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 131951999451166) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 139651399532616) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150634525732254580904) (lf 8707664933691781955620) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 35737416572945) (lf 123156577386536) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 9372081006510169096264) (lf 1745107) (lf 1745107)) (lf 62129856946281)) (node (node (lf 114910844559501) (lf 7084387473004291375120) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015911211163) (lf 9150422824656682041388) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 81372987424776) (lf 761883) (lf 761883)) (lf 2039929)) (node (node (lf 253979) (lf 136349643374616) (lf 253979) (lf 253979)) (node (lf 5302198343) (lf 123158724870216) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 792721504877281294) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3539285) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966965346314) (lf 6863008537417445982238) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8781650092016033906830) (lf 138553498501216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 8560081977201117233194) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 83572547584016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961228892078224) (lf 9298023796645367906344) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 729159) (lf 9372062995410194464846) (lf 729159) (lf 729159)) (lf 1085498367919390896)) (node (node (lf 7748434236364146507923) (lf 6346391613663047041048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 9298086849239174463532) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 8560081958509419560968) (lf 1728715) (lf 1728715)) (lf 8389615731)) (node (node (lf 10551960965571011592206) (lf 8855337958876459368472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877768) (lf 138552290541646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 7674638249566820237332) (lf 15906676933) (lf 15906676933)) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251149) (lf 7822338308443889827870) (lf 3020251149) (lf 3020251149)) (node (lf 53331750395921) (lf 9371954895824997842998) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 127555160834096) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 711647915559436422) (lf 94567664025616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1499191) (lf 9150666016837537234984) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 1310803) (lf 2023635) (lf 2023635)) (lf 68727597867109)) (node (node (lf 1677910035) (lf 94568200896536) (lf 1677910035) (lf 1677910035)) (node (lf 105015911309471) (lf 1736788) (lf 105015911309471) (lf 105015911309471)) (node (lf 761933) (lf 792721504743063564) (lf 761933) (lf 761933)) (lf 9372081034555501134010)) (node (node (lf 123708011454623) (lf 9372080980121890029592) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302231115) (lf 139654889193596) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 11409817642) (lf 16577847527) (lf 16577847527)) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 100066832859176) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 9372026955618059157562) (lf 132506252353741) (lf 132506252353741)) (lf 69826572574799)) (node (node (lf 10035389073414974177288) (lf 131951059927056) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16711606425) (lf 116559775957036) (lf 16711606425) (lf 16711606425)) (node (lf 8120901705) (lf 15571083368) (lf 8120901705) (lf 8120901705)) (lf 1135043461982748884)) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 109963645616186) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 7674611223571009454092) (lf 1826975) (lf 1826975)) (lf 14093884496544365527102)) (node (node (lf 1026915284316102788) (lf 6715389548831227346974) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 100344827885064449117683724) (lf 123157785346106) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803303) (lf 6494001601647080685604) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)))) (node (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 100066161770526) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 138552156323916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 114360215797796) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140957189) (lf 3416479) (lf 1140957189) (lf 1140957189)) (node (lf 11215908654132547092496) (lf 139649252048936) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 9298086866831360507980) (lf 64327135043605) (lf 64327135043605)) (lf 62129454063665)) (node (node (lf 6493974569610265067656) (lf 9371783738148436525072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004372998078618) (lf 8265042159511796252716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 1071944681372106760) (lf 1007691) (lf 1007691)) (lf 1693419988264583256)) (node (node (lf 3959676955) (lf 8264961083723387158552) (lf 3959676955) (lf 3959676955)) (node (lf 13490512007) (lf 139651399532616) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 114358739402766) (lf 1990891) (lf 1990891)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 128655344107691) (lf 9150404802561591132190) (lf 128655344107691) (lf 128655344107691)) (node (lf 62127843434573) (lf 139654083887216) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722712141) (lf 8707664936990316838954) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828891447050372) (lf 6346391609265000529936) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 32439284424723) (lf 8265060171711282511912) (lf 32439284424723) (lf 32439284424723)) (node (lf 974931) (lf 9372081028500401651824) (lf 974931) (lf 974931)) (lf 7852679219)) (node (node (lf 1677893637) (lf 7379409281792660979736) (lf 1677893637) (lf 1677893637)) (node (lf 69823350956063) (lf 9298167914032467279916) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 114358336749576) (lf 1663131) (lf 1663131)) (lf 8523833451)) (node (node (lf 86441664369572064459407374) (lf 8855355973274968883224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455614601) (lf 136353669906516) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 9002893894868871446548) (lf 15369543845) (lf 15369543845)) (lf 3391773))) (node (node (node (lf 79791760605864921497911300) (lf 3228003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 7822347315643144585246) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 9150485882748046737466) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057627309) (lf 114362363281476) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927828394254614662) (lf 9150359758868735950864) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282388647) (lf 1409068) (lf 12282388647) (lf 12282388647)) (node (lf 2023623) (lf 1044957720103157796) (lf 2023623) (lf 2023623)) (lf 13724936103172250681444)) (node (node (lf 2080563219) (lf 7527046284777389129752) (lf 2080563219) (lf 2080563219)) (node (lf 864796144299327646) (lf 2064508) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980386013) (lf 10738565132) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675347548)) (node (node (lf 123708011454609) (lf 6862945487022662680606) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893214411) (lf 112162400469046) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 855781796473192498) (lf 15503777959) (lf 15503777959)) (lf 3211569))) (node (node (node (lf 7379454317793297612932) (lf 3359091) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 123156577386536) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 9298113881832055013440) (lf 123709085524113) (lf 123709085524113)) (lf 140203907735787)) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711491737) (lf 138550008840236) (lf 16711491737) (lf 16711491737)) (node (lf 14564368585) (lf 16376389748) (lf 14564368585) (lf 14564368585)) (lf 8121147447)) (node (node (lf 1261056275853262856) (lf 131951596797976) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 117111747322053) (lf 123157785346106) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 7674638245168773726220) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310388927)) (node (node (lf 1324114368224616454) (lf 7600833264370896437278) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 130305886871693) (lf 139650460008506) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803301) (lf 91270471270436) (lf 136905372803301) (lf 136905372803301)) (lf 3506497))))) (node (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 1035927981128999046) (lf 100066161770526) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130305886822541) (lf 138551351017536) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803273) (lf 8707628904894762926116) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693858444) (lf 100066832859176) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8855378520966094717072) (lf 9150503904843137646664) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9372026984762366017742)) (node (node (lf 97317584773263) (lf 123154966773776) (lf 97317584773263) (lf 97317584773263)) (node (lf 1531963) (lf 7600878308063751618604) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 6272523563778688778248) (lf 15101272217) (lf 15101272217)) (lf 16712130743)) (node (node (lf 10805780629) (lf 102264782405656) (lf 10805780629) (lf 10805780629)) (node (lf 125908377182341) (lf 116561118134336) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 8560090967907697573900) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9408965512754617893054))) (node (node (node (lf 11074183301) (lf 3457359) (lf 11074183301) (lf 11074183301)) (node (lf 11879653541) (lf 113260301500446) (lf 11879653541) (lf 11879653541)) (node (lf 113813078204559) (lf 139651802185806) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 7674638259462424887334) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 7379535391378320605224) (lf 106114751766673) (lf 106114751766673)) (node (lf 134705007206597) (lf 9372062994310682837068) (lf 134705007206597) (lf 134705007206597)) (lf 132507192107217)) (node (node (lf 3422724115) (lf 9371954874934276915216) (lf 3422724115) (lf 3422724115)) (node (lf 483373) (lf 7600977387255553949740) (lf 483373) (lf 483373)) (node (lf 1810643) (lf 8560027915313891016712) (lf 1810643) (lf 1810643)) (lf 16712130793)) (node (node (lf 12550627467) (lf 7822257240352062128152) (lf 12550627467) (lf 12550627467)) (node (lf 44535120453701) (lf 136353133035596) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 1098966279941685268) (lf 7852564549) (lf 7852564549)) (lf 3490065))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 9150422816960100646942) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 9371783759039157452854) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792233005) (lf 97868346441776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789811215) (lf 9297870661063897497616) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619585683) (lf 8855364989270316662824) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038938879508502) (lf 1044957718224109576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577880243)) (node (node (lf 83572884127876) (lf 7527028270378879615000) (lf 83572884127876) (lf 83572884127876)) (node (lf 11732417495893935570974) (lf 9372080991117006307372) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510321741) (lf 720654015100207116) (lf 6510321741) (lf 6510321741)) (lf 16980599019)) (node (node (lf 8191210140627843072142) (lf 9298086838244058185752) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 138553498501216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 765702107344224292) (lf 7047274535) (lf 7047274535)) (lf 3440927))) (node (node (node (lf 84122371432581) (lf 3342697) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020201997) (lf 9298239963929923944478) (lf 3020201997) (lf 3020201997)) (node (lf 123709085573321) (lf 8855364999165921312826) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167084) (lf 8781713156148537688168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 26939175854089) (lf 102264245534736) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577388711) (lf 123156845821996) (lf 16577388711) (lf 16577388711)) (node (lf 6510288981) (lf 14966636582) (lf 6510288981) (lf 6510288981)) (lf 139104933028053)) (node (node (lf 12282175639) (lf 9297933715856727310360) (lf 12282175639) (lf 12282175639)) (node (lf 4362592305) (lf 113261912113206) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 8560027917512914272268) (lf 794719) (lf 794719)) (lf 139105000128732)) (node (node (lf 1008911880453030032) (lf 8264898036627138740254) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1053955576194228362) (lf 136351656640566) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 66528037642341) (lf 1099005863165591656) (lf 66528037642341) (lf 66528037642341)) (lf 3359031)))) (node (node (node (node (lf 80273610948740) (lf 3408201) (lf 80273610948740) (lf 80273610948740)) (node (lf 22542605918217) (lf 112160789856286) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 131954818023496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063176) (lf 8707655926492527198244) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605713) (lf 112161460944936) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 8855446071655795523656) (lf 696403) (lf 696403)) (lf 1144046262788341966)) (node (node (lf 114908697043081) (lf 139647641436176) (lf 114908697043081) (lf 114908697043081)) (node (lf 3959840811) (lf 7379535393577343860780) (lf 3959840811) (lf 3959840811)) (node (lf 9150593986187708924056) (lf 6493893499862860808200) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 17114783927)) (node (node (lf 14563877001) (lf 116558433779736) (lf 14563877001) (lf 14563877001)) (node (lf 1026937276696404100) (lf 112163608428616) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 843877) (lf 8781713105571002810380) (lf 843877) (lf 843877)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3424597) (lf 1006706695) (lf 1006706695)) (node (lf 15637815465) (lf 136350046027806) (lf 15637815465) (lf 15637815465)) (node (lf 8191291231262545068174) (lf 139652204838996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 8781695105466144456742) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 5829855753602429288464) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607913) (lf 9150422822457658785832) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834406036) (lf 9150666037728258162766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507057856689)) (node (node (lf 10403094675) (lf 9298275985030361579536) (lf 10403094675) (lf 10403094675)) (node (lf 1024065) (lf 9371864818334892130348) (lf 1024065) (lf 1024065)) (node (lf 1827019) (lf 8560036922513145774088) (lf 1827019) (lf 1827019)) (lf 1121531563521933528)) (node (node (lf 172045) (lf 9298023787849274884120) (lf 172045) (lf 172045)) (node (lf 57729796874249) (lf 123159127523406) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 90169885884436) (lf 15638241477) (lf 15638241477)) (lf 3375385))) (node (node (node (lf 40133852209159) (lf 3440993) (lf 40133852209159) (lf 40133852209159)) (node (lf 3020251173) (lf 8855337962174994251806) (lf 3020251173) (lf 3020251173)) (node (lf 62127843418185) (lf 8855392018564662329398) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 107763951239216) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365063) (lf 9150341744470226436112) (lf 87420906365063) (lf 87420906365063)) (node (lf 133053390700723) (lf 8855446054063609479208) (lf 133053390700723) (lf 133053390700723)) (node (lf 2023641) (lf 950356288330924052) (lf 2023641) (lf 2023641)) (lf 68727597867123)) (node (node (lf 116558232961156) (lf 9150341748868272947224) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 1638472) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 738678309214519308) (lf 8389369941) (lf 8389369941)) (lf 17114816699)) (node (node (lf 123705863954585) (lf 9372026936926361485336) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769480) (lf 139654083887216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 11141382182) (lf 16577798375) (lf 16577798375)) (lf 3178789))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292645) (lf 94569274638376) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595473) (lf 9371900854828492554298) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007367613317292) (lf 134156391448686) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44531361882121) (lf 113259361976336) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711688375) (lf 100067101294636) (lf 16711688375) (lf 16711688375)) (node (lf 6510288969) (lf 11811840048) (lf 6510288969) (lf 6510288969)) (lf 1135043461982863572)) (node (node (lf 12282224791) (lf 102264782405656) (lf 12282224791) (lf 12282224791)) (node (lf 106115691323553) (lf 136351656640566) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 8560036924712169029644) (lf 1843423) (lf 1843423)) (lf 2089087)) (node (node (lf 1315106069458231300) (lf 9371702681051725103134) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 59928551661581) (lf 109963645616186) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 15973220462) (lf 62129453998121) (lf 62129453998121)) (lf 3162431)))) (node (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 136350046027806) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197523471) (lf 123158993305676) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579047833768) (lf 97867541135396) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 131952670539816) (lf 62126769446953) (lf 62126769446953)) (node (lf 1990867) (lf 8265069198701746569292) (lf 1990867) (lf 1990867)) (lf 62129856946225)) (node (node (lf 114909770817673) (lf 8264979093723850162192) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001528610987) (lf 9371783753541599313964) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 738678308946083848) (lf 680011) (lf 680011)) (lf 66528440393833)) (node (node (lf 221203) (lf 138548666662936) (lf 221203) (lf 221203)) (node (lf 12027736546106405347334) (lf 131954818023496) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1990885) (lf 10738581518) (lf 1990885) (lf 1990885)) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 102815948431499) (lf 7379517371482252951582) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 139653010145376) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 8707655929791062081578) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 6862873421732043227152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080969475564863632) (lf 7822320299542938452008) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 974937) (lf 9372081009808703979598) (lf 974937) (lf 974937)) (lf 1085498367650955440)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 9371873825534146887724) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 96766150443016) (lf 2056403) (lf 2056403)) (lf 8389615723)) (node (node (lf 10551960982613777399830) (lf 9150485864056349065240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485861384) (lf 139651802185806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 8781442893991406600212) (lf 15906676901) (lf 15906676901)) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234859) (lf 8855355976573503766558) (lf 7315234859) (lf 7315234859)) (node (lf 62127843418129) (lf 9372026953419035902006) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823917) (lf 134152230699056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927820697673220230) (lf 94567664025616) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437512784544503578646) (lf 9298239969427482083368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728663) (lf 1826976) (lf 1728663) (lf 1728663)) (lf 68727597867093)) (node (node (lf 2080579607) (lf 6715389545532692463640) (lf 2080579607) (lf 2080579607)) (node (lf 140200551866551) (lf 1835104) (lf 140200551866551) (lf 140200551866551)) (node (lf 1024093) (lf 1044923083876270092) (lf 1024093) (lf 1024093)) (lf 2072701)) (node (node (lf 106113677861009) (lf 92369580261406) (lf 106113677861009) (lf 106113677861009)) (node (lf 5167996939) (lf 102266795671606) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 882802294725836848) (lf 16040911047) (lf 16040911047)) (lf 3227943))) (node (node (node (lf 6198790635083801870468) (lf 3457393) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 102265856147496) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 9372062984415078187066) (lf 123709085556881) (lf 123709085556881)) (lf 69826438324303)) (node (node (lf 10035389090457605750796) (lf 136349106503696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953395353) (lf 123156845821996) (lf 12953395353) (lf 12953395353)) (node (lf 5973286937) (lf 15839518828) (lf 5973286937) (lf 5973286937)) (lf 2023543)) (node (node (lf 1261021641035644936) (lf 113259898847256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 46734412161093) (lf 112162668904506) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 8707628891700623392780) (lf 1843297) (lf 1843297)) (lf 14093884494345342271550)) (node (node (lf 125355601207428) (lf 6862963501421172195358) (lf 125355601207428) (lf 125355601207428)) (node (lf 100344827939109294114947084) (lf 131953878499386) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 7674593222366639472676) (lf 132506789404873) (lf 132506789404873)) (lf 3375425)))) (node (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 102265185058846) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 139651667968076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255299691) (lf 8781695104366632828964) (lf 8255299691) (lf 8255299691))) (node (node (lf 3020038157) (lf 3506557) (lf 3020038157) (lf 3020038157)) (node (lf 11216124835161333661736) (lf 6863008542915004121128) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 102762974726248130400632900) (lf 9150539935839179931724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13577312605488510795824)) (node (node (lf 7674638247921714299016) (lf 9150449830861283524624) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126004372998013082) (lf 8855337969871575646252) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 10738532360) (lf 614427) (lf 614427)) (lf 13872496543863466164312)) (node (node (lf 10671579283) (lf 9371765728147973521432) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 113263388508236) (lf 15503843527) (lf 15503843527)) (node (lf 133056612319460) (lf 738678309751390228) (lf 133056612319460) (lf 133056612319460)) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 128654404575370) (lf 9297978755151535980574) (lf 128654404575370) (lf 128654404575370)) (node (lf 44535523155985) (lf 138555109113976) (lf 44535523155985) (lf 44535523155985)) (node (lf 68726792478797) (lf 8560145027595900534826) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891648401540) (lf 86871082516496) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 63225878470707) (lf 9150503887250951602216) (lf 63225878470707) (lf 63225878470707)) (node (lf 679959) (lf 950336496316022792) (lf 679959) (lf 679959)) (lf 111830139851395719213236274)) (node (node (lf 5704458261) (lf 92369177608216) (lf 5704458261) (lf 5704458261)) (node (lf 34638576148511) (lf 9371954890327439704108) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 8781695088973470040072) (lf 2056347) (lf 2056347)) (lf 8523833403)) (node (node (lf 88521357582479) (lf 9150503878454858579992) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107132035269) (lf 138552693194836) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 107762072190996) (lf 1892455) (lf 1892455)) (lf 3440925))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 9150512888952648220702) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192721) (lf 9298059835337991585850) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590605) (lf 127556503011396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 9297933711458680799248) (lf 1187857) (lf 1187857)) (node (lf 12282388631) (lf 100067101294636) (lf 12282388631) (lf 12282388631)) (node (lf 1630359) (lf 1062972118612672548) (lf 1630359) (lf 1630359)) (lf 13724936101522781798484)) (node (node (lf 3691241495) (lf 7600833261072361553944) (lf 3691241495) (lf 3691241495)) (node (lf 1144019871287689398) (lf 2080894) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832804045) (lf 6272631652368769122316) (lf 14832804045) (lf 14832804045)) (lf 139105067245805)) (node (node (lf 864779649745617040) (lf 7379454321087469649950) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15772262603) (lf 113261912113206) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 11946688562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337))) (node (node (node (lf 7379454317793767399558) (lf 3391859) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 792728653582860428) (lf 131952670539816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178546321) (lf 9372081002112122585152) (lf 132505178546321) (lf 132505178546321)) (lf 140203907735783)) (node (node (lf 88520417992845) (lf 102264245534736) (lf 88520417992845) (lf 88520417992845)) (node (lf 105565331456152) (lf 139649520484396) (lf 105565331456152) (lf 105565331456152)) (node (lf 16711885013) (lf 5239505895649074839560) (lf 16711885013) (lf 16711885013)) (lf 8523800631)) (node (node (lf 1261056275853246472) (lf 136349643374616) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125908377215173) (lf 131953878499386) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 8560081960708442816524) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555360443678942)) (node (node (lf 10847144912192706764806) (lf 9150359766565317345310) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 130306155323589) (lf 109964048269376) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 6494019616045590200356) (lf 132506789388489) (lf 132506789388489)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p26848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f66454882790f2209a7ebc65908f2103a7eac13f1fa71b5c7a74fd18c8202841fb4fcf8eb60fe27e6c7430f013f2e02a817c9f9304fc0bd4f998ada0d147cc4fc7869a0dca7e2c4f10a9615f27e1c5670dfa1cfc1a08fc18ee63db42be4fbf8902162a7decee1063d3a162ba83591d093eee27a8fb98bd61c827dbc46f08653ed626083b49f671ccc7af4fb18ab611d42c24faf80aa05e27d6c5b103e53eae2ba8faa9f331ccc7cc8e7c89b7136c2708fab86963a127bcc561095d3d6e2a58f5a90a71fdc3fe88a310aa1f0c4298f79036d081624a82049f533d6c0ab8857036e1f3640087cc9f4f156c23b85869f4b14fc3b34fa385ae1fa644687e89f43152c2798f5b02f63e7e4278f9d911a1eca7cdc7050e02167a7ccce951ebd3e5e3a487669e673ccc4504f958ae60d4c0e1853f0f013dce7b987c29f271d343a5859e9f2300840a3800d01793e3e24b874b0d953e362b9874f06b21e1a7c5c4950abe12ba7c4c495095d3e1e1be84aa9f0b025c08e4f83892a12aa7c0c85510a53dfe3de87b09efb3a640bd408182da0e74271407f80fe000c0404f7b8aba1d9a7a0c5fd1e813de625c857c9eef1c0c2b986e10dca1d0c3bf8f758cfa19fc2cf4f4b8ad63d2a7b9c8a310953d2e2be884b11461f0c4508f4a9eb315bc7ac4f718342032c0e04f4f89da123c7a74f6f90a621543fe4f6d90963dae45188a09ed3181c35c4f6781c206c27b2c7491ec7158c32c87689ec315ac37f833b0ee53d7e2b586ff068a1dca7aec35502de3a127adc4f30af93d6627f85590b113d162b78f449eaf0e641e7489b913a226a7aac3b71ea720b4407c89d101d20be446882e9ea3154424784e709463afc73f4f4f894605ec7a6c82d113a1ec27a5c1b7098a1dca7a4c74f0e063d1e2b9834d0f013d162828f3a9e8717343bf4f418e0615cc2fa859f0e9a19f43bf4f3f818e03e279ec6e10dca167a3e5c8550f951ef644e87bc9e7715742c44f398e3a3cde429885511213cd63e18f3391461fda798c7c311461eea797c1631d0919be2b7866e9e5b157c1be84ac9e5713e40be43e587ca3a9a3e9c08b1dbd177602e87d3112a1e5a2edc5dd0bb6138a794c6310d113c9e3a78f038e1e1e02780c5dd1e05011e78082e709c617740234f0184060c043828f009e4b22443dbc8550f6d3c8e04580b49e4316ac3084f1f8b5a184278ec62b011609e412040bf8126150205dc0bb000a02fa78dc62b04793c662dc86ec9e2f035401f84e28b07133426785829e2b1d0c3b34f138b9a1a22102c559095d011e02382049e23023c11f4f0f8ac21d9a786c00301a93c2e36282d0900b21244024a8b95163c261928a888c931a54324476d8d2a1db22d4c39d001d07ae2d481ea8c93186c3244f0789fa138a254c0290952053a782c3b90c253c0e02382069e0317742714ec180523b02333c6250ccd3bfe0d381a5001d3bf62b187669df7167434447898f1200023eec75b0fb93be6020823f0b32082277bc4070721101620283fb0a811f8644a87e08f7305f43cac7950f711db630d85c10c921644434889510b11d963b2852b0ed93bd62e686108fbb192414f886b112e1f72430c8950fa51f5e01585bd03ed1e363c687d68f2716443c988609de7010c21585d707453bc631386290a813bbe2dd86c503f2001c1684eed8c5608fa775cae3055e29ba774c02b0b7a0e32773c02b0b7a0e3a3f1c7d50827225c3f1440d882614a420642d38d8a0b4a772c02b0b7a07d2771c635012a090242ec78d10ba1642770c08f1dbf18c411f466f8ab213ec2c3466b8cd616543374edd8f423b6e45187c281b716d43b140d981b2002406d4ed98d8a1bc2736ce6d1cd53b5e22785eb1cc139be485899500aa30422e3c0310b8e07f2538ca710bde2c82565cad715aa1b5c5654e6d9cda1a547374ed5812a1502342c59f0d0219a21fec62507fa167c34283e69da7023c31582429da31bec3908ecf86d2222c44687fa8b0715bc2c1877f0a7610b230cc61913be29442f68a4e902721e44094ecd8ade140c23e858693d7288c51785eb1459186630c89eb0bd627a230cc5ef0be2299230bc6190b26185a765c29b12f9349e10a820d1a4d3b262b785050b113aa62b7846307ba10ba1e1c5711d510ee61e183b909c53b1e318868a9d8b18cc11f47538ea61d442cf4ec39d2207241e8c1a1001d0f2e1e884cd07953b0625485b9072118be317862d0a813afe4268ebd913a20b275dc55109423ae60d8882f1d6f22343df4eb58a9606c42bd8eb38f7a22744264eb187aa0fca3bdc57309c61dec2a04eab8a06119c1cc8ea71d560f3c1f185cd0c161a22757cb7506b22e72756c57107320f74230842e9d5715bc2338ea9873210ca753c3990ade119c2174ea58e9e1e0a751c56f08e2156c2c24ea18e921daa74fc3dd08113a7617d82f713d51a3e31882428d1b1a3c2cc868c9d3705f474cc7c311461eba74bc7731d2b1f2c42a88aa9d27138c388859e863718d42a04319863614fc18c4e9182d2067c0e44e8f8b5a183a746c65f0b3d3a2e14d8457014203da744c56d032a3a02743c6510cc2167a742c1a303853a0e27c871c9d030ce473e4e7f8ace139c2a2857c9cfb057c0db4e7b8a8e11541f94e798ace117c27985809cef151c2b384550af313cc2bc4e75811202342a04e7382620b42738c021016d) (q (ReplayFast.packedGroup 6 0x3aea433c5671d69217e0ce904890b713c47e148598ae23eda42ac5671f8902062ba80808c93168432448498426349a2e3c2170b8d06e62b681b88b03159c2c0441b8ad2106a251c48f0945127e247849e8aff159c2bf47738ad61dca0dec56d037906d62b681b4837715b40dd47758ad61dd23b8c56b0ee11de62b58778884315a4210441f8ad2107a20cc569083110762b4841c9013215440447a790aa1e9a3c5c8850f1520f644b883c908f225c44147d1912e1f42422c89710d5207643c881c8f4b21e43d2480b911a202a420c88d111520ee44e88409073227441c4791913a1e4240cc89d10311afe45186be8feb228c41d412b914604aa1edc7f507b5210e3fa8866900f1fd440347ab90921eaa3cfc8490f3d1d0643787408b2322542c84397912a0e5a3c4c8950f111fbe44a87ee8e8322643a046bf90fa1afa420c87f0d7d164642c8590907f217c2c8483d90b61642291c8470a4520ee42185229073211429144c7907a131a40ac841098d202e41d84c6901320fc26347ad9072131a1edc81507b50e5e40483968f57202c1cb412b8f5604aa3c8c7ad025500063c880008f171e2c00050a18df63fde39f819d1fed427e0af81b78ada06da2bdc5670af504ce362813305be0b427c3c4fd0abe3e1a84ec16303851dde2b587769d071bf47414e818ada3a02255c56109553d0e2b98f429f4f15bc7d3505b8a16416a84dc1dd1fd13cee2b98f3a9db316ec76c4ea58ae63a92365c4970d9504d624c81348b1715bc2c545898ade16222c3c56f0b0d16162b785848967125425944ad892a12b2258c495096110be2b8842e8b1b15bc2c644318ae210c2216c571085910ce2b88432886b15c421a47878ae61e1a3bfc5730efd1e0e2b98782838f15d40e341c18aea07020e1c575038507162ba81c48f0315cc3c047858ae61e12238c50308e140061aa9000a0171d0c805509986a23fca7c7c7091f1d3a8e2818ea29d2315d4748509782c2064284ac07f0c2e34d20e4c5750391424e1cd84e2a12306d428f841aa11f0e6423483ce829b002c0a64f9f82b615e6279856702fa3e7c2bc508d87ba103a3dcc7b910ad422e28486070e5d42267b8800ea10f3f8438e50858b361842255c4950dd612aa7a1c70d1e85420e37586e31ee942063a18f02a0ff19347ef507d8b9e185283dc5710732138a7b8c5751ee141e60ad8f4e88e315bc2ad84710b0d40362b3900c913f06547cc481f90aa207a419c833113d3ec62b78fb0901f0e5475883b3101e206283bcf5307613d6e2b38f5aa0eb3f9c38f50738196033c0074fef89f2155c7f7505d89f201642f8905c9d0b058c742457d8ace15f2838c6fd0e3941be0be8f250e4141b60e78f5c9e5f15bc0e78f2ea0d715b40ab81b68f8717b43e15069877a01fa833c13702ed3cce7998368a0cb04dc7c450638e8e1d142cf4811911a2042830c59f1e7a1c0439748018e863d8a3e0c8010f81417e2ae8fbea0bb40ec0be505b82c6072c0388190a0b315747ed50578bc21ada594c4391651415639088871143228c2b588a10ee5414e2b78f3a8fcb22143f250519e6e1c82827c73f0ad60d0437f8772a09b152c825c73f03360d0c7a5cf4b097212dc74b4fbf8ade074c7df504989e21cfc1a18f4aa08f1bf43904f038aea0d6c7815045815e003a250c48f0941410e2b785890b0a410624081dea07f154481ec13f1e9d3cd62b68f348f8715b41b487f70ff6228c44687c3111606dc81dc4c50e4140e63128fdea06f17b472a4b1f8bda17c458f5035872a0ed2819c5551ffd40c6351888b111a21d2817c1d91d993c3e3738f0e9ef313fc7bc502d852e0da23c7c00110921e3a815c54b032a3ea62b68fa89dbf0c640d38edea053055c0bd44af892a1584257502780e211fc091502580a605f2811c8e101422cba810c8d901422c1273ec56d068a39f27f6c5731fd9407e2858071024a048c04380bd004a00841e4901d89be064280dc8130f69404e39086752026223a419c855106534c630b8de88f5320043d44d299a7e34a41088d309043228c41050198aba05fe2b781cf0a0e16220bbc17f097205da80bc72f1f1e3d027bcc4951ef13e1e24a8f86a02b028421f80f69e5b125479650138d4221de43c8876a023158c32c8762a01f1c142fa872ea01b056c7d04f6f8ace3dba255c37f0955402e2b987030f013ef63878fbd1f193de63738f789f9313b47e44f6f9ede3f127dec74f06ae068c7de9000a0131cfc7fbc3431d2f15ac74b4eb789f23fda3d9c55501421ecc75b81b0a00f13e42ab848f027e1b5c25190059fce1c72801c6cd0ecd3fbe247813f1fdd40062ba816f034607227ffc0a103613ff636687649ff70f742a04fc18ace15243998fc09ff3153c4164ff782f63c9438e4f27869215bc793482d8e661bec24784eb0dae20b27fac551027e055c7a74fb59f6a1c6274bce97036d3fce3878fcd8ae63f327f8c52b0a5a0c727f7c6d709453d762ba8f5c9fdb0d5c7934f35836e3cd41b44feb884a03627c2c0c11f093fa62b78fbe905b128c4168833113a215444488a5113e1c643b886950eb93f9e75e88889fcb019c030800e8fcf228c3f34fe391121c727f0cf6b110d20de4518837098d3f7e384870d0b3d3dbe7b783689ebf14847af44af8a0212ba7eec6cd0e393f6e2b7847b0a0616123ffc8010ffd) (ReplayFast.packedGroup 6 0x25a438c845f12b205041a9874f0bd6179c2f181a3063a0aec31d851d0e6a1cdc2c888031fa118ee3ae86bf0c8218ec40246d39cfe214443b884f1f3a213475e88191096159c2a8848f027e3fbc25184a113fe2c2436986db03a2056c46e817908be014402a804d2386219c05080ed0eb61d641bc869f0d461fd440186210b8216428e1c51f032e066400088071fa33f441bc51c195ca254c8df82ef15c546fe5738aef237b04fc80651bb9672214a56fcadf15ca255409f91b9167a3f8c59d51b982ae466609f8852967f44bc5854adf95ca254c57182ef15c646647a48b3f23722b7a59fc157027e214c59f5199a3322c2c1948b00a333466459e8329162546668cc8edb10963d6a8dcc1951f320d148158b3ca36f14a42c24aeda1322bb28dac8411d0546ce045823ea36343cc42551af803e0e428d6d1930af946ae79b8e7ea353215c3d480f8a34f15142bd51a595de055c17c8a6f00a605f43d78edb2331468e7b98e7ea3431b347cb519f9d2a1dda8cec36d2015466e2a291472271466689c8ae0a32f13840e44f2580aa17ac79250bb82f201545914f5f9ed63b6c7af8b17033a42ea8cacf930efd464e19f819d10963b6c84f47eb8c6a025411f47cb8fd61fa43e59191914e3d7a8c7c02303f1463637d871ca31744a458051898ed216cc7e690390f05461e2d986f0a30b3cdc7414805907e20141bc51838e9e0c728c0c7330df61d7438c86950ee145fe2f68722a26b031c89a841ca2fb031c59b517b818e06d2894c19d22512ce60ad815711b207444fa4961a2f625842798b38a2f713b427389629f3f014c7cf4e4f9c9e12746dc51798b6a0e328b7c5eb09ea1bec1ea83950cea10648b78824a2ef065473e51759042106a8b9c195036d0e8e1d184e2a19b031c86650b782be42da418c49f10620fe28b8c54d1d6220c424f481f903e22aa8b7c8410e4145b640588a6a27b44f40da516b80860e8a8b4c59b0dd9459e2dc83889b2319046c851658f9a224a759ceb30af9458e44891619f0215f2361c6c30dd9457e04380b4a2bb1d3c3c3515b873210b28acd0fb1099455e28e83f6a2ab3e042bf507f8ca641fa8a9c3d50fe9454632c84790d710e2e012838aa29f16e41c74d27872a349a861c54509ce11341bb90c2a29b034400750c9a192128a8a5c38f0b6a103a8a4c5f1208d21e61ca8878a23344643b54e9f88ca3a7a8a3cf730af54516381877ea2870b24365463d8c7a0fda8a0c6ff217d0f6e1ed8000a27f209c428513d8986106a89dc6710876349a89cc33f033a427a89bc675083e107426191358a3e06d2899c0a106ee203a898c7bd036143ee05090faa25f056c7e4489586fa2252896c82711521dda7aac3770a9a3d542505005a00a128a895c6710ee144a61a1906aa24f1b342515125804a0e32419c8330eb920262b5815b0dfe20244558770a24710647ec8770a243055c06381791f3a439288fc4c50af1447627081c2a2373f1425150e389ee1b34259837521c60eca88cc53b082118360ab84f907aa031c0da87c70f9221047ce882702f6106c09b84c11fba3e22301c60d0c060e3285bc19d216d445e39991038df6440a43cc0c710f1445605d910b8c82442a889c4f706ee04fc863851f10d544461ac910ca21f01e40058146a21b1d3c3c0510b81423642884c7330ee1441e0bd9105898a1c72881c6750ee1440627c815b21ba3d3c3d886cd1d7a1d8c250853b06ea102287fc53b081e43f62048025071d43ee2aa87bd103206c428f83f2a1f33d340bb50f78a3a1dc287ac5210ee543ce76d8f6b1ebf3d7c73e50f1898e204c1da488389f6220a431c84510c543be2f086b2a1db1ccc875c6fb0ee13c9686e8f25208d43a60d181c8a1cf00340a350e58f8e209443c50e3898605f2870c4c30765437e39f90658df61dca317c6cd20c910a6317842907cd403e80790630ecd0f861f0840aa1bb056c0be50db8df63f0241ec83d10c5436600f838a9f6b17ac7da487f8a0a16320b8c17110fd433e867882aa1af14142c24eb98aae04fc75c8feea1ab055c0ca81b49d7f151436b8e7f1d7e127a869c54b0afa0654868c84b219f3b6c0da50cd83623cc679881b4a1973db42be50c99d7a21342be50c786ee12841f88831903a20c2862c1fb0465430e2508ebd109a15ea83bc54d06ee41dc25050bda17a1e1a860c169001d42fe3998772a17b19c420f50bb867e06da85cc5b907193f9e7f3849e8deb0f7421646ef8dea165c3774fe389da1b5c2a784a31e9e3af42628fe2a16f1cfc19f8e96a16b147c20d50b38af63afc2514f539ea60eca858c837105542be2ec8208a15b18bc34550ab8c721d92854c7430f0522762aa813f1f920ddc44e50a78f1e20fa852c70f0f01428e2d7838ca1231a5420c50839f3a210427c903b1f91412627c813f1fde3f167a681789d8717ac1db43b190820ec476183750d9a12ca7e1c63104813ede01585bd03f13e8679b85809d8717ac39143b1902221042f583b109821c8275dc7430efd3ad6841877e9a4f0f5420c48a380520e3244ecf4d0941226633a8418912f16bc1c4489587320f1a446c01b003e12b2445c171007b00f4271488587063e0a441c5590b0921fe0b5800e90fb0fc420c8821102d21e62b490908d0b189434248538ace3e821fec56710a5023604683fc90df15d4761486b891e))) (q (q (ReplayFast.packedGroup 6 0x3ec421b846b0e6e22f44fc89fb13fa015489947378bce07741bc45e7a0b21574276813f03aa07742a885e7140627d44fc874302b63d3c44e86cd202227ea2f3c1570bce1f0436687371e2a2c32339cae3027e1d643df82ef0ce604fc2a881571e9e2ba436b8aea8f7f1efc09f8551100620b44ff4803827e15440ab8f4f10061b5c5824803832a2c247cc8b428f7f1efc4f94759900e23644038803100e2b7c3ac4807900e2ba44f98b3716722bfa403c13f100d20b6500882d13e905460a8895291bf228442543db9ee6469a0a8cae307b646fa0a5c151000e052a46ec9fb22522c4246ac4550142219a416c15b1fa519ce57389fe857b0af457242bf8e860d348c48f9680f3001403c42bd95c60afc3398953105a07740ea82bd11aa15744f886fb032a055c80488d70f821b347cb8ae091ab2354177896491ab23743ddc4ed027e15742a8815711aa1f043668f9705de2c5449a912916421eec3e3482d95da0af2339c95315c60afc15e81d503ba20b433948dd85de27fa416c56b027e154446e882d15f9237615e88d985de2bea3e0c157032a13b409f85512236128c41588351db61f047b381b48ce72b8c33988039402280c793832913ed1eee7ce8fae8ce72b8c0ab81950ada13b409f85510ce61d644b08b470e1e0d443c087850a561cc433887bb1646117402a85eb02f21ebc3d887b51db61ef443b81b50362038c35047bb8aa2123c2818ea30b0a2cb423380a1166a06c41ea87f50f751d6646f88e11e4e2c2a339c4ed027e2b8c33982ef0eb11cd636690aa857b1cd415e89528e6f055c09f8551225e3d3c3d786cd1db63e5c89c8f15162d179e09f855111c222c47a742bd83aa077415e837913ea056c276813f0aba15442f389f7209e1cdc45345e782b6200c7cb437989da04fc2ae8551032a055c2f388d906f22c0c02a911b02f21b347ce8f970f8e462a46cc157032a13b409f85510dfe45dc1a287c51d2e3af439890030945179e46c86ff1cfa40243e288db1d7a449c7cb42bd8aba075415e89f514061d0c8ce895d13fd0af609f855d0aa207740ab85e712b623743a48743161a0af47af87ae91bb055c276813f0aba15444ae837916060154801911a86f3055c0ca85030b0a0de423381b111ba2c1a4aec4ed027e154437e90032009256e27688d911c21bf480288b18e86400a2f3c15709da04fc2ae85511162179c58489351642015488d81790d9a1ebc7cb8edb22722c5249ac1950a063a8c2c28b2b08ce02848668b3291bb031c79845e782ae0654276813f0aba15440ee850521ae46742f39023165e06c443583770f762c9476d846722fa06d2458c1dd11ba4674470473583aa077439a8957126a065445889671f3225a44ae8ea312b6257c59d896492bf11742b6815f091e13ac36b86fd0bd61c644438edb104220dc0da887907260304754895e92bb22c44b386930cd644544ae4b3b9e920ca44ac4b3989da3d248d24b3791be23847a48b0b8652236a39ac13f03aa077439a8807900e2b7c5734b05961644bc74c917695cf3f8c5004adf95d625860ab81951d723fbc82480e1219d201e7f188de8e6b07540ee8735100e2d0c4ff889f1611201e276848f0a0a1efc50089f50e66201c2ad8ea30b0a27e423189fd0cea0e544044807917a2804349866b0176442c4fd47bf8a0a13b409f8551032a055c40381b10e6e1efa403c195100e055c05083791f3245dc59687c71d463e7485d4379a042156c7518585160610dc231805506f22c1a403c8df1f32236239ac4ed027e07540ee86730e6a1d665a1832916291cd627681d503ba1cd446b91a50652280239ac4ed13ee469446d46738d2619cc5a188dd13fe2d143a7834d0f02133c39a866b0176442c59547358ab63a8c2c28b21086e118c02a8379166519ce34985051e922d1c4708a030bce19ac81180bb1b222cba2f3c55b1d461614592843708c6015459b8379872a448215fcae5057e254a04cc0a101320de4000c80700010afe57182bf07b70f6c0e882eb14de2bdc09f8e7f109e3e740bb805311ad0f6e57b813f10a6055c4f942bf8bce258415f895315c62b9c0e88e7f109e3e743ac813f0e6a0af42a8884d1d7a128c36687bd1096159c0bd817702a613140ad815502b201441ed8b010e92068c1a5831f03923c44315876487b73dac2a8848f03361cfc0d887f50ee2028404c86750ce60f6a4b1c08f1df11d6689788d88e6b39fc2a8813f109a3af425186cd109e3e7440c81d10e8605ec3b3815b1672158c22f90210eb2219a15fc1e115ee255406f873515c50af68978b0c806f0d0439f819b0dfe15ac0ad813f0aa2123c0bd87af0f621f9c7b588370f7a3af416b82db0ef206c425082bd057e00dc2e58673013a02642d390a6900b16ac3b248038d9a3d3a3acc51f03362c047cb87650ac618e481083f716091cde7ce817a8e6b04fc8dd46db82ae214a2f3c96115be47042f38ae48da705f435fc793009a00022f3cae30bce1b4c4b18b3d167604fc35f86d711121ec488346d39cfe212c426884f1ed6210457e889b0aa21afc49a89650dae460419489691f7a256235fcebd1fde2bea2f3c5e712c62cf459d863b827e3f8a2f3ce7f109e3e742f38b3f12cd179e73f884f1082213444d8ebd1032212c7b58551091e1b4c49a896512ae074436b8ebf23021bf445883290946) (ReplayFast.packedGroup 6 0x2d4a8dfc6fd145a230449c8fdb1f6211ac0ad84f914462894513817b014215542b483950f5e1ec441b87bd0a3606c2898c7c50142155489851bb886e26145f28a1d11fa13e43c78fdb08d605ec5ed8bdf1f3a0e5406390e4a35f13e40bd51ab806e469627d85590b113c9627c8f248c5f13e43178e82a347147420c462f8c5e05ea40fc3d50cea0fdc40f877090370fcc74188411035467e27d855922fa1b147399186905b1bf441651339f0644cc7c4519d8e121c347438768a32b0b3c36486c70f01462e3a787810e120b4418e9189834607828c3c6ed0b7212b28becf891f0604c4899c029028d449e295852d063d44861a2919f22ed3f86399871d1fc21dc288ed0630d854456050845101e9432627e8f2ca0e7115c0508d7c9af706bc6bd4f15847e18c431586b49d6b158478a4c3580420094256498fa156263a614cfbd038130863a1907f1d692d1e2378c20931f41cc1e8483f9d8a3ae47e684ad1f121d2c1c386ec87a342ac0e381c502da0f423c2cfdf0f0909f6011827c806f00dc41f898f05f230cc61482eb17c6100c61a854f0dae2d1a41fc83f05f2263c17590c89e8f1a0c1ee86b7085a17e430084dd232920fe41f8403131e2d541758f46907f2d5431d898e8c7f0b142e382d8813713cc2be404f889a152427985670af205ec00983ab009e0eb441b851709260fcc1f8863f013620fa7a3d1bd17d127263a78f46931f0be4201803705ee0bac4ca8991131e26144cb89c90dfa444e36b91ab0e39442e1048232a20f0bdc4b5440385ee100c4b5510183a243fe1a58372a1e3068c0e250cf89a2137c1e64403880600dc5ab440385f20bac20190c9a1922f9a866c4090a764042864c15b233230b284fd1a3213d3cde7418b339e6e3d6a201cb5509e62ccc175854521761b348de813f237228747ad884d109e3af47ce9083094205dc2f083ad06ea012c5ed83cb1b520dc40e88db90eca23f407687351a9a100c5ee50c78742034421750c5944a10ec51350c182b63e743f4817d05b6012c86250bb827e151427990c8a16316743784b2b80e62caa855c19f02d2070a853c5452191424623f8124a10f0d2c0e2507582d23eaa824c2d1001a08fa746c6251d1940f62b190238cc61da239ac4e70aa21154050857b10ce213428f88191d7a0fdc39a84a2a043198c2084099813a026279cc6cd1e71402621284889fff006405b4ffd87aa10727f1c2d10639365632d8768806f0bdc4b58d9505d607543c7803716a936d62ae8fd292b70694168478f82b6055c50e4037827e154424782eb05ee0be45998d9506e20db43c784f903ba07540bd8f4f0f5e1ec436686d71db61ef475e84a112b628744608a310aba3e5c3b28fd30ece287c5198731033600dc2b587f5036228b41f586591449256e17582f9166636541b8836d03ba06540da81b112b623f448691770aba3f4c487495b81c636e23c7c1dd03aa2654616878f145e242c4ad8551027e1ebc3d881951db61ef40da81b1018e039405080e3184a306c2318db492b7056c4ad4fd39f9a1d0c3848767230e1da27e8c6c905a13ef60b690c09133113c1ea839511313e8e22783d52122431a59fc55b167d2cbe09f84ed032a2cba7bec46d0b153d9e76285891ebf133c77cc4d11f293b16296852b06a6447475cc3530f0124962b5856912493ade32d8ffc900f156c4034e998a0611f42c64ddd8ad20e548784d9596aa2ccc17b8d4712d5364627590750945351e09f8da89a1b15445a3c15b20792d160ca906a9687196c3b24b3f88ee162a59ec50308f6163259dc4f900aa437259cc6fb200d2cde1ca90b0966b167433448318a9a0ddc4184b3385ee052a597c15f1efa427a576c39515d92cb613f8ed3050d2cae305847f07952c9637e86fb18b12c8e32d828696432c8412d824f04ce35c2590cb171ac209546ff4b17849209846af414d80060532588c027161f16ec0fc4b0d86820d145044b0b867e37724e4c4f113912c1e32d8280960b055c7be906a95fb00a41c84aed80aa44824e4c4eb09f22722574c3c50776138a573c5d10b9e138a572c5bb0de12b8e40c83f6900b16b44024adf849e096c71c4a3d8a8a117c501c8df0af509f62db827d03f128060ab815b17d60d4c50e49fd8df61bf448949fb82b605ea4fcc9f5185d27de1bb84a093eb0d145b449f18e66421c3b949698e3a259e79b857a92cb1bec37e8c5492c313e44208f9d0e4213140bd495f863a3b1418c495d800a08fa4adc157147924d6235858a91c309e477648dd8a2a144c74b48db854a0a1a46cc2390b3d22f636b854f200920b60ad8eb6900f11d42c548038a0616223dfcbe70dae2fa23ddc6ff1f46229a3c7c995225e2f9a04dc09b0f1d1d666a38d0d01da365239bc45f0afd19ce8c2857c82a305445724379a35e0f1a0a8c15112a50af682c855d08ea196487f8f6282a32b8c0a881d503ba154415e813f09da2be4339905906f21cdc45e89f900aa1d647fe90f909451d662a886390cb227ec050845122251cde82c855d027e15440ab8aed0f763d3c0ab819509da04fc2a886cd1f2e179c46d8b0f00aa05e43b287af0f62196476d87bd1ffe23722f3c6fb02ae3fda1bcd0590aba13b409f81d503ba15442f3873706f227d44ff88bd13f2056c02a889d13f611d432c91008e6f41642ae84ed03aa07742a8850521ae)) (q (ReplayFast.packedGroup 6 0xdc4c78069054608cc01382bf895a133c7ca42af84121c342ec878685470ab401b82eb00d200ac1c28025070208cc0928209090619fc3c1429d83de0ab40c98b5709e6013c01b82f905d62f9c50e83531eb6214c4c7884f026e000c03488410e3a1c8436685e10546070c296853f1f1212cc267802b05390a8e00184d109c212c47c4802b0a560a7611990af0f0d07be1758b4905f22d6c156819316ae13cc01b820b16be40340f790dd1f3a30820f7c0df093600ce00986fd02b613cc2b3854b1e6e3d6c09c885b1096213442787e71ed6210439085a303de202c2e28033075601743cb87990f360e5c3c48847108606641ec85f31072445c39d86de83df0d9428c84910ee233bc0f787df0fca1e3431f41ef8d320a8a027c19316ae0fcc605804f11ba2d7a027c2f712d6013c0c98b57057e15241f98c0b02be1bf427880370afa212c4278edb10823e7489c871d235e1b3409b8b45066a0a74317852b1f161e0c01b819316ae0fcc2788c0b0dfa057c15f85490afa213c7ce817d10963b6c5a28335009e44e414e862f0a561e0426e884100961c842f08b51055e07bc21b8453075e0f3c60742af857e1d5c15283710cd62b743238dec853b133c27e87810e9e2fdc44a8bee83df302c01b819316ae0fcc27886fd02be0afc2a4857d109e3e740be884b1db61f9c8d78b45066a04dc42087210bc21c7436786d50d9a44e417b83650a561e0426787090e1a12c40f785bd0b3e18c48938b4a83df012c009913902be06cc105823303f60b6409382c50fc21f3c3ed81ef032a373470e8e11036a078408980e7053a02946b5404f83262d5c15f854907e6302c0af86fd09e200dc17b82af0a2e20042bd884b109a213c76d881910823e7438e87210d9a1b5436791071e8e46bc2958137168a0cd43c08783099e19f42588b511fbe0dfc0278b4e900310dc37e84f10afa213c42087210bc21adc3418b5108762d4a28bc4f10abe145c4008f470af92006400898d088211244c488b506fa2caa28bc55f02be1bf427885670af6212c427882110821c743668f871e8e2624400898d072a202c28b8cf3083611e406388b49e8f057c425884f1db618bc89c84cf168a0cd43c08c258e9e2d2a400c4651e8d0afe5ae82bf184a200461281931eb62d5a46ec15f0dfa13c41a288dd1161309601b85611816057c1f986fd03262d5c27882f713320d1461288dd0af9309637e884b109e3dac420904f0e3a46844c348b1a36215f2400cc0b10963b6c5a2834516bd0afe605819316ae0fcc27880371002151c15f857d1162213a15fc19316ae151c01b856118160fcc27882f7057e46b44c34801806e158460583f303262d5c17b8c2513160afc400898713261bf42789139112a1f1c4c488411fba3e1a612cc0b07e6064c5ab8037116230864278f5a9163158442088b11d0530363b48c210ecd302e1758b489207394c0898d8491af0cd4815462f90823e74317489589e211647d08fb8905b13f47c38f2d0d9a04dc416467389e215243ad86728d3b13c43e38edb1082212c390869d0b01206e571884c809f1794027460d86320c740d3823e87e70be45ad43e5886e115422f845b0892306c61c8c11184a0ede30584fd1129064e17c8b5b006e46ac441843703ba07542ac84fb05ee0bac0c98137095a3e241ba86cd07ca2874460893902b613e41f98a2d076e288c7518467144a289c050855507aa206a1f9c4371fb63ec42358a23144a406c51343e5832a00dc0c991ab05f20bdc17583f312d607540ee855909f604dc25683750c1a3e2436683e51cfa459474143e58ab213ec09b84ad06ea07747c481d50c1a1b347418883086e156427d84ad06ea07740ea860d11c6057c1db84f9110e224476d87b7227206d40be80c1018e039c07083e5184e119c60a43e583ba0db41b88d850ab213ec7c484ad0b72220c0128401016e0e341f28089233e2fca1f9c2eb05ee00dc8d581d503ba156427d8193026e12b41ba860d1f1216e4441843723821f1440c8c0b12123f6c7d8846b12063ba41c689050aaa0f541f983f1004a029431c88db11ad302e3e38f9d0f8a20640af86fd086e303460584f523763f2c4c9846b131946ee3e488270f8e15b48df4c0d886e3a8c7ed8467183246ec6114c0b886e303c7d8846b181630348ddc0a10aaa3ac2306c883086e13ec2ac898511fa13e43c7860d17ca3f6c7d8846b17b62f745ef901b80aa02842aa880e8c1b220c21b84fb0ab20edc5ed8ea308ce2f743068bde876f13e42f5805502fa406c1db4193806e46ac44181dd03aa0be417b82eb2376064c4c28a1d11fa1e3c8d781950f5e1ec476d87bd036a40cc0638bdd08c62f7a0c9c693110610dc0ee81d506da1bf48e188c11272056c27c91af0f5e1ec43da87951ed61ef44098893032640cc5128ea308c6288c4f58a2700aa40d20c9c93909f21a4c44181930a42066c50f919f14661c843b889eb0cea119c513519f8ab2467a8e1c1952385467e15f874f233e0c728e1c88303ba238c0af86fd238606d4063896b235e1ec43ca87bd112640cc5a88ea308c63eec60651c38f8e3e748d787c9104e1f143de87c70ada10dc819898b1d46118c4c4898d09ea46fe06383951016145c20d51bb910613ec2ac91bb237e25ac0af84f902f61ebc76d81952383057c0da91c1018e238a8e0cb5908d6) (ReplayFast.packedGroup 6 0x840a7417b8b9e1c4a09ec4f10af9000617b800112d501a63a185611819013e2b086530dd61d8a026c5470af500ce1a9898e800301a4471819316ae3d6c4278f9d00d200cc279804f006e0be417b82eb0002056c429817d026e01345178e6f09fa3cb460d80a1054612c4256852b0a5a158461f832917f20d2c83a8f0b063901360c98b5709e63d6c4278f9d0002056c0be805510a604dc019804f006e3cdc366804d046612c4268813c809b3cdc2798f5b109e3e740ad817d00aa214c09b884d1032288c27e882d009a28942b0845502f628c2119c19316ae000479b86cd02b6214c09b84f31eb6213c7ce817d006600dc11984d11f160b6404f80a101da2bcc1528dda85b3064c5ab80011e6e1b3401b815b10a604dc11984d11f1600cc2798f5b109e3e740be80690547357405d8025054a02dc6ed808701ce365a119c03703262d5c019800109e63d6c4278f9d02b605f402a8841208e178479b86cd0dfa214c09b8069027a3e2c7c4852d0386070419a836b218200ac0d78d5d010e02da09ecfab0a96133c27e8bef10b63e5460a400183262d5c019804f006e0be41758be7143a08cc16c8bdd00020dd409e40018936152c7ad884d109e0b645ee8001026e215c3d48841054614b42b08be906f62f6c02a91150af203040a981c086f73d6c4278f9d108213cc27e84b10d9a1c8c38e83290bc213145eb817d1f56012c867400181421ef400090fa85b33d6c4278f9d102221042a584f305b108ce21b845f08aa116c2248be517ba2f6c1db8bde8067013c0c98b57006e0be4175837106da00cc5f38a1d03a223f4119843708be115422d844917ca2f745ed8bdf0c161adc27e837d078e10ac75642339eb6213c7ce88111082152c279823317ba0b662af82d9054604dc8d78177098a015438e8bdb0d9a3e1a16cc4f306ea0df45ed805521c215e2151c4f3095a12cc27e86cd17b61c7402a911e84673d6c42b87a9109e210442687bd0a9613cc24d80a1027a0dd4000813704661b3438e86f70df62fac88687810e862f5c14ec32917d100067ce91af036225840bb815502b206642d2805100aa0002119c4b3096214b426884fd03922f6c0608055222904f60508f5b109e3e74420884d1032152c27990fb1cf60fe409c813d0c3a0f5c31c82330d9a1d943ad8be884671c8c38e85a1098a170c37c86d28067013c0c98b57006e125417c82f702b600cc517857503a2242c14e83e50346152c7ad88530af2213409b8e6f103213f47968c1b014208cc7c484ad06ea16e473d83d30a821d24361423380660be40278a2f03a2242c0c98b5702b6214c09b803705ee0f942a585791cde13f47968c1b01423d6c426881900960a741b6837105d615847f89127187e05ec15184b11e161b1400680071d221bb405b86050b7616cc11988db12c50a8e25383811b26082604580b682f702842a586cd09620dd47e7404d82b613f4416862f144a213c73b403382b60db41b8819316ae13cc01b849b05ee0bac1058f371eb6214c034829d0d9a213c09b81e1034621047ce904702fa1784025804d0066243c3a78ea52316443418f86310016133c3868fdf041212c42de8232809b064c5ab8f3709e63d6c4278841208e168c0ad8f9d02fa212c37e83710ace082c59d804d02f6117c22480f319de20dc2e287ab10ca17ca0bdc19316ae3d6c4278f9d16760a741b68371006e0d940bd8b4e800300041bd41fb907a17ca0bdc84f108213cc82385e11d061b3437e815b1f3a05f4025817b026e213440c884b0fce082c27e8f2d0c5e12c47f8912706ea0e041bf82bb05b207ec11981f9048a09d45a8854b0b46028473d83f91b0a187434d87dc853b056c034819316ae00dc17c829d17f223fc7ad854b1e6e214c426884f0d9a04dc40c8f9d16762fbc27e8f2d0c5e12c45f8856106ea11540508bfb0ce60fe214ec36d03262d5c01b82f9053a3d6c4258f6b209e3104193832915f630fc2b08fcd0e86467214ec15b00d2064c5ab84f3006e1bf414e8f5b109621344278f6b103221047ce904f0e3a46bc48786cd026e152c59d8c1509fa3e1c31784b1183e15841ba845501423f3c621429d83262d5c599819316ae13cc37e871d0d9a00dc75a81ef86522d72034c04f00d20744502406983de1dbc156819316ae13cc01b82f905d60a740a984c502b61e3c50081c3038e2f9c296853f01a6033c4c78f5b055e01a442788410e3a1c8436685e104660a8c1cbc02709650a7614e86f703de0bac17c804f057e0d4c0c98b57006e263c42981371df220fa15fca2f0dfa287214ec19316ae13cc0278567006e0be414e82bf145e152c79b8f5b10a61b34426884f026e20644208f9d0e4243742f0804b072e13f48478f870962289c8628a2506ea06bc758439794460eac66a880a857f07bc156803705f20bac1a982bf09a213840b68fcd072e0fcc4c780690a2e08cc10482af0b261b0c7c480291f05145e013802b09590fce76281ee872f07bc76281ef06a600dc4c783970b5a0e1c7c14397806e0d4c7e682f9072e00a47c186c31d710e5e1a9883e857f07bc1a982ad03262d5c01b83970462263c1a981c701a6070c29f82bf070a00941c0812509061aa43c142bf857e04dc42943d98c1e165434542bf86a6070c29682be872f0bac0f78353038614fc0e380cf055e034c29682ad0326)))) (q (q (ReplayFast.packedGroup 6 0x8f4121808b050d100e31585b704ee19a21f9c275004602f2167d09908060c12151c5b50b721d92142ca970bd62a32119c2330436085410f8d208467129c10e82111a59036e3a1883f0b2a402c3c18fcd0e121c3406d82a3006e12141f9828504661d9c3b28e8720fe16d4167430f861e1832253c4a71a49183670882671b090c3e12d82611ad50b3e01b83731f9a1374267900b21321e3418282cf031a0f32119c7430466165401b83731f9a1c3426e84e1099e1e0c80590990b6616e43b48db50f1a0c14294852d0d3a06341e6830f0d16123421782cf05020a1c0458f0d016d0b3e7e687090e861e0c80590990da60b3c421860d0b462c822bcc6f10ec912164028f75076d0fce3848ae50c7e1d92142c2a301b63f3438687090e861e0c8059099050a0fcc74382810ed218c4045852d0ac6090c18e878d05a2001c05b43f3a01642643c686d287cb0f94124825b1c090f96706824f1c690c2e1858d7f04b6359a185c26704c23832142c28505471584376428581b60a147e6870d0e121d0c3c190990dda0c2c1518764861f1a0c24286b88617189474382cf1fe2384c6c385a304ce0c2a151d00b0ec21bc41438595059e396a06dcfcd0e1a1c2437b8743201620fc1f283f30466036c74382a50ed21d9436682a30aba150c5ac8b5b16a22d5c229871e85471d9436687430ed215742a18fcd0dee402c1518b590bda2d6a151ca97151e2a642bc8a9481b7036c3d242338ac6197c3b440db907e0f941f987431f9a133c06d88050b2a0a14386870909c21e0c8059099055a20f4537868b04661bb418282cf1fe20c3c151830b163e01c4847430b9c7639641858ae0859f0b44167800d047e449a421ca6f163e29c45a047a5907e0f941f987431f9a133c06d884687cb20fc2ca8fcd0e1a1c2426e87430f0609141f28e8d20fe16cc3b3852910861e9405d48438e860f942d985951f9a133c06d85b71086258c70482671af1258e12a824f1ad521be12a824f1ac921966ba82671c05210e3a187670a5209147e6870d09ba1e0c788823f0d16022c2178843108f100c15a4843823635741338dcc87cb09142ca82851f9a1c243a1878321321da43b285290b76210c1f29049061d0f96893919507c9210e7e6870d09ba1d0c3c186d305661e963d2868a907f3f3438487430f06402c7ef86250ed21d942b086f0907b0d9415381d702a11e960808115085d15e6278845312d10c3e30685a28517139c859428585160a1418783f385522b72187c6ed0ac20a141f9828b1f9a1c248058add0cb60a045728764850b1bb42b0840307e63f34386900b076e1e941428309061e38fa142d00b1f9a1c341db83f30dda158c2ae85610a860a2c38484dd099e15e461c8c33185a2a6457d8c1b09ce17bc2298e8718221d9437885b90b760f341e382850502012c08c80970512242c2bd80fb105b1ea442b4579a132402c41e87a51f9a1c341db83f30dda158c2ae85610a5a0a2c38484dd09c2133c3a18783105a2be454b8e870be21d9460786f10b7216ec1e683c70502046480481c90af120b637685630aba15842a1828b1f9a1c3438486f70bda29bc5498a8f152a13ac2298e870af63ce43b247a5a0163f3415d86ed1fe215742a186f710591a760e681c287e70aec3768ff10ac615742b085431f9a1c3438486f70e861e0c80590990f4a0dcc3c68037060a073441f900b07e620f441685790d3a242c60d8c33145e30b422b913907b7139c1ed469d8bda276434e8a948af330e44848c31183230ac4218a2c87e7402c2bc83f317ee24246188c19185628b45f2884388aa13c48cd483f8b461a3c32d808b0eca3dd42dd82868af31a4c1db883f121628bc5f38bf90af22a6241fc83f1512276454a8a870d3b44e419f869d1c9920fe22d8bf5120e28ac5f18579853215e23d2c2bb0dda3fc42b1855d0ac2150c29487430f063f3438687090dee137427084cf2016426414485a3054e0a9413982a90d1e3b1c1db87650012001404786f10b7221bc2178437091a0f3402587a48e3f13c44b3871e907b2f9c54385ed17c91e965a4882d0f4a28bc5168a2b08b62762416cbf917ee2a2422d8bf48f4b44e43e487a511c62d44400c0a101f51f762a5845a8dbf118c2c2428b85161bb2339c1db20a5170e2dd81f2876f2014308428b864e158c2ae856107e60aec12286df1f9a1bdc805909905161e3415682b317ea2fc454485c317ed0a2e84c900b0e861e0c15d82450dbe158419386d30ce60a2c7e68403048a168c122830506e20edc3d5cd53049e353a145c0371b0a23fc1458a888b8717b422985c28f37008c0f8478d86e6075c37cc03706091bb67e684cf0e861e0c8058fd30ed2036c81c46df8e861e0c76f831c8da73f3426a84cf0e86402c2b980bb0ac60dec7e946c380020c12354c08b1f851a6e8a381b48ce7027c47f463f8c4a16dc7ef40db8ac21bac06d8f828c3b42645a446059c2235ac1328e228b8b35746f682591ba90c461888dd48b8713c47d087208b7b259c39045a38c6208f22bcc33f1c91129e10b8df488b713c42f690510af90fce8058b5a87cb0f941f9825304a236221f9ce1504b2358a1f2ce3d1c0209ac6b943d7801a053a1dbc4e1099e07c400e802703210dee73a8c3501690b667c1814e85472c545848b0b13fd08ce0e380d30d15064e2db81f28043) (q (ReplayFast.packedGroup 6 0x1fec093c8411f3a1fa43c88e83235e3cac16b82db0d7a049c3ea4c55867a0ce462a47e397860a5c53e47d5858a1f8c2e344138faa104c16251178e1a1e1a75fcedb1ed63afa1e1c469078544563a18d9480e701cc1e7510780463ea287ac4e31fba1c4c7fec5931ff94386786876aa00b13ac80250dd84e619aa86bc03901a9424603890909173252402b88b8a1833dac3bb4bdf8bda2f7a4d3c377134d42de71e88a4a1670f541ca880b0a4542c61518388a14b009c0fb47cb8f960d1416b50a38e3a221c76d8f6b21ea41aa84bc05317bd41fe0138fcea0ef1c443858e86a0df2b9c79040458402080c02285daa09313ec10290b919a92cd604a8242873b0e7469643f98b2e2cd21fac3f50a220fe27a3c34d1e8e162281cc6930bda0a12818c3bf214540761399126a03716dc0fb50138c561992804c5ad22d218427fec5990cc93fe601c807686a30d448524aa58dfa1bec5524c578dfa315a7f3c15722f5132e26585409fc316cc2da84b29fbb165c2ce86649fab17641194fd3887601327e7c5b703f1034606881228173022c05c40cd819a45327e1c237063d3ee63eb83ca9f5316ec0fb4fa797920d0c5be4fa38f8e46427d0ce3904b638227cac7c71f3a365a7c9c3a108693d9e3a187689eaf15c41cc8d2c9eab193c2cf4c578df6315a662ccc507953d1e267910c87d3226c75e855309d61b5c24f83e91c793ce621884350732123276ac5730e9e3b5418f4c2b8dae30aa1f4c3e90eb93cb60ab8d969e1b16548584f078dae38d23b9c7730d453be6001800501a93b4628184671ead228619e88a109723b4277bd0310e413b1676d8f6b1d891dce43888731ed620643b98edf8a26455a450c6fb067a0da479a87f70a422282571c51f15c53b1619e8ebfa0ca14848354337866e3ccc6b14eb99db63dac0dc852120c92f7e27c8bde9d6b0f541ca8e2e9d2b383c1278e369d1b15cc24a85610e8639d273dc0a9015a003a73bc5010286425a737c5950b32185209ac161026901260b280489cb3064c0f985bb0ec53936266901c9c930e740244e3f879e0f242d783909c7b123c2a688388e471bec809471b8e3612dc3914e3b8cea1ddc7ec8ffc9c6b153427585eb06ee3f9c391483389d620ca032c16500ca0642717c6fb0e7e19d48914e298e1e1c241684e15899a161a709c56b1ed620dc28c90649c1b11b42c384cd09a210bc29e81c09c0b15344fb4e018bda17ac4a24dfb8a9622c26fcc6fd08b536d637d8fe09b2f13e48124d9389f245fa214c529085136262748f549b0f13a483b4cdd8c5633723b6c78d0ed91e9622387a4851715141454b1784b62c5a41dc4e71d7d1e4627c90468927124c3c8412b892604aa248c49110751b7e2ad86de8d3b058c34e43f381160fca6bac08f047535ce363859d0b361a2c36487869ad715ac7fc4d3582c634d266ac4fb19a919ce28386729acf07547b34d658aba435a255c4fd0955358e39f833720c9354e2ab8fd49a7f076c8d24d35839a3eaa697c70d0e123e4c7ba87829a5b12547834d298a8210a6048842890fb0f5443e4d2188aa0fe440e88de9a0f068c2ba87490ac6150267ac1a3038133be39f8418903f10f440f4ced89f615647c1486f90de34a410b821d1bf533ae282855b0b1120ce36b883299bf14fc3b4486f9a7e38bc1078e1e909307dc119c23319be21246fc82191a5d2196437886499d30d0c3b98ce7898a06da672c24f1a0d0c5618a854099c712141404ce18e921da240ec81d10a1337e1198d351c1a083c71443db87b606da66ec2730cd105ce0b984e299b70e542aa84f706ee04fc2509077105620847d148338a9e20cc2514cd98ce217843584cd58ab212b2316c5cd0c5a167a666c5071e75332e7ad8f6d209d332628985211f51331e663825b04d233b2663ccdb04c6337a662c0250b6a3bda606c003000a0372470c08b11c12f6e5ed8c0c9987166411f49ff8a6614c42b9857513fe0c72660ccf104b6338264cca6f19ce33c41068213042a33846648c0b19e93216045823a9907008c0fa4c8199c233a41238cf09843174c101436186c20c7260dcc1b199a096c6654c1b84ce098466d4c0b8b6208b400e81f4844b08946054bdb97b6331c10c8cdc97b7086c5ed4c0d99b6331410e8cea9817174c01d820697bf055c8374bdb843e33025a0c675176917662ec820296670104100464b8c96338c662820f19b5192e325820d04263302325ccc30432336230dc61b0c952cae1948b7c963f00ec1004b15962a2c7c66c821b19c92c7e10a820d19b92c5666d8ceb0422338a585c5310a4a3652584c67514f52bce74a877895c3275c53e8a8514ea23745404a718dfe42da2e4c0310b9107fe01881fe940315c42b9868c93ff0b8c1b045c98b9207f24b3c08f0d1d258e0ca854b0361237e27391a6908f1ccc46f857e9087141c2c4483f8c5609cc788483d8a0e07647d34831872a110420d476d8eda32142208c988f1b114c3c647a5887a110c641478d888e1164640476d88761134646471f89fe15843738f828d031a041cf842c8ddb157c1ee84650caa0e0c20446d389d220c232fc4ef0b0118fe2d0876c855f010415744b582de0d3c0e881c68833111c33a84b50ee212dc260857b227e106225ac8a91156209c7c08419096a15ea306c67511321bfc89644a78a02019c0a28190890b) (ReplayFast.packedGroup 6 0x31544b28af702be3a247d1865b1d2e1f344208519115a20548778395168d07a60ca84f50a962154425884d1db63dac40c8e8917d62bbc37d833d03d63d2c3bb809701621cec5ee844d1dbe18fc8b1405b85e201bc0ba8ccd00b630c49018be480b71d0c19584f505623d8c02d8be315ee3a2432d87c70eca2104366907080b7376c1b38d1f09ea0e9406f81e900b606bc1d68d5d1bca0a8c89241e9832a2154425884d1db61ef40dc8f8512c506de0db871d12d60eac5af40158bd637a4349820b0e2a08bc11182310456376c6e78d1f1b9a0a440188015100a07a430787cf0b7e21840fe43d990963b6c744896c836f1c741d291e70e2a1d0c0db86930bd60f642ae8de90b1f3d0c7418e8f0ec50f661ec871d036e479c3a1858f064a17942f4899c8bcb06548d78b6a8b1f225437b858e87b31c740db85eb0d26479c3a183a50e2a1c3c2f2855d0b1637a43bf846d1e860f622f2c71d23ce1d0c0db870f16ae163e2f5819509ea215422c8851207621dc19a87870ce2473a0dbd1e70e3a13d40db858f0aba47ec19a91a51fd21d0c0ca897d0ece41ac582813f0d9a1f1c8da8c4e8b1f47ec19a91a51fd206547f6897d064a2c1409f8c6a836f06dc38a8302836f06dc7f691d4836f21544258edb1d12163c5b682a123ce0ac46ed885510963b6c744884f108206541b3902b036e255c75b91048b1f1c3c8f387431fda1e0419a92108757055c27a856d0df60cf476289f7110e1ebc28d852107561c821d8c45909ea15841d841ff84d637620f6cedb08b217920f5c06f0562479408e84370182197c75c884a80b7082c6f4822b044637346e7801504b600c402d87970f3221843e881eb03da47342c781fe87573cac83283ab22d91796425865e85430a8490c871d0bca1c741d28715054234c22f4c6fd1d1245947dd45e58bd62a5a150c2a123ce3fa490c8a7c85431c5438e92191e123b4434980df150a152c0ca84f5067a3d2c8b18f6f0e7a1cec2f485e506560a8442e87dea17312b485c8f889e133c2490cc71d074a1c542f88d310e3a13d42f8819523ce3fa490c903b10aa2d5a81dc84b109e3b6c420903b036d48661b3832b15ba0aac6ed5217864a2e128b0d1610ff9458e37d90550e42144c8b150558df6415290ac32b16862b724fbc15709ea15b437d8ec5067a3a5c44387af20d614643908f2b13ee1f1a909c13f160948468159201864a25ba6f1c5eb1bc5269e4d389a28e3b480438e520f852e3cd2906cd1f1b9a083c6e7471d8e3a2d5a905c11d024a11a406e4ed19fda0c0238ecb4f0e3a482c42a884b1db63b44906885510963b6c0ca84f10a1601c47b781b9036e0a240608153024604740c88437012e04dc433520d9d120cf45b94ed190aa21343de884b1db60654285807102ce064409b8963012e46c4768520ba3ea3fb442a884b1db648267448b489da33dbc76881b8a40f142c0a291d6a40b0b242cf441b823a049406084370835480e7448f7310a9228614b85ed11413fa62ae8fe88e3b1c74900d1e70aba3b345a751ff9fda0c0a8fec32517dd47ee79d84cf1f9947e636682048e3b1c745ab51f78dc6450a8eac32517e91c7638e896aa1df1bec3bb87210ce243ba4a9c32b12a5255e1958956a3330304756513b8bda0a5c350471d969e47548fa8b5f23ce21540ab871d211f46645aa471d89e2055c4278f9d02fa012c81481371082212c41087490ac213f48648f890d9a1c7438d86f709821784847902b066a1e1c5a8913b16a547d61928b4aa35f3a048d787c69c2b11cc70a4ff3866a3fca8f9c1af1ab947c632e82ab050d0ece1ca8439076547be0208206a3db39dc00751eb8bda1bf482851e98b6a16cc7c151e7a38e2d32414c8290f9a06d2039c4dd099e182c03951e580de0ac40925149870a102a74dc1571d3606d2444c44f111144fe27a914898cb06544354c5f98be44fc632514ba296102a6d2cf3516e1355e30b8de71b4a06bc24e8d571bc610041c54f358672057c79a51e3852e2a0a8f0c4770cdd477e2c88880a3bb2ed406388f8926b24d40dc51af82ae46ba8e0c5072381476e09387c6a3b330d405b51d78702223461a85170059160e2c1868308d614a4295842d09ba1dfa693c4391a4d4756278833d0df6055c7628cc92397212c8e58e96a39313c48e44e158162049237ac55b08c6385437a51d388fa19ba8e8ceff0a810e0e1c18ceca39f0d9c35051cda0e2221c4488edb1f023a048e5c5150af947262a4857c92d313c44b451058972441278cc4ad1e323e228e3c32f16b9471623f86b89d973b2c45951c39fda2dc28e0c4810b1946fe09f896aa3630cf45af51af8dfa0ce409351ad852a0da28d5c6fb08b5469e3d48834a3432a9c2f68c5a873b05941ce519f8e22424a05cc27501710d5e387835722b946762da83889da30304768519b855642428cac39908d238fa8c8c46b1105462e1198a6ea2ff140c2338584a2d317b438d4ecf9d9e1c728abc63507cd45363a985409da30a2408e47918bd61e4261dc6d716a9081627d8204985730ac61d49f78756202a444c54d0bd627dc6c38ebd098222247dd437988ce0e6428183791da144fe1bb8c6ca25b1fec1b450a389f21bec19e90a2926b3b7407b45838d0611ac49a85830b0912ee25d8838a18f11b4863511f88da19ba741c5ab0c1d38f61ea8e3c8fab))) (q (q (ReplayFast.packedGroup 6 0x10dc08184dd09b20704068455383ae07dc1538381050201c428581910082053c09781311c2a2bf4006849905da465409b85770aca1bbc1b983350aa611fc3278e3f07960f9c2cf84d90bc215047c7873116b613c482a8c2f1ff622f462145538c2219941e686290c4e13642a0438183ae01c41538e150a1606440208afd029e003424c812f02620124176800b040e07dc8ca8279070211fc2a945bd89ce179451745538d6a18c43488fc704850e0613c809703ae01c41538e150a1606440208afd026e0bb42bb861104660f2c1e684370206137426c81c107020efe2a9804d8a9616f40264381a0c615e4068c2ed0b3a1b2c1f386cd0a82150c068828b1599034627889690dfa17944ed404983ee075c03882a71c2a142c020919523360a1c74786110c560f341f3859f0cca137426c87450d961d842a0404183ae01c473b8495054e38542858381012e02b40548e7b0b5201940b2813705ee0bb456280d10956158481d8ec10092219c32d8041077e392482380c113ae29d40af82be877f011410185d317b629ca020c2a70152142c03881d700ca02b40b282f7158a158470a84ab20763b04433865b05da474c24a804114fa0efc8238bdb0089219e140876b1d421d1c121404182ca474c03884950a16048c0209047152916f6278819510cd11a627885bc81a303445ad807103ae39dc1c08e7b00ca04dc04b91d316ae13c42f242bf832a3cc44b140d196b601c40eb82a71cee0e0473d80d10a1602b405485a905ee0bb404b91d3092a385402482bf218a284a15fc07101a2142c51f847f079e17845098a1909e215242bd884f10820afc39040d188d2034251fca2b0a9601365128a3f009a0f545134a3f89e228fc5338abd13d90136278804d109a20641fb86411459279e2a589630f7a21342bf455395b22afc5648ad515a2154c40d40498aea033c02280488703075c0388e77054e3854285919b023a279c17b83811d1e023c2d48ac5050e18ac332837f1ffa3c841e64ac58fae07dc2d883cc957b47ac026438180e2142c1c084a7028a12c480490ce8d370654278854b0d35279e03881d7054e0494234847d086e04748cd8e150a1612ac2b09207018239dc24a82f705da07dc143827f1da6023c69a8fc7001e0594020904714ea2a04552906b13ce2b4c55e8acf158a0d1471d506b93ae13c40af90d2a08f192c8378232a07701c428583c9079a11fc08186110ba6012240dc3d50876190440d857ea073074c76647998f3220b641680f6884b1d3c40a83dd09aa103c212915ca047406c14181f09ff71bec37e8bea9fb306249064fd7803a0a162d881f680bb40e414285f1181d0046017801101c201727dacb2d004e406c0fb82830b2a3e8e04782429e23001406b46059e2218127cfcd29232d0ed625c84c307693e4e27e91d69f1718cc1204f8590423dac20e4f73826e47e27b7c5010abe461c7c54f43885a10c41d080d4814f020c0534f1184b609a41338d809e131d0c7bd42db8dfe0b6a706c63304791e662a384550afd16062b4854722a5148609781468a2b125424b86f2883f1b0c181441d883e107426090f689bf034c70681d30a5214b421784df038110862248799109614542c041bb837606e426184c50a3e14842108fd90ef13b462b086e71f2d375e1bb8dd69d8b120443f4ec38c563c4275fc45307e13ae62a5885a9053152c2be479990423b6c3cc45818afe16042888828910b1ba427f88848df31be41814e0d83a63832214c53d0851151627385449c0b1c2c8a14b3589d23812032c50b00c918d631a8b349d6710f48b7437b892a0dea74bc445237521e62228878913b13b444e4ce989da446a407c439101d336e21e8cda81f30a642f780f9076a03041c984c1225610d265ac19d1ed63b6c39f8ce8968f057c5a34c4d996a43cc6264829897220a228ac5150afd20a606388290839339e8798d9a80e71424303872f00e60bfa32ac6550d711dd676d8f6b0eea1ddc2908ce69d1f0a0c80d827e9b37212c2bf4d4b9ee615fa55bc7492045232e4658055156d03b66a580ed1b353a0e24c849705a134be8ef86dc99932f2c33a8bb298d71c0c397860905fd315e1cf842e98ab0f747c94c4f88be3e7a5f2c4f302ae0d1437f88b11992145474b4b478dfe3a5a4fbc5b9081125960dd81b9098642d24abccc902ae13c437d8ebf239522562ea87128bef17fc2fb486186ee3b0a05cc023017117de2fb859e90bb117c2c04859a182212a376c6630ed515162a2849e88cb12542b883dd08ca1a0437648158ae23fea3efc8211db6148428e913c870b0e1425647d1818e44da3ccc0c70f311f3e02a8fb48f3344d4261841e8f0f1b5c38c446187ba11848ad46ed8dda453238ec3d5018e44f2088c11302221ae232fc7690ece194c378460f873e21622f4c5631fad17962a58eb312c516fe1cf84e28a3317b4823441b827e128a1d5c09708350ac62a58df885430cfc5974291827e381200ac015169908c67ce8fc884473e2425984fd1dd107f6697878083d316d41c841b79baa095c6f6405b9b9a08346e74015a3ce1c741d282a1002a06dc0ca82a10e3a13d48f3856d06560bc402d81e90aba141c7f4858717ca315c61e846d02be0ce47448c231d2e1f341ca8519102907a60f48c3117ca07ae46e8c3c83d3065427a87570ada0ac40f48be3186e) (ReplayFast.packedGroup 6 0x138a1d5c39507aa0eac75841bd82be1bfc1a281bc91bf210c5ad46278c4e237a418c703202d144627884410a2220c44108827109622a42bd851320c9144627886fb0a3a14445014295852a29ca67ac4eb13e31b5c37d89f099e3461409e4ab78ac62ada677c13f0941331619e902a90b321647ad402f805e05640bc4cbb8dae429a65cc703221932ae0d185408837154420d4c9f8aa204fc0d84c4d8a0a07542c64c3b83aa414a615c70322212bf683390e295a715842a04acf83b23d120e1c1a302c6072c0e14acd82c6072c67a4acb86320c7c0d28f0a957b3a1c3b24aa59f3a44b2550c5af0e5d299e2c985cd0de61cba52fc5630cc644621e7c509079d291e2dd90a4845f08bc3094a3f832a031c74d47778df61dda4fbc2030bb2445a4f4c65b19c1279e1ac900a93cb46940c3820486fb04fc02c837c84833b8c31580bf0481276e07081788e47112c39149b3826e08124b4c1951e69258e04480b69247288c1bb8a28837b3a5c0de48b9917228c2465c09101ad22f66aa80e11a3522e636b8a28807b059401e425984b237fa419c90b106623c2433cc2b1871210e61d8b5c907f0ef403d48338dae243240dc5ed212d173e1978aea877304fc6c4438f8b9e2b9c1dc838f09fe185a3efc0d309691f6641f87648f970d3406d479f9dfe3f0a3bdc06100e206141d1475583963a1238ec5630cc63a8234dc50d0e06058c2ba81cf1086149c295852d09c6451477981c08d2f073c2a94047808e0112343c1d5210d193e2798fc08c5313c486d46279f0a212a2f2c4f12196358a15ec4750cb215743b48765057a14ec4fb45bd9f0221522d4c88d217116062ac888d2091101e7f084b31f12101c27e91248acb1594465805900a6248a2b2c8b91365154e283858c89bf185c2d681330d8a184457384fd0de112fe1228668808f0b94023440d8cba103225ec009000a01ea239c4731b46367c1068da088e711cc0d78d4e88e706bc6aa820d1aa11066004800500ed0f1639683c50c2d0326064879f0fb10fce0e98e9880670acc0eb8033203d0f862d78614879b11f428185848793076442143bf89ee3f2a1ddc35301b50e4e41c88a50ef106b632083d50aae19d4399856b072a22648918823097a206441c81ad07ed0e060ed884286fb43e459a431190423b6c0ca871c857f11b426f420f82ca072c06781c0840f01c4285855f06fa432423992070792050c2d480ab07c106d637f87ca826337841888dde825f083c10c8e2a81bb1424282848c81a3002c00680d68093001402440658006002c0a78064809b00cc0eb8e9916ad01061438ffd1e4100ce020803703ae01c4153803302a6058c0b081651cf6152c0688a17024a10dc08e80c10099034627881d700e20a9c019816502c239ec2a58125086e0474060919b02ce058c0a9857b109e210434d8a2d13ae146450e404d832a43442bf403383ae01c4153850b032200cc0568027050e01c428581d7032200cc0018027054e02b4002827f0c56075c038920b1a6a090a024c08f1d1d00ce03881d70082142c0c880490b2a00cc0a782bf054e38548ca800d07ce164c176800b040e04dc06e85730726471406882331f521f5c3b283cb086e04c402640d180e2075c1538e1500820124019850b232a16540c8814f001a0f9c15f80dd0ae60e4c0978499026e0bb42bb83bb1f521f5c3b283cb0aca10dc2a080d10e62025c08e80c1036a0efc1c041b58a96159c0ca857f1096213476d81b5097e057c41c8bdd07aa2a821ddc07103ae0a9c70a8041009200cc28591950b2a06440a7800d07ce0afc06e857307260eea1dfc9ed13d219044f043bb9f8e338a1c9c59305da142c0c8814f0016081c0978499026e15dc31c86612036195c82385650a821cc454d8a9310662a621c0c9ed1d3a20cc4f242bf825e0a9c83a81c107263ed40818cc481bb01242c981d705da01c428581910082053c0058207001a152c01982a7026e037427882bf0262179215fc9d904661f5c1e5843708fe154c2f68a2c81bb01242c981d705da01c428581910082053c0058207025e152c01985971ce60a9c70a9195026e03740608123204e047421b809713ce29ac52c8a5f1d3a29941ea8233057e10641f98731064103762a580710a1646540eb8191026e0bb41c080dd032a025c09284370afe212c76d8c4d0fbe06d425f815f0b02312a1c9c12f001a0a9c83a81c11f6a090c0818fb905010e062858a5914be3a7453183d5087608cc46f8ac510960e4c8ba403383ae0bb4038850b032201242cb85950b260a9c70a8041232a16c42ff85ab0b5a053c005800d093204bc10383e707020efc1dd8123079a1d9401945539ff611a215fca6b148e296452f83d519dd03762f284b9057d00ce09183e70aee15942a08755006603721e6cd3501b90136026854b0b7a32ec64f8cab103632e21dfc50b032204bc24c82ed09c605ec3b284990aee15943bd8372870315cc3258687070233c467d8cfd19ee1a5c56543818a6214943b5404983ae01c4285819100820a9c70a8afd03ee01241cd83cd079210dc2e985e105da152c0a7849915ce15cc3258a99154a11a2098c097241503461768577077d01260eb82ed00e2142c0c88041029e002c1038131025e126400681f7054e385457e9195026e012404b83810502154c8318e870cb6184482383cb079a)) (q (ReplayFast.packedGroup 6 0xeac11a81d5167a00cc42d836b234a201c1a783530aea05240e084d109ae138402285650296193c0028305029a0a1441ccfa90e5d193e2b2807f0c9e159405b8023029b01fc68d8d191a2e08345394149875608d40ea8b3d0066216c03f91a5100e0d3c1a9856502920534043864e829b20e406b414981a20534788814890734694001807f029a02dc2b2864f9a0206bc68845658c9e159445984ed1071216e0ea91a5167a058c34b83810a0e11ac29681c101a2216c0c8886b829e000c788485b807212f406b483991ca23ec45988f111d623b449288ef02b61cfc37f819b091e1544859480d833613dc1bb80a1027e21aa39ac3291301193e327893f00aa29e2327c05300ae25ca1d5c36d07560d2c5a543ab87562d5c1a783530c9d04f639f813c8c9f2d7c5a4854b10b62d6a09ed0651eda04f22abc96d13063ae44bf43b391ca3ae447b43ab96ae0d2c1a983b30e6a0d3c1a58557066a1bfc327832907551cd61948b848aaf0ca45b043b387662d7417d8da91b8e052a1d9c3b3069e0d4c17d855716e22f5466589808aaf04dc7bc84c792d604fc5aa43b380660d2c1a788e716c22e0c6e38b7b076604fc1d543b39b8e2dec2a5873516ee19643b286cd20f20eae17d896e8067257c019834b16fa0ca41d94033806607441a78353057e131c2ab880d02b60eac5e78bcb176215ac37f8f5917763a6459f848f09da04fc5cb8ba5166e2cd21d5c2b31d8a120459e880717a62ecc8d2858d17322e9c2b586ff177a13941d5480d96da3b145b74557898e0afc1d9803303a20d2c1a78353066a155c5b08b7316da1cfc0cd856b20ca201c45291a516ca0fa45b4455789f20cd48d2880d09022cfc8d286fd0aae401c5c98b7b175a2f045d0873f0336413c2b483d5087222946798838901b2f3c4f88bba898f0d3c5a482bf076600cc0e88353066a131c4068e99169d20360ad84f7101a04fc44c8bb719b62cfc5d54899891e15ac37f9141114a229c75e880b166a0e5459f8b9e901b1eb45aa866f1eb2478421b8bb3035a2e9a3d6cbd31eb22f02263c6fd200e131c8d28bc0898f1bf480384f9066a1ccc82a85eb17250ece019895f03a20d4c1d98bc917aa0afc61d905f176e140c27d8bcf167e2e745e08cdb17550eae21c8395091e15341bb87ad106e131c40c880d104e0eaa1d9c95f03a20d2c1a983b316fa2e0c15f905f16f21a345bf87918cea37ba1d9c03312be07441d98b57057e3d647628f45177e3a6459f8bb5179a2e6c66d8ba88767257c5ab873f0ad607441a782bf0766417c40391a516e22ed45d48bbf209e0f540cd90b687670afc39f803303a20d3c19a880920ca1e444528bcd1d7a30ec28184fb167e2e5c5dd83b3174920261a9868d069e2dbc5e88bb3199230ec67c84e50a0620241ca8b988f230cd483288a7115221044138e99167e2e4444c8b650f222e3a5c8cb670f222e4244cc4f911322d8c6b9c519046a29e2019c95f006607441a5835312de260c4bd82bf12ee35cc4c08f451876417c2ae897f0a0625f459f858b12e625d421b8eb49ae700cc1a58d7292bf00cc4b5895f06960d4c5af8f8799962d2a6e3c4ff1b8d35ce194896e92bf0d3c5a4403385f60d2c5a5834f16922d6c0198353066a13ac5af895f16ae19cc4f88b5c92bf00cc2a8835310b62d7a019c34f16920d2c5a5835316be257c17d8b5505ee413c4538b5b14e621042789071227e14643668b4f16b23e1c0194b93a34a3a645c9495f96ae07448d28b54911f2f4c5e48f4517a922364af823f0b3a0b42445cd7305a11f660d187491f560d2c0e2831d063e1f648804627888e19d43134813987613447d547d586b247ea19bc15b0dfa0cec19b87d506d1163e3a1858e80ef222c44680768f6f0e542218675234643aa1dac0550bd611747dd888f1122204c3db83b49a5f106c67785a71a5d3ed609f8f308847108c3464e2f88960cf40dd4817902e0fda25dce2f097622920ddc675083a031c0dd4faf867a37720fdc6d90da207ea7c7c13f1ad53dfe0a58da89efb11ac2c643b3827e2cd21d5c3b300960eaa7a9c55109ee3d4c6774e9783a63b120dec4e9018e06f228dce971016146c8bd4935818224d2798c4f71f5d3c860ab889c9da7156c1c04b1d88da2c72760c517161d200636687c0864704fc02a8b35234e200218dc31b06453ac63628e7287f31d1477e83f88037006c8874e9d9efe3f2232ac5ff0ca9392615983729c7f1cb41194e3ba0f6184a70ac2e30bb1377e0ec8ec49bbb065427692129ba313cc0ad902488cb157c2324dc78e3e1b9c2b082a3201d1f6609987d8806711fc0194da19666080400183d09b3f1b3478443b980b20ee26c4c0591bb9358e1b680da9aa3064c2e1876499fb07747be4b2983aa3d72015c5c3005607c258ec1d90aa52c6623a88828f3706545824441a34a41044414415882a11045944415963a10ec58c4235806e0db48d240c99e860362042c085082a032411a45c58a023e0a113c25719fa371c6a8822719fa371c12286390f3617126a8c2631ba133f61298dd492cb12746f248ad8e020b42133c25504ce371a411c24501751f360ec8014876b0ed41df47c983a63d7235fc33d0ee910763e688ad0f92209c063867508390e5e41187c512c9014602886be805700ac1cb4cfb83ce07940b190e8965f0ce45974cf79f7a) (ReplayFast.packedGroup 6 0x1f5c2564bb788c60f7487e908c97672a141a289d689970cec5e743c187824362264c1051ff109b6115828483d30bbc378401f803e07a2132c4c90995097e12f826d04ae35c212fcd8104aa38da126c24d04ba09941258e06849b09346b482471aed0936126825f1abd2ec67748a471f051a262c985950d112eb67198e6b042e35125d0c32f1839109e2b884d3084e1502550c08f01a9218e2288d38862f31e41bb8c7c862b0c5c18a46498346460a1c4c38922ce2a822f9c4f302ae434a07bc29301ed021e2d085c10c92218c2f94049810e0122576c4f122c5204e27c89fa89ef13dc576475189da33ba2c0c4fb0b011c2e0ea881282d31c0c0b4441b89da106a29ac7510e1510a629a8428828f00740a34b9d812a455a442c55f110901ce23f80728f9f13d43e747d188961f42444c4eb11112e5637d8e128a8f151c69041b582be06d25c9c1a71da92e4605891f0971f13cc814470b8e1647da5c2c55d1b2920362a5880c8f3311543cc4b7982c6129c4c74b77827e26625b7c7511c0902d600c808b021e02d25b4c22b1f512cee7348e23043a350a59bc25f04ca353a1c2c55f07092cd67278e5696572cac59a8e0b042a386a59ac211041a3942595ce2d1c4e086c6fb43d1800a023c1e84b258b2e42120a0c34b01a643c204ec551013a05040d84aed888a2bb2588c9f115e715744f44a3d8aba162c1148a038a0e077a4f8c32b15b903de04f80f692bf1b5c6da4825904a229c3db49258566440247cccfb21e115ee425857a91ef077476248f583ba3a62118c2310f8d06e60ca81b891df0d1437f8af322ed1076225841c91db3e146cd481f89de349c410881e91d73a242238d4a8d0f068c34348ab83ba4692452c73f220522661a9869c911f1b5c6f348619642462a42dc29b06d1103623c80b10819211e0e991e08cdf12040e9866e905b33545888cec833b06747f3481f90963f4a406d14722e520262ae850520851f662828fb08f5b13c465d422d845a3f5a3c3c1d10fb11ce60ca913122e514de29b853109c5193e292852715cd18be416857a8aaf14b466f43b38e923fc43b443a58a2e0a121c7c5611f050a8e2ad85848523044c05d42358cae3d52114c55d0b0905a6282872e8293152c22d84c510a5051e1148fa880670db40a3823506962cac0a3833506a60d3c1a5803302920ca42a488e716c22e145bf845f0dfe211a0a3c23502920d2c1a78353028e05a45e18b6d16fe3ae45e741698c9e08d40a381690ac200cc1a5834f06a60cd41518b57071e2d845c286ff0a96116c148438f91c6152c278845f0af6212c7b590df16bd0a8e38a8335071e0a8c2ab896e85470cd415183a516bd0a8e4738e79109e2d840ad8f2505462dd21d2c71521be0e941d9438f96d62df45e488f312f61cfc0ad8f2520ca2e5445382a389fa18ba0b4c14900660d2c1a78353066a2e0c5e38bd511f22f34592873f09e2117c2a58a02828f193c11a803306960d3c1a98739028e2e0c5e38bd117aa23e45b8904f11563e0473c82fb1301051e5ad8561092a05242ba84ff0dce3de438f80290ece0a8c831870505f20bec397838f02d2051a39cc14916b1193e0a48b590c9e0d4c5af464f8c9e00cc1a5834f066a2d2c5a48b5511c61cfc37f84e71479193e11a8b568757000453e43a59eda39e21c9cdf905230bdc53b4235846a140c829864f16b908d6148823507260ca45cd4393866a08d41488353173a0e4c0a48b9721be229c420834f16c630ec2728d7287270a441c9855b08e23b245cc4393852208d41c983290f0e3d647a28bbe87270d4c0198149046a0a441d5834f066a123c32783a50dfe1ce41c9878797322f442818c3a87271cfc2b58ec91e8a21fc2a18b9b1752119c0cd8bb50cea0f541c947399796135e7a28bcc875715dc47d87ad179e2e745e9888f1756123c43f87390a9e115c3208467033602845db856907aa1fd440b4291846a00cc1a984d7052223ec1d58bd31d92156c5d5880d05f6260a1d5c35302920a445e7803311f6135c11a83ab17563c1c5ea8673101a260a1d5c3530522156c1d5838113050eae1a7835305222dcc0a48bcf00663c9447d43a596e23d145b7429189ae08d40a48033069e0cd41488b6d11ca0a7422e84e9074a3d14339855d16de25b42c590df0bd6015445388411022218481a8b6508c62e42148c235029200cc82788a71f3a0a4447a864f179a3d1433983ab17950a4611a904f114e210437f878702b63eec32788a71f3a229475e82350e7e135c27481490066207c7a2855d1012162c2318291174d207e7da88f88f0f08d482788a710821bfc3278fbb0f0e25fc7a289808f0f19cc17d8bd08c9f0ca411a456589d217ac3c344d7a34a08d40a4834f06a62eec5b48bc10dfe413c45388411f762ef47a28329177d0eae59d897c846b0d2c1a78b6106a62e1437f814916fe00cc4738335234a2dec11a90530b1a16245c184370a86156c39990bf16ee229432080a11032207c1fa8b7906ee119c5ba42358a0e1414281896f17023c945ba4149875608d40a483ab00660d2c53b84d710b625ba26bc0330696052447383ab03aa2cf45ba8057234a2dec4038b77069e2d840ad813f029b13a47e28b3482930eac019834f046a216c0a4846b189a0c120a4c3ab046a0754019885b069e05242968ec90609038e0718d008293))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc0898578896702f4252828b00260acc3b286cd1fea12cc21b85a30d6912ce0d9880d066a036c2598be08af318140a84545961e181457a44a5817a1292145c0bd094a0a2a2a1c00501262f4c13290b8894b1584670808885170a2c3b244078b461ac2145c2b3051616542cc86310d6a1ac423f83db806e1ca430a428b817a004c145823d0a960acc8808f650a8a28e2145c2b30d9a04fc14584370026101a05ec0130566196c3b286cd017a44047b28af30f96338411c85430ac211341d383db094a34342a2c6cd056629546788a631a961ae435891c508de19c4526881f14b9129632d87650d9a0acc7fa8bc119e20d1440684370d72352c61643db8eca1b341ed8c531fea29021edc7650d9a0f6c85d8a3887b71d943668ff513ea20344ab843718a2352c35c43a7802625b44bc8983056624dc37f84e7091e159c36688dd02be45dc0ca83450f8a1f1c1ed8ebd101610dc2a286b9074e26543038988889b004c5e4897b0d9a11345308d0d14751136366844d0f8a3af420d8bb8889b065473e8b6a880f1ae439486f884db3f54358414799c63e8c13a8147023907a632d876500263ddc03486f8817b004c15980bd006e0c1432d87650e521ac4318868f19c604160028fa8817b196c3b280130dce107a044cf1b1c1a1da2042c6b50b9a1ae201ac5610e8a1b8c3b34013817a0bbc2b0826d1ab20774159836d05d607a432d86590ca6193404483070e923e5c29a8407063e0c64299853d05c20b7c16e860f0026041407f8b2114de08cc01a8f570d02185201ac5f7082a390c0428e1c8027183c24a859f0af200d435285d71a5a138c252801304662cac0868b21082b10545988b27089a2c6a009c0df14de2c841f2810d15be188c3168e0b1a4a004c6d6462d849236ac70180131a45188e6f982491be9183e08981170d5a218201ac0df006a021471c825b15b902161278adc806b38947048d991c3a37f401a8623010915e623786850861101e05e8561011235641b6874903d2193432d82eb092a09b4159823f034e022c18e8c4d05ba306c64c408983d2196c78d808884832f4c00680050ac244cc13584fd22f102260f486590cb602f42b0826d1ab207440ee9099056602241208b21166d09067c88406811307a432686530cb2196c6ac80bd0ac2125413681d105661d7c3718add01122c846408e750a82183c1f341e99ab202f42b0826d05661d943b486eb0dc61d243a3848503d22c8408981110c5a1ad20f4c28115b902f61368d5905660d9405e81510cb62c8c14080a90eca044408988050d6a1a3c6c282c903d102f61778d59017a2d540e8896b16a228140528d54817b0acc7b191510cb21d1440285788113091429685390a6614fc2ab82411642022405e81a88c1f19643268f1b164203fc342860f0b3d35560ca81571a173a7464f45699f4e284a169c5691c7909b66ac8d550cb60b4c08880ad04d90b4e1598d591aaa196c6bc87650b760a0c1758fa9000a001c6c0847f05a636146cd868f0d61341668282150426342a682cd05043e35ba10bcd091ada085c6bf4d9b8cb6361414182ef1cde090a6c2c34907650b4e1698ce105de158476c4d8185661ae435a8d770b9a18c41a49205076535e608b822d0d7135de08f89670d6935ce12a8d8484c309241308d7884bf097c124826304c235da05ec007017935c600c80bc9ab30bbc724834f066a42647f48b57140a25ac5af895716b535561758d5095a712545694d4f94de376c6e7805b042a3eb46f4405b80b6376a59bcaf715fe2bc482689f28477321411d8d7502420474004800508fe01f212ec47f203d053e0058003029d089e1138b3704ba376259bc2271ba509761238dca84a3353c54e41ff83fe2cdc6e5825d1ab107fe6e481ff1aa9093612682509ac308ec6ba8d5f81260702312c14b1a8d12ce5868d5f15fd0e3e2b08fb71d820e3a135c5610965096642a8c4484a718943528f1284a30944129826b04b1094e6b082531ae135ae5a58341169135a609f89869abf0c9c5fe4d4fa09a27621ebc00507ad352e2fa8f3c9a870a2407980e701d934e67a4834d0c223bd4386915c9a530b7418c480d82ae13cc4064d2780aa277a690c45f235239e220cc03901b2035c0d0869d08312b5e3448ef515771a34344837891e32b5c2f58aba919b23344788d6b11a5346e8d2814e9a33166c77d4d1786323f4418f46ed8ac61bb2680c59703ed33ee5df835099f329d453b834115092ece3818bbf0f0125265d98a74854b0a945394947928e0ddc4a44cf396e2402c5b9486b81a221aa421c6ef108637c23d9c13f0f663f22677d0710b7b16f44484ced83a63d1266fc49d0a3e06c25c1c32f17053356019869c999312743ae4cbb8df6209463ec8411f7509461268e0f1c6e09446c04c4d847e1fac11e81a70a8130963e5823c914713547cf46f79a520722260c6f7098242f23c2cced11460812324c3590c91186e34a861a8bbb023c06b45c78dc21b2a00fc663003d145628a872e875f157c40a4031865e2f1a009c0310b8e0ebc00985dc8e9b13ec899474b8e961d347ba87848cbb24e489c8984867f0cfc5a4440f8cba02c42074bd3800a439a2edc5db05d12efe5df832918491ba627f85af0dd21cba5e6c35303a239222d7c5af0b5a3e0a5dfc74316b92ef6471829b16b10f361e681de9777) (q (ReplayFast.packedGroup 6 0x1294597832f2385134e1928a0889770c945c144b7865e2862252c32f1301092e1258db289130c941978c6c88df0a64839444d86b223e21e6c3cd100509260d187490aba15bc1ac8fcd04923a9426784d50e1a1b7c8564241832a1bf40ad8e81067209020a8c73f0ad60542214c32516f5109e08884e28827075c8e0420984120a02203c6570bfe1ae21eac0a10aaa0f541888816835b10f40d6440181421e621f0cf3909110f6e294853b0ecd0e9e019837283fb1d2c0fe43a583ba2cfa1c7d19310b90d8e65a884b10ba12e425b8ff6862b158c3318f6685230aa41b9427d83963d72136d1550ff909966cb84c508b509862238f84815702ac822425d88020a1a0a0c1d1028108f619d84f30479096e39d82130826172211ec23d06d2144c8b0424d8e9e09260d1857506b244444518ea484830c948ed423d9e663d82113c55d0b1508964a38944844723c456c4221850e09fc8f49012843b2e7418a421996822f520f4c51717623ea41114151914a0f5425d41478a0e073c0b181908243156c40a41118086134c2a084271195040e4aa865b132d02d62ba82d1059a3a0c3648caa8153008c142408597da0ca4603407d9e7a1d9201dc7491f2e14b419040138026075c15980a900761ab403e812511c20bdc32d8193017901f601d801305f60bdc03e80a90ca618542e8859b20fa02140338189030a063c32785372172197a01dc01305ee02a432d80b500760acc0eb82ed0246353a05ac03b0152196c00982f70566064c187403b8152196c00982f70566064c17688e1007502b628081890b5100ee04a803a8153004c17d82ed05ee075c15983730eca02a435c86b108de385405681030a4a149c2b08f0d0222048405a811d0d220d341dd8fa3181a3a3c12f9023231504863be86c10e2504463b282b30026075c17d81030ac23c341b982ed01521ae423780ad0d620bdc883811100762c1c0a387cb0d21044612291b30111040e159801303ae0dcc17682fb01521ae423780ad0d621da47b387470d2102d60c7877a815b1ac43b285930b3619fc37885610a0233843b4836302c60542054c765010a004c17d82f703ae0acc03e8673100a41f430a83a70ba215842808069074a33843b48537030206140b190b9095a009459180ad166d021600982fb05ee01f4159847922a2196404280a8815b04746ba824c8153158c30a83e10b5a433203ec0130566075c848807d016211fc32a918f094a196417691510c1602d41138d4e80fb004c17d801303ae0acc026825c8027004c09082b300fa196c14180ad0eca2c1c6708561006e3ea2009c2b3024201f4583865b050602b43b2801316d20442009c2b3024201f4583865b0eca0a0c05680a90aae004c1b981e916d2040c614836283f32c4c4ac900d1601048e5998b1f02390486091812100463f3c587876482070acc081827d0d7100ee1598a6f03f2086472a8211043a38ac01d8d3684330acc10d8219041a350401d8e3083f30acc7108e11043e08546958dfd0077043c01d90af0d6d05463af911d0d62175c2ea85368247054403e82b30245054603e82b302a2097c56e4151844a16ec0fc801d1aa20544159864d047a049401b82210d4e00d41c7859f099a133c2ef423d856605448a882250b7607e4002801d0c9a09043b0875f1aa2001c0098eef00fa074411e81a906da0c62120c52f07ce11bc35b8429023d08f61328ec1006d08967db876520fe089211dc749064108966a8826b006d07fe1308d731c710546090822b1aa1048e5908adc82430acc03e80bd812a2b7205ac5d3044a47bc09140959f422b7c1248e108113022404a824904c6381a04ace0f04ae37fa044c25b04d23a5203ec23d00fa02d40ee81d10eca02243e58ce10ac21132044c07d017a0acc203808900fa02d405e84a505660a443e986b4811302d440280bd06ca02240a8807d0eca0acc3028c0b1aee11fc04a82410b320f6a05acfe900fa08f405e8013056608ec67087650a4a149c2b080370df2048453e8d510e521cac1368045016a07fa11dc0bd056608ec044c561017a0222145c08b1e3a3e2c3b4423d856608f42b0807d0eca048423f828b0d6220141ed83a78b3617d4378428b817a0a2c2d14121817a0acc1b286b51dc21f4c08f81211af215e2145c7cb0f0e01f43b2823d0ac20a2c1d3423b806e08ea03ec0bd047a15841b2807d02a2194c15988e10a8a07e418745458c9a02f44ae423d8a8a1da403e80bd0c9a004c11e823f012600343b38f0b06da0c722a2c0bd0a871d2470644b3811635c2252c2b31eca11e432c8ee30d6a1aa42f4442d885a3b843f5842e84831d942dd859f0bf207d64ae81f4812b16744ae8b0e80fb0acc1b980bd0cb21934470823f011e0254090847f00fa00dc2b082410ebe150a0ffc1ff1a9d0a2e05e828b094a3c6a03ec23f11c20db40048005011e01f408e44a5802612946e3841e894b1e1c1458013094a193432986590df228a43c78a25207e3e6c44e86cd2116288a252c28b11c202f4145864d184a1964279801305660d9446b8373006e05440ca8157094a3f2468587af014a3b6c60f917717b912964fc8157168a1e6c3e38d7b1f3a1fa46178be1152605f410982da851702f400982b30516129425987650d9a3fd42fb86b50c6208fc3e980050a8917de3b28365086e203419a83b306e6) (ReplayFast.packedGroup 6 0x1f64282849b027e0424383816f2002092c23d8fdb0c0e03fc29386cd010241ec20d88350f2a04a40bb424b8936052c3ec8ba1027e1f64383849b0a0a0e246df8377169d04a602583cb0b723c441c8410982121b34686855482130c1c0dd80730fb200c407f8109065e2fa42b584ed091e34340ad912f0dfe0cec15c87af0f623e7441b85a70fce3dac75e82db02520b5a084c32f0a6e316207fc13f0a0a154423d86070e5e13741e783c700960dd414b817680e706ec8e38073240204fc8ea8f5101971b3490a40738376471c039897b237e3d443668b4312a501ce0dd91c70e92154424d8365027e13b40a58b571ea239fc6d486cd109a079c8088b431d7a12841ba80730e0e400484581070212034c06580ff166a370478a8d4d04961052039ce7f109e3e748978365027e126c0a58da903ce3d4436680730bea430c1958b028beb39fc4278f9d225e2d922e4c6770cf21e4a213c32f17a906ee5ac91c70b9200c42138b5f0bea47d45678d650e9210dc2ae8a0511c60cf40dd89f116a62adc670846716a218e43b38b4f01421b3436945f59aca3d141b281df08da1a345af849b029646fc6e2867516a5109e8e385c9006240646768b5f0bea47d480c849b029646fc6688ced0aba14142b7874903462d24383816f084e40022fac96b177a16722f4c0d3159917262e48b588bab2d5c17a84e70aa228144588b488b93172417a85c900622d7c5ab85cf1cfe215c3ff902d0ba30bf453945cf86762d222e5c6ff224117264b585c916ae46e450245c9a3ea25ac0188b5f0936052c8e38757027e125c2e48365169240047ae80c103ce034c3138b528b930d945b590011eba079c06981070d1a2ebc33a8db705e61f8a058c0b114bd04a62e581288b770c9448c45ad9bf626122d1c92314490b162ad8bb682531af4276856b0aa2123c69786dd0e7a22043bc87e10c420b140948522892f15ac247815b09da1bfc89787af106e0cec3f382db0b96343416b86bd0f623af47b58551092e3d822cec33b0a772a9489745379952275464a84bd82b6227224bc73d1a5d00c60188b5a87e7073c74243d5872a10e46c343a3977e3c0a1aec36506050d6e231908c859b1b3485d42b98aa23f2414bcf4d0ea107e675d86511fbd05fe4ec88c9151e2a44054c43f07a901f600c84bd016d00c6018807d177e4514341867f0a1a1c0c054817f0e5e3ddc25d41e58d1e259c6af417f85ea143438185730c0e1ca47a08831092e05a416640a9806201f4286870305fa02a43978f77238d02a65df9145176617f439486a50d5620c41898765015207cc04485ce81530a04054828282d3002c0b083a282070a04883828280fb00c403e810317660cd46ee816902fe168c269417f82d20d942828c6b0d9a34341ec416997660cd46ee83650a0a1c0c88890430aba12da03ec03106ca126c0a5807d0366078c6a3810386560cbc2528103028f3ddc3b2407d976601f41ad853680fb051c9008031177e451433f867d027e0c9419584bb00fa07e20a3c49b02961c0c1b2911103c636a409f893880fb196c03e403196b200c40f2816906ca2ecc24d8147052d05a60bf81691fda08c60ca829b1e6a2d220bfc49b028e28120b4c169032a3fb40bf8bbd1e6a23f20bfc2fd02d206547f68acf065e478c6d241698e062efc3bf849b028e05fc19782fd0462231c0b48b1d0b3614ea118cacf118105a62868703118e1bcc53381d902d23a64309417f8b2616543458b1d117d051e28687030ae6058c34d81cf0d2e05fc1f984670a4e14b427181c1077a21ac0a341e596b22d5c118803106ca0d740f2859d0536376c17e82b88b3b139c2a8857d10963b6c2ce82f511f9167674488c08aab0cbc5b8435d96ae139c2a8857d10ae1ffc118803106ba135414d84bb20160cd41b444d5864a23fa1aec50d0e060d941ac89e711f20d74215c32f05ea2fa21aecf8d06b2058c16a86490ae63a0c271842b01a2222a118c03104620d7426a85a909ce15447f68b6d0afa212c76d8e89145913563aa85a886bb2f0c118c03104622d5a14bc2f506b908c68fa87030eaa3fb4886833509ce15442be88570ffe212c76d82fd06d20a5c4eb8e8914e900c601882310aaa14141b284d503be3cec25244d589aa15561b2859d03be15522cec5a30b3916a61928b7e8b470d6c5d9459d985615e41928f090d9a34345eb4579985612ea1ecc32516c108c6118857907b23fb4900457989aa08c6018813f06ca079c24d8f7e806308c40188c2b19da074c1f985050a26126c381850507123794192832f18bd14ee2ce868a806308c401884d5a402279c252403189aa13b409f803123aa3d6c4278f9d064a27ec5b04031827e13b426a876f06b200c47ad884f1f3a27ec1978cf28063279c01844d598560d6c80584ba84631354118853b0a0a144c8058335141e37744ba45378a6e24e22aac49b0c4914ee1b281e30a75151619289aa8a77126c292c14b098e36a21ecc9370a4a139c1ec88288a4b06544ce83390a4908c611884a48a2711dc1514231896e055c1928231168a0cd465c8b8289ab135429d8513240114ee26a900b066a377429b8d6508fa11b450a8a1119b6283229bc13f06ca14be24d81e31efd144e289896a8a4b25b484f897a8a2704fc8058fed066a3774503815b10a622745098a0d08fa359226ac4b70976))) (q (q (ReplayFast.packedGroup 6 0x186a188c43f06210f1e38085c6878715443a842978a020a5a1c6c855023500c638a80308713042c7f543858936355a093c15b024d0e0e22e87ce86fb1ca426f40e787f21d92071c759117a039c07142818ab213ec1438281011647621b0c29b14290ce673a91d88637145c13f42ff823613e40ca90a3067a1b344d98b0485e746c4502416b8ab213ec2b7849522fa1d345b78383034a05ac0f6c1ed0e22176a16bc84112c23dcc38d41219f6e20b2055c4770ab212541ee8121218e069405591491dfd0a5679d851303bd09b62b887110b7d087608883df0dd63a4a08dc03116b503363758ea0808f0a6c47d403182360bd4018832f008e1b9c5ae404780620334023811b0e0e15641b291a511060f3437481df08ee1e120f6c7530636167a08dc0cd0062046c1978b5d0dce27920a1c1d9223d046e06680310ab214140238365238e3d146b286e71ef21c7c1e681df02361d3401482ff0a26045c005838d0c063ba42c9910a819b471c0668dc7006300c45aa40cda38e011c01880cd16aa050c17a8a051ef204dc373856109fe45f438f802917a605c436d83250a420d9424a89870a6a0cac4aa871d1d4208ec8bc84031d0e09cc17985fb233e25044ff8b1482872d5417a8f790e3e00a45e981710a421b9c2b084ff22fa0d940f181ed23aa3de438f80290dce158427f84950a6a050a0f6c32b15ed050e38e8ea1047645e4743827305e6467c3f18cd2819b011c8e3803116aa0d841bf8f790e3e00a410e826d064a03345eb837f064a03345fe854b19ce0b5c5fb88ff08a607b2066c1950a961c7c1ba86e70ac20a5419e8f4b0a3a03345b6832b0e922bbc38e8bdd0ed6114c31c857f103a0fc2066c33d1ef2050c2a5871f005204dc373815f1bf6172c67384ef0ce20cac19c8af9181e1c7460c87390876242461180cd07850ce6373854b0656339c2298add05fb1c745a8429586fe2fac0ca854b06720ff461e902d05fa2a72136c4d3052a28b450387490a961b9c2b0833b06561dac4f98663144a0bf4229826d13b10a561bf8a1a843b152c09b8561092a14841be8195064a0a5419e8cc51e96264c398821d13361d246628985043b33142a58ce7043a114c40a898a86fb2874806893886c30dfc7bc8a2b0e3e00a437384ff06c230c40ca82fd17c6483c54a43618ac245f429091d50e920d941b0426d84da40b21afc51703ed081e23c840e83db2d445a482071d1207b45a74297828a0e1212dc31912b60c7a125cbe3113e30da10ec54b131a23ac4c240478062011c8e38b551ef21c7c01490190dce35942ae85050aea0874818872f0e0a1c0455e89f0843b1b9c442821c80ef125403b40d181a23a420ddc1cf2349011e02380310376092c12d91d5052e10a419288e705ea0f6416bcf79026e0c9438f83750dce152c1958dc715e22fdc22f8737109621347b590fb1ec20b5c5f84297a3aa15d41b281e70852125427f85610dce3de438f802922662f4c290800b025a070414b8f79026e0f64192900d130d0b5e39886ec852f035c38384e3073e0444374906284b712ec125c031238e1d247878b54837b19c431b41bb806206ec0de842906fe485a11ec3251239087614b8efc837b12ec0ddc0470aea00c40d181bd092a06ec4f387490ac21b9c7bc871f0a8204dc1ba876b186e243c6e383fb0a9630f460f845f22b21cda0decc2b178105f619d860c808f011c0188b5502fa06f410e832504960c940de896e843b06f43b7836505aa0c944c381cb06be2de20ded1c712d63de438f80290346058c0e5820f028642220bec1bd23e904e67ad884f1f3a212c7b587e709e61bfc19d815b047a403416d8f6110b20b5c0be813904b506f60ba803116aa13fc24a85750346471c3a485610dce3de438f913322fa1dac014812d063a08ec8f484051de245e410e8f9b1ead011e02381bd03a646920dec04700622f040e98ced18564694244404780620df41c48bc917823de438f8029008e072c0a181bd02c6072c7b881a3041e003a023d2171ef204dc373856109fe12542ba8365226645f409682950e0e0d5417482f3008d0e26213837d806215e41be837f8e863c3a1bec9e708510c8e1bf84b0852f1d1c7bc86e709fe1254899812d20c63e6c573872e852b2dcc8068982837b0bd41b2835f131d06ee61584268253114419140818f920c0a018c03116b501ce2968fa4806306ec0398081006204a414a8ddf052e359423582f520b206544f88af3064a2fbc5f98bd7037a23fa14bc29508560cf46ef8e891db60cbc3fb890d05fa46b454d42959bbe1f642a8849b1182289405084b720b2359451185a308d613a4513880f00ae0bf44ec424b85ea2f5a094c03100e61754040403180622d7a07fc7050e0208d2040c96b027e06ec039808106ca20242974081894a00c42138faf096e01ce0dd803100e6471c17e82f5010203fc5af8e7f10ae1ffc2e78109852a0da207fd01916ad020604080ff09a9020607f81630a1a15d41b281cb05ea0d7c84e81c70a5a14e429f808113e103fe07f88e28103196c15580810ec503fe0b1850d0aea2b344f8865b13d22d0c155852701031c9439491c509c63bcc3584073837601cc04080ff1622480207fc1bb00e6020482c87d906ca2c4407f82f3064a2fc4545837d17dd03fe01892170eae125c1ec4081897612940dd80731d2e) (ReplayFast.packedGroup 6 0x68c8e3855d0e92013c5aa896b02861b340aa813f015602042b7805106aa05bc800814b177a2d3c088850313e21dac18f907704e6333c271405180a2049c4724051a38e1d2408d81430db21b44366813f0aa213ac37d876f0aba013c14d859d16c63a8431c89f10dda19845b280a108ae014477b885b0bc20cd41bc8abb063e2d9c13982790cea360a0aac08116b1032e22181548157032c15f811b009e2d54055832502b205ac2f59083043905ae0ac832501022dfa0acc04f16aa046c05581430d9a04fc06582bf0102471c3e481590bd62224195908315ba209438e8b9e82b3049c5b640ab81960afc040811b12fa1bec7dd8841015505562f583028197020408d86fb12d60c9406588ff076a16a2065c04f16aa02044b589f10236050c36686fb238e1c745de88e3076a04a460c408181020c948e3804f16aa032c8e3905902d62682040c325238e417c0278b5501020554065c0cb028505568e39059009e2d5408d84eb02d622dc4d189a7014211440aa846b134a032c8b841559cba0e2c6c54081a38e013c15e4047a38e157402383c9010205548e3804f16aa24dc6cf814282ab286c040c325008e074c8e3855d2072055401880810e863c0c8fd87d50b1e046c8e3855d2072074c59f804f16aa05646f485eb1d5d05664d58b6d18b612f46314081808e00c41b2808117f9055619291c70aba056402391c720be2c445244047864a055402391c702ee40645044177864a013c5aa91c71e121b340a1896e82cf471c2ae8159a22a27c2028c45701421fe43fd87bd10323e744b0903302ee178c28f8197033218f40284155808e485a0a1c55102ce046a048ce8719c1011e8e3809102aa2bcc0a1804707e60d8445f415595ba0a3c4714143812206f42a891c702362bcc765813f02861b347848047808e2f3a04ccb2502f502460488fed013241b451940998122471c7f681bd0aa21d242ae811b13322ddc8018142812327c404c8091066a3cbc5024091a38e026408d81bd09d6024447d83f31e12230c36681548123471c04c811b037a13ac04883f31e121b3450381558dfa3b3a048c099037a2dcc8e38af30aa2046c27587490aba1bf476783690d9a1fe475086ed0f7a206431c8bab014202441fb8cdf07e90246283843708ae02442c3409993e202640de8551238e157408d8af302aa04fc0a186cd1d423c2447d811b238e1d2409f855102861b343768f09175618e45798b7301421544897815b09961ec43d9845715c505564c18249126d02668e38b110132471c0de85510236055409f81430a761b34784891282ab22ec12488ae813306f44f891c70aa2046c275836901321fe43fd851f103221040aa813f028614ec3668f0916e505568e38af30e92157408d81cf20e21b347508f090dda18e44e78bab0142115c1fb40998aa2046c1b487f90ff61ef475e8f9d03da04fc0a18c9f07863f240bb86d902aa056402a809883db1fec42087f910321ef48e38af3023613ac3a4855d039e41c43668ea11e121bb431c89cf175602848198457093a0fd20e7c99f049224ea0dec04f16a9049e08d813f0aa2050c19284eb0df60cec2ce912f02b6049c3d78795172a0ae445387e711263d843bb82db0e421cf434c85c1042a0ea40fd41bb823613ac09f902882cf04fc0a1cf4f098a4012027c325009e2d2a048c1cf14d1013e0278559023602440be824d05fe059c0a1902f1182228417888c88287046c0be804f02ce0d9404882ff02861f3447141439182288c41e814303da28920b3c11b05fe013c1268fed02fa0a6c0dd833d114238bc0b38ea300eb06545a88a7316a6028422b8075126a3aaa0b3c17d05fe046c37d81bb1c5e013c1268167238e14d43a484fb0ab212545a78b5309ea17ac13689f11d0e3a8436686eb0e32167c44383e3047206f435f43038cea1a8443888211ed61eda17fc24d05af3fb45af424d82360d9402781bb0f9a05f4349824d052b23f45de8968849b06ec118817c83db3acc51341bb812228120becb5902d72c448e340918376013e1b2855902fa0f340be809112d6013c8fa811b0ab240e48e384ab09f612542b781a30e9205ac471829b066e27c45a4816f06aa14d48cf88d9063d05f68fa817d12d607b417f8a0483db00c41b291ff16bd05f608d804f12d602440be81ed0df60c948fe83b51f7623fc42082bf043b20945f941ed812225ac027817d238e00c41b2921721020c0a0bec11b02d61bec0f682bf0f922d4c5a78b5102fa2d220f6cb4f02360ed4471416b8ab209345af404f809e2d62055c82512ed0246751836509f6471c048829502d6013c08d803112d607b410e8b5f064a0bfc50f89eb145a1d2416b80ab104a289a10ec8c105fe243a048d1c70122046c2ac91c7009e05ac42388b3092a2424480890f0bd60c9416b88ff104a068c3a48815120905ae751816a83db288c17f8c1482d713ec1b280df02d6077c82991c682d70d7402791c7023642040f6816b0b5247f41da86fb242d07b6900835d02d705bc06f91c709f6156424a856f03461d2480083550a6a341c10e816a81231d0c81e89f0809f471c1b2844106ba47d40b7919109f63ec42ac8fdb092a15bc0d1874920020d5429a8541009e02440f683e70b320b848b584e28037006c2c0435d80620d721ecc1cb16f1021e34a8086879f22e451743cb8b42)) (q (ReplayFast.packedGroup 6 0x42ec5aa4261a196413a126c01518fd092627e83228483117402a884110223e7457e838284630ddc2a68230847b220c5aa423b912e467435c4231872a21f210ecda912ca37c210ac39509ea15b40af86fd0a36439207bc195018e45ec76e80f6833b067476e820f88963cfa0a6c05902990456052843d1cca04546c742058d9a081443340f181d603c467f40ef81de35220b3c2e502cd07ee3b68c8f194210e465641598f1a05620fcc62b03f23c6a03cc00900f107e63a48c4c83e70b4411d41ed8bbe3cf20f3c66103f107962e983b683c700747d441d39242015c63c41cf8266138a0e5c1f303e216544ae41c386d60bbc7f141bd89163154246417782ee3c5a0ddc2010406002466141b9a3ba28620ccc4fb03d1065e2ad8e9e82fb166c53341778aea33da0b5c2712365059e17384e2803300647fc415d8c663e8a0acc7a51916113c64b415582aa24f402b893282ab014c69340bf8c5618d405f8242806300c45354151848a0ada0a1c2131bf904e60e88f5c826304c44e68647137904c632186451381049e18d8e8e82370d145a34109892a0ce2062c41d0cea45ec3e884c5104e22a488440c3887a0542058c1d506e501d6864807a808f00545a6403194da29a452d8f0714a500564f88047006205d41b280c503c6046c00a8075071a213c7ce884b1db602c4061870f238e00c408d8109032a0c940ab91b920562e3c5a58f2b16aa0cd409b88e300aa12542b0917b169e2e4c7c98b5302e23d5a084c0c51409030e023803102ea0d9406281e30236030c00ac0151409030e03a80c5048a00c4179902b1182030c51941078aea1bda062c0c523ea02c48e38575006205d43a48355034640047ae8ab7063e034c0838b9d15a62d540a5813f1b720d9c6dd40c5816200c40ba804706ca079c7ae91f48167079409840b1864a471c0188175008e046c05885730e862d5c5a48b4b0a960e348068f370482213409b84c70d9a281440c826b092a158403486ed03460dd42a08ea116b22d441e986391d7d02c6018807516be04e45a4408183de2d2a018d1f5010225ac17880b1238e00c40408075071a214443b884f1082046c0598b5f06ae19c45ac8a7322760cac8b4845315ba1b3417e40b394e622845ac40b180ea00c4040896b238e3fb4178838d109646c442b87ff02362d7c35f8671016629cc195836915da2b7414485e10be2196c359847f169d020603a838d10963b6c904803180622812037c501008900c64b5808100ea046c2a585e5169600c4800827d0182238c037828f06ce030a037c11b071a213c42084f1231a1b34197832b16ba2b7438e840116a100c608d854b0bca2d2c018832b018900c6018820b02360e34427884109e2463437d87210346215c3ff884b1ed6058c0e58f710bd2070c566820f00de0cd406083690eee419434c873d01622d4c2e0851103f62d52062c8e30b9e030e08d838d109e2104278918d0d9a1bec39085e110ae1ffc426881910963dac31483690eee41945ae8289177a19c4398873b15ba196c376863f0d662d4421b80a11dbd00c60188365060102ce471838d10ae1ffc08440b1894e47b2040c32b010102ae05d855f06f502068fa82d700ea25ac5af80ab0eaa238c8e383650eaa011c22680c1071a215c3d4884f1082046c278808120e21b345ac8add1d160bf2040c365008e1134060835903460e3442b87a90236152c2788b6d0536117c745862f17ba2bbc04b85630cc61c7421280810c9102ae1ac8755238e42a434191110c920344714409d8b5e1842040c0d11e1501d60238b5680a30cc44c0404f8cea0982023c11b009e471c3ab80470ada06540288b55091e13ac2a880750102055c19281bb1bba050c6aa8faf05721ebc3da83670d9a1b444f883751db621dc78480b121aa2eac1f783eb07da1fd434f86a30c3e1d042f1871710da20dc20b867a8103011c08d805106ca1f344b5407593e2013c08d8365008e471c02887cd16aa01d419e8ddd02fa13ac2a286fb09020aac32d86b50d7219c42f086bf110e3adc38c407582fa013c08d8365008e471c02887cd16aa25ac1928b2f1bba485c7f98bd680a3238c8fa91c700a2011c08d8081009e2d542a889f105360cf46ee88a11c5e027437d876f0aba25ac5a880750142115c5a785eb1c6a1b3475086390ee50276275833d0aba198c38e86cd16a6118c1ee835b081202cc1ba914f093e118441586710ee902064f88325008e014419e81950366471c027836502fa10a45fb82bd00be2e1451e8bf117e61cc421b80c705a60e5a02fc46b1479014602884d50102013c5aa8551023613ac02381950366471c2ae8365053602ac3a18a3d086e27c478487690d9a18e433086510f823f7c75d87810ce20cd434f87c310e221cc43d88751db61ef475e87a7108206e48b9809d0946031406184c502ba06bc38c80fb0bd6017c3c487968157014490b408180a2020405581670b7502ae04080510479020602891c70aba020419289f1222a2dfa040c051008e06cc8e3804f02360d9419289f118ea31bc32d9059057a13ac3b28a3d18c22eac366843708d602841bb917118d1014604080511fda23ea040c05102fa1a4c14a804680a30b5c0be8231008f011c50291c7203202ac8e3855d064a014481c8b75238e1574028903912d602ac0278b550f92049c5b14051a3ea) (ReplayFast.packedGroup 6 0x39fc4258edb002e426419f902b0cb9005e00b8734805f0ca4167802e81072efc0cd8b5517660d4419a80832056427c4c24083977e0d445aa8039143a46f449c402f807228c200bce7f109e3e744268ebd0f7a212c76d819b09ce123c2a58567027e40ac0ab90d5193e0f0c186830902560c9c041802f002e1fd41f580a70f161e72069c0d31695004615c8e7f109e3e744268ebd0f7a212c76d819509ce04fc85d815721aa327c1e1881302921b440bc802f0106004400b87970fc21e24161849281af00e450b40d3816641345af40b5807228b2059c039140902765738232809f08241434039808e013c04e88990a5a02d405980f5179a067c0e68f5f05ee058c1a981c7034214fc3c1868301ae00e40c88295055e34d49068a88816b034c059804f01ea34d42a58bd707262fda059c04f039a058c04e83531132067c29f853d0a5a03d469a80b501661e0a067c15d03810276027809d019e04042788855109e21040808d3517fa4634366807319a9040617d8d351701033e04e804f01ea040469a80cf17f904060278d35013a0bec5c0409d809e03d417d8d35013a2d7a069c04f05f62d6a067cbfb1ad618a204ec54b16b635ac09e4087864e246a033c29916b1008602782f7009e019c010804f1a6a021c15b827c810f15dc0278261004203d454b80870202013430b8033039a058c34e90ab038e3684296853d019e034c04e82328203013c0e68d35010e058c6b08add1aa20252010c04f05ee013c033802104c2013c0438577006601341538d35039a058c34e90ab038e14b429e80cf01a6027473d8b2c813b1f5c73d81252042120a010c04f00ce013c0e68163010e0984010836b0d3a42ac0e3852d0a7a01cc2ab810b0202027420584a904d502762d9866907b23c32010c04f010e098407a809d0066073434e90ab1b4214b429c829b004208cc542402182c615d430b905b0a16008204ec033009e34d40e681631ac2021c13080f50aea1a7485581c71b4214b429c80c101a61a3414d829f031600841198cf914de2c247258e41048e3862010c617164a2b9c04e871300422ba4092429f809e07340b1905b0322185c2808b550c4e08cc53d429b8a7e14b472c4087810e238a14aca470fae009c16c40678066019c0e6898e810f013c0e68d35010e0a9c1d3408795ba0cc4043426ba3e636a2130c2fb009d0906382909281eb0bb4027c047009e0d4c5d980f5083d072626787091e3103d667d804e810f0c9c5fd404f92d6013c07a80870392056c20f8ed1211d07260438b4881cf0b4478580e6809f25ac04380f509e6013c2a5826b0482107c0008f5b109e3e74279854b04c20c9c0e4865b1b8e0a6c3b24261951237445eb424192d6021c02780010a9613cc1358f5b109e3e74120826106022faa130c4f304c2374454e426b921e23f413088fe848323fc5fb8a89189e2f5a0e4caef15e2098457f415d82ba18d47d18ad31e19021e1a780f512d6021c0e481a30e92400418f808f04822d0c4f486cd0ac209aa0e4c2eb03910a2e04a828b061d07264b580f5010e05bc1a785750462196c15487650aae1b3408181c92176057431a829484630b9c56e4087810e400406082db12d6000411840cd8ac23a1c066859e84830bbc2ba87eb1dda08fc5698f0d0ec908c65ac823114e5021e16d896b01ea0bbc14f8b5f16b20b9c56e820b010e3d6c42687bd10963dac42784f30a962d2c5ad819b0e7e22940d888d521d62d4c04b8b510ce2158c331846107ba104446d8b4f04823b9a043c2e708be3d6c426881910963dac427875709e604dc09f8b550ac221045a58b5b0e7e1bec12090eb169e13f486484ad1f122d441ba86cd01420fd4043871885cf0c9c5a5429f85b625ac177829e84cb30f4620826515390a7e2a58f5b109e3e745ac8b5b04ca29ca118c0530532348207acb5d01ea2d7a0d9c2371a2d03d604082db05ce0bcc4b58f5b109a3af45ad8fef16aa107c7ad884b1ed643b431486fb0d261ccc0d18307109e2104426889b09e606cc2a5801505aa40041a380c10fe21fcc3f788450fb60cc407a8b5108ca08c45a940f59eb6215c3d480150142115420080f500a60a7a179c2db05ce25ac7ad884f1f3a152c5ad8b5904ca000453942e792d63d6c4278f9d05de0be45a48dd114e50b6e02788e2828312541d7404f808e050402783531766107a0a0c3a3009f011c027896b0282249416d41418272004c040404f808e25ac0a0804f0f0e0b6e1808b5e83a311642f58468838b198c3b2404f896a1f7c060804f16b22d7c7ad82f31095013e4be84b501820bbc3ef854b130625dc4bf8447009e13c42bd414183a2152c17381a3069605040e280c105b62d647ad82fd10950b9e17f82e712d50c067c38b4885ff07443ef8b590d1a2d7c3c88b5285fb03045af82f3809e2d4a173cb491696332c1948c4285cb1cd44c342db92fa260c4bb8675088e23b216bc88d1a2d0b4e00a8084846308c43ae83cb0e3108c636a86cf0b9106ae19891c9109e2104426889b09e2152c2b386d70f5a1d7438c81ab07d20f2a0fdc439046105660ac81fa833315640cc401981fa0062166c745078d05a624c81688223136408842179a0a085a15ccf5b18fa213a155c2ab18ed0ade1938b7e8557311c6fc8ab285370b345aa429595a62d52147c299127d09f61538adc84d7)))) (q (q (ReplayFast.packedGroup 6 0x2a644ec88c9151a031c10a406d831201f4143863908e605fa020c3050a0e15bc02291a500da04dc0c483d7029e39c4020813d01c608cc46888cd119d01b618285070ade01142a991a50dde01b490680f880db0c140c2817900da0ef487a804e8083185c2388e710081002e031856f00020c14283800b02260dcc15482a51a7e0e047698b550a4e14a47f89127008a43741378fd90dde154c283816b1c9a06440b2816101aa0b445928d1910de10d459d8bad0eb60864102416b878205aa0bcc05d070905ae377821c8227069c089413d80920352095c5390639044e00681b281f32a1c4ec8a9d113e2a6a069c0e3106605e203dcd0105a1002e28380010e9e3d1c88683730f06154c2948ff1224e13843868e2901a60aa41c481910016001c7638ea700f5034e3638e7280eb080c100859b00160b42031cb570072018a035c15f068a1eec7d9406396ae01ac177806316ba2d7c07c8a0480d70004539806b0002018c03a82a716ba2d7c2a58b5b09e21bec42a845b1096213c4b58b591ed621047ce90ed0e4204ac338811280d7018c176806b00c60bec1768a0516be034c07cc1951f322d22069cb7111ba2f4203acb5b16ae281442a884f1f3a25ac79688e280d728ac1258bc680c700047a48fed00c634d41824063869a3fb47a4800100c60a9c1b981d70609018e09e834d221a1c243868fed1e92000403182a906e608d40e081e080c7067c7a48001150200041a68f491fda1d3c4fb8783221a1c34384825b1d8e08e409e8305027603e4267806306e205ac7ec826a80c70c1409d874f001201d4069400f80d6018c0b8800f058e0ba20a0c159165504f60cf8f4900222f1209dc501027501d6280874f0ae6157c0a08075039206940c48295046504ee0a2813a80130024002879e80eb0a5c03a81ab046501d614b8501092a062401e807481a70574069813c81f33d2430b84fd01f1071e0088a94833f067c0d0c01116ad067e7f681a1069a3d24000819f055207f41b9910d0b2e195c0eb81c1830e3dbc0e48ff11c52001c0d5804e833f00040d0850101f2071c5b681c114ea17b40cf82099bd20dc472a40f99e920d3459280f91a7239cc7f885ae8383071c5b6800103423d240268617150e17b40e041c7800229cc5ac82b116ad07060eb8de883573ea409d41a19e921b0a0cfc29911c9062e153837281eb152c42a857f01ea272a0bccda7035e356a0aed1d90441034e2af8ff1224e3c2c11b8007016e013c2d980d2828b1f5c5238fa9095a001c7858ff0827b14042af8ff1027a12c40a28e731fba013a09ec13d070e0094069413d816e013c2da80d2827714043eb85c509623fc40a28d011ce5017602e8a99187217bc608412b96b629cc82e8b4e81f3185c69c859301f104960f08372822711fc82b410b886e044c481821f1b19040621981591cc6087c72940f99a723c7c124409b89e6055c3dc809a81eb114c4df40d384fe0a1c11c8664818b1024470840a810717c48d0402f865230fa00bcc41209a2fe2008c02f16aa004484c80db066a020c059401180222d54273854b0afa02cc0698017014f0bb44b54083832a427c5a4405785f615dc01c801101be131c041402f96ba004402b8081016600bc1a6874f0f0619c4341842116a500be5aa84e701660204183810b05f600bc09e812516bd00be16a8b5f032a139c2a5857d109e2104426884b005e2d6a02bcb5d0166031402b8b5916aa00440ca80f501023d24273854b0afa213c420810b16b62d441768b4902be03e48699199169d015e0628b5509ce152c2be884d0166213c420889b10963dac5ac805716b61b5c8c08b5e80af042c0088b55032a03d422f84e70a9615f442b87a9109e20444258f6b16be2d4439983dd014e2d3c02b85d0818b2d54273854b002202042be80b3032a212c41080c5069a1d3c7a48b530892031c260911316b503165a98b59018a2d7a07cc6fd0ac903d622f84e70a9615f442688190142190476f80f4814f118475686710182029c3b840f589ce152c2be884d1136028432085471992235202bc05701f1029e26290d2802f213c7ce884d0f7a212c76d8195027e055c86a89db193d0046471801100262d54059801709ce03d408081d7014e1c5442141259cfe213c420884d109606542738dfb005e2fa2053c0a716b63d245af4101802639fc4278f9d02021c54092912f12d504964c287bf21750406080812b1cfe213c7ce84e71e9204ec8148998820339fc4278f9d09ce1dbc6fd813b2052261207ac01100262d540598017060e0b547f680f505da04045bb87ad1885040673f884f108221344258195237200bc4cb40f585de2d6a008c0f500220bdc0928b551cfe213c42084e716b22d2428c8a7281eb03d45ad4011824a03d45aa80b31cfe213c7ce8017060e139c2a581010f9604f47fd8011116244bc4cc401196da00444c2413d988237ec5f3413b89ce04fc2d68b76825746e44ca412585da042e4b580b323722d52080c0f516aa46fc46f8f5081eb0bbc00b8f4916aa02cc27380d396be029e6fd8b488107052c0f08da8805f1bec7b584e7091e152c2b386d70f5a43b441d87330e3204ec2e085a50fea06ac31088690fc216441608490802f2d2c0698b55016639fc4258edb227218745aa801701660bb473f884b1db644e414e401781a62d5401c8083005e) (q (ReplayFast.packedGroup 6 0x40743b2400380161d240018d950ac22bcc0d04003800e002c00180010e16010a003c00700163b440008003007d001e000800300161f2c1828d35000d010e01c8a7c807f00fc1b68f4500ae29f201fc00300020bec0058ed116aa2adc3a4837303c215bc2ae8d650a0a3e5c67086cd0dca1ca4392865120c200b401f831d0a72138c0a9903f127d00fe74181ce805b0e6c1cf8486800f19cc570400380161d2400080451666000c2ba8d3503460d2c182831f063a3b447418373029606fc01f8043000e0b4478585970b361b1c3b2827704f208cc782802c8087000402280031a6a0d2c182800b0e92068c18e8373037e00fc7418ab7063e012459980b700860194330827704661ca439687271f2e193c71d40658eca3ea414340439d0615d459980d10bba0b4402185970d8e07dc71f8176807f3a0c03f84c90832142483d80071159000e000804500922ccc00587cb1df204f406c90d7008600fc55b80b71d1e08e40328ed105f6052c03781e106e6000c18982cd00ce2adc7cb83db0eca3d0c13b8e8701ba193c119406f8aba35947cb8feb00cf1ca439281ec80cb3be459990d7008600fc06c85710f960c14339806706da019430b806f013101962858065073a2b1401a817b0465026686b8ef90c2e123411980c91f520f6a033c3050ce61f2c03381a080df1a244244067892a140409d84e3013208ca022c00b0e921f2c02281a306961a1c748831f063a2adc1688f0b1a320f6c3b283e104f200e44798ba308de2f0a022c06705f6002c022836d1da21492001c68914022adc3a4823704723ca47cd85cd0bae01bc13b81f70eca1da400180070e56149c0b9406f84663ffc2394067801601141b687cb00020c140338a010bb2346434488951dea01bc37884950a0215846708e870bae138c0c28181177608ca037c00100161f2c3448ef51a3222542ec8a01060a1d9474385d7014e027401d4067801600041828673008a2adc1b6806f00ce06842808561006a049c2b08c3523b2258c00681f280df19cc0f28203163e080478085930b36000c0fb8bdb01a6125403740d380062d54032814f0de20e440de810101a5019e022800b06da019c2b08ce1013b09dc02d404580161f2c3a48001013a3b4455b82fb06e607842b7855d1aca14147cb8ce10dca1ca437087250ca2418412d8277008a08cc0718abb00fd011603a812b0089038e11990690bbd029e74182d1000e05840fb84e3031e08ca04ec001060a002c3a480a71fe20c7429c853300ce140409d804506e600d40c1818d013a024206ac4f10b7a4632053c00b00020c143398e8300ea0dcc0c68187034204ec257864b06fa08ca033c00100160c1433981a080c723745b6403d89d6257a005c00b00c607547d5816d09a21a1c83a84db0696000459481a31a6a00f415482a70b1216342958ff1224e04cc2ee8467060a1cbc0e185970b3608ba01ec00b00c6075487f400b80c6002c15381dd11562d5401e806710fe23dc675846d08fa0dcc036c3351bba289c5118a2d19b62892033c03d00c6002c15381dd1f8e22ac5aa806718862f4409f85510df6237c802406796aa019c59c8b5a80cf18ec620403d80c6002c15381dd1f8e00f443f82fb11ee33ac236847d130626044be897312ea06b44bb403d814e2d74031800b11562d5403181dd1156000418286ef009a104c30b805d111e2d6a005c00114e6002c01e88e3140a018c5ae815700a60bbc7938b5f16b613e437d8d53147e2f7c5aa8b5323222d6201ec0a70017018c000800b06da0dc40ed80e31e9200f44a4893f00ce232406a80ff00d903567a48949119214140898ea300db275c0ab8b450f8e3e741df8a7880cf2d546ee89d8807b0004031856f0016038c28280f91e92076c1b8836d02aa019c3ec80ff00fe01b45aa814b027e00f40298d1480db000406a406782aa0004031800b01c614141b68f4903b60dc4036811316aa052c09f803d00ce36e2089c1130ab205743eb81451f0501b60aa800100c615bc00580e30a0a03e47a481db06e23a8c2ad82a300fe01b45aa814b027e00f402980671a2500f609f84ed007a2302036c88506be08cc03687291f0503562ac888303d20354140415580c6002c0ed896a81ff1f642828f491fb611ec3038559224e3da420386b7047203fc1bc817d0d2103e61018c21008a164c382851481c7018c00581db0d850356356823281a7351469d849d1a2901f603d8d2b041a34ca03dcd37025e3842036c3ff04b900f681487af1db623ec8bb88e48017018c000800b1eb23b2417d8b55029601b419a836b00f601f459e807f007a25aa03ec07d027e37746d1806713b101f64be828f1bb501ee19a8f5916aa22cc6ee88c080db052c8938373008309c4135403d827e37740aa8d108017018c00591a516aa0dac1a683350ade000418286ef0a0e0e042a98ed30a4e010401e806d03020f5c0a78e71214a009c09e80e30b26165c2db85b11a3620cc38984e300f62cf47be816880f7108c736892d125633d4494406d8002018c2b7800b069a0c1428385530702149c020803d0a5a14ac8d286ef06d606440b28161027a034c13a802300f60c8201ec305030a00740fb85930b2e1c4c01e883f09c501060008063060a141c2b7800b0702149c0228ed30aa646945aa836b069a010459e8f7d00da10dc9068a91150e) (ReplayFast.packedGroup 6 0x10c49c8a711309010e4cc8beb054228ca01fc03f130e2f5c50f8b0d1bb900fe1058b77149231d448e89ad032a3fd414c805309da3a6c3668d13147e03041ed807f1d4e31a2016c009003a0bec00f8b5505de0044016819b120e2f8c4c8815b1a1a1ecc36681c5182d00b6004801d05f6007c008800316f9007e24a84ff0ac21b9c38f8f79006a007a014c009003a082c00182a90cb61d94394872b0e4a040c35886310d1e338c0028838803f1d9c3b2913300523a1c298866322f204b4120401d8012082c00e82a906e2007c339855d20a6089c8d28803078a2d540a5820b00ba00b201dc20b010500b68df8dc2803f007415480070006007c00e837105520dac0038003005a00fc5af8de1009615a2016cbf5004f00ec5fe401d803a2d6a00fcbf9188230cc4858c3900720d8c517401d8012082c001801f003a196c5c2876502061d1c3a2802715ca1212013d0590cb613ec7d88199050100761058027060a002400f800f0aba001c0018043005a1bec024805709f2007451685ed05320ed43918a2322fe289a02bc73f132624e42f6834320aa12e485040499182179c45a402d800600240038027003e010c1058305001e157461e8a331332243c2f6829900a606740168c268087082c182800f17fa1bec47f8bf7143e206c4c3401f807e082c0138305000e002400181e10086196c148876505c6007a021c0430092012c5158907003a2642025c6fb0a96217c22d80b4809330dc2a5820b10aa213c7ce890f04ca2662021cbfd0df600ec4d48a4318e2206c48b403b8df6152c22d8bf6804f001c004820b000619cc013865b16161d942ab8103007607340b180ce8077002400180070ce6009c176803b0cb61d943668043009603545154043986e196c3b286cd0a9613c42be884f108241c45b9403b8012196c3b286cd0ce60bb40038003007603545218c45008a33642e5403b98e6311c2788cee804f0bb401381cd074d009e01d80430df601240258a2b1d72009c5b6404b8e7e066c826811b17c5012639f89090bda241c278904d20aa0d04461404380862fac37e8c37004e30f2021c927125a27f43ee403b841600ec02186fb0092290c0138a44809301142f6806318e1011602286fb0e4213c45fa4045910e22448798f8104b1010e63a8c730a960aaa01dc917123a244446e88c4805b45fc84a402789e217b4828885c803f082c6ed8dcf00b6084c0f18d1e800f002406d8d6306d6007c17d837f1e8a052c5aa80270022001c6d1813f1321009e32d8146803f002406d836b1ac6082c0018019199a068418a87430ae612542b0850102123d9c05f8126803b44a40ab8f94803333ec182400f869e02c2004c081000700040138003054e0d24005800914e5002e0ee837280132d5c000800b0f96000c15380130032007c013813906920bbc01d86cd005a0dcc2b08ce10012441c7d48a47003a09dc7c983190c2e0b740228217009206bc30c8dc28013002c01383490006004c3e582a706e641dc01d874900120bbc09c801f00321b34000800f008601142798f5b109e2104024804b14ca4634534404b9b26285a024cf5b109e3e742a585f301362e3c060804b023e06bc085404581ea213c42080451396273c278918c808b45a44bf4043821a09e46948232801f07940078616805b00b45aa403b956e002a013c01f00321b34001800b004e00ec0ee8f4480773b445aa8787005b00444bd8ff51425009e361801f85f6002c00180130002075c026861700ba37a200cc00b00060a9c000801906920db47cb855d0ac22d5400f802d038e016c3eb814b0439007e00580191f2e15845aa855d0eca0db41a487490dda000c00082fb009a467401681c7003e406c013821c805b1d94153812300ea09e401d401f8006002c17d80130002013430b874900e63e5c2ae876507b61bb415382330312018400f803b026a08dc7f2401f84660c4c13f80fd1cf6043c1658b2b005a3a1a00cc00b0e920024376800300260a9c000801903ba3e5c3b285270ac23fc48938277003e2dbc83b82df05ba3a1c0e382ef03ba075c00786170a1e08cc13681170281003e0078042803f002c00c8f970ac2000c0ee8001038e000400580191f2e3fc4001807503ae15840a58765224e09dc5aa81dd054e007c008897b027e36bc1068db0805b315c0ac40198316000a003c8f305322f0a001c0190552002c00183710692001c55b82a505121d2417782ed000200b424a85610dd6338466e827b06320c7c16e853306fa01066e7820904223732016c349000e1d240168769224e09c40a5826a805b198413986f105920c6200cc00114e6000c1a4800b156e1d2400482ed000200642b7855d15e6338483b8041092a13ec441803500ee024401684e302ce05c428b804380fa01ec09781428083002c0018349003215746708af30cc2010417782d50eae0004183824506ca1bc435d82c9164a0c6413b83330fda1f941618e171c8e086c72d401980060d241b9800b156e010417782ed0e9200040f091890aea40040b7831f063a08e436282e105ba006424a8561019a3654083811106fa177a00cc6c51db21bc4402866104660064143404180060bb41a4800b06e63e5c2ae81e1007f00e45ab401f80f6007c59a40038016000c1b580070e922b2c1398371000e1d243b483b3224e3ac402040079f2e))) (q (q (ReplayFast.packedGroup 6 0x22ac5aa81dd06e60cd46ee8033143100262f6800880572604006c00d0089008e1988b5c80270cc456e400d8006003400982f70056064c0f88023009500ae00180bc8027004c3a4800d008200a41b5912715963e5a009c003046100360018543006a01040148013001a00ac008400d80063bb478d800d01261d24001836b01ce0c7201ac00300820bdc0e5801315ba075c17d8035007e1814761811c807f000c01481bb039605d4642808b0f9634d411f85950b3218441198a99153a014c46e89d8806b000c56e82fb05ee072c3f5801300e2018430b805d061600d404588e109661d2411f8cc70ac600fc870404196ae15743398acf0a0e07646668fe90b0e40bc23680150081012e12f828315b9010e0088f4906fe0202020cbff180630246008cbb180900ae2b08768805300a40408029000615dc84c802b00722cda015c02905d60bbc84c80110ac2000c015804b1b9a09a402080431e3637b2025c00306e20a2a024c28d12f901062a5832700822fda021cdd5036e095412786531aba320c6e6404197fa2a248d58bf88053010c17580290692011400185c303263a840e5912680530104022801300060bbc024802914dd0126022804906e2330404a8011000612542b081f919c101260018011092a15846e68cd719c2093c0fc8dd48053152c01440438e1e2722020c349004e000c1b28577002200e424a804305da07840248aeb0e9215843b4837319ae0bac357819303f20a24775831905ba0102024c0390aee0bb40f080430022125400180450e923d942b087690176335c175819303f200b2022c02716b9010e176834900060bac15a80390aee049201fc4950abe02bc8e8403b8c0a3c8c0444035861632141f2402d84ce1eaa014cafb15f246ac57f4027866200860018adc803b113c2f783b880333b342948018802f2c6415e40098bde3242003c225129a253c7008e5e800700040038003001222ac0ee8b55002e1c5447b8f4519d621fc47a846d003a018c0148aad15522a9c66d8aaa803b21fc21b82fb19d63d145aa801d004e04fc01683290042304a016c3291839009e7a28734803b0bec5aa8d69003a2fc45f7802180b205341bb84c31ea500764d589a3134200744d24017800e00244558b5503ba000c00b8021155e019c339855d00260e944a78ecd19fa2b5455f8ab919b62b22010c017000e00244558b5503ba0a9c0108027027e00b42ae801300160e947668cfd066a00be6ee803313c2277c30c83d513c500b60038009002e0084153802711562d540ee8373066a3774194803313d9009e45581dd11ea018c3398013074a42c44a28225129a185c6f14021802e001c00488ab16aa077415380030042250c47a8b3f06e62a9c5548f2100662772010c04d082619cc41e8aa7155a2ac47838aa8803f312c6538ca3190e326c0ad86ff0bde362200cc47d15ae456a00bc017000e00244558b5503ba0a9c0018019060a007c017855d0026002c1d282271d9a003c19a8437132a377430c8a510772296200fc8ab02960c145aa81dd003e04fc0108013074a120459e86ef001e0dcc11d83351bba0f3c2d18dbc80430c144558b5503ba07bc2ae800b074a3b3467e800f00d9007e00f801305c9007e0cd88ab16aa15441828cfb0e6a15741d28cfd132626344cc80c31315006600b8019001100762f783d4803319cc0f7401780062d2a004cb57000e0064004801301be0084008802d002e000c00e8a890092010a00eca9902ea152c278801d13b2152c42f8a9c803b00fc55988b113b9005e00c8003002e2fe406b904d1881005e00380090032005c008801301be00840018027003a012c61e401d803a012c519401d89e215848268829109e21048b486cd003a04dc1d88f8909fa305200ed04d0292266200bc01301be008400182ed009a007400b8a2e803b007400f8b6d03d628b200fc54b0562007c5208a370df6074200fd04d17d50076278803b003a0ac463a8dfb148900766238045146900660d080091ac60c543a183bb0ae6001c1538003092a158401a8f6706fe02fc00c804d0a0202b40f48e7704fe3a340d48ad30cc202340f34007800200740328673000e016c03a807700ae13ec00f8c3b00f62a7202bc06f000e2d5402b82ef150d015e00e806500ee01d402d819b0ce6001c182805700e601ee54c85e713b101ce039815713dd01de3398d631e8a006203ac06f000e014a037c00100dd01ce469903f0f661b340e28ac280df016c00e80650ce60b540038305003e3d145aa8d6303aa250409f84ed153a27641a0879a80cf0ca456c406580b6001c031c3291505016e00380031511015e152800e803b001c1d5801d0552000c04080110cb615843b28d950e8e0004001810304860414242405392820bb4543401d800200740048007009305d4001804921322a5401c825115110126182801f038d00760008003000e002400e804912960bb45514049807e00e4543909905da010e4a8904d126500fe54f82ed128500760038009003a00fc4a582fb15a100fe0088a99005b0bec00f4029955e0bec4a1401d800e000c4648a9514ee00e427889d9071e2a5a003c0090006001c00e82ef05f600a400f8b55029600b47a2837103aa154401f819b0086012409f878f207e3f2436687af0f621d9476d87bd0cc644a40d88a2501422302024c2ef05f6) (ReplayFast.packedGroup 6 0x25ac0148be5169100260ff80088017005400e87d9002e007c005891f004e24ba005c4750056002c0078b390479007e2ad909b002e00545c5801f004a156c005802b16322d542a7848f0e6615ac7f78195066220bc02b8522803f007c5aa855b213619bc00a8a0a803f156c84d8015002e2e2c012800b167200aa005c01f003a002c2ad80171262426c126401f802a002c19880211811007600e804703aa201a00ec0df0ab611d401783dd1d46007c0108fb1110613347548ef90039007e06f801e803b00748a5402f802e00bc01880df01b2156c23a8bb51fb636742228b9a8063037c0dc402f81be0cc42ad84750b0a141c403802103bd002e00a800a80573ec4283896a801711d4441855b1fb6160c00b8b55005604fc01780310016359c1988b9b176a13dc50c400b9f6211d400584cf0ab6005c039911105a500c67d884750016133c2ad8017004201cc8888084805f3ec423a800b099e156c00b802f004201cc490911106522452017cfb10016133c00b802f06622482017c9c90662021a015cfb10a0e01947d88507002e014200fcfb10a0e077c403400b88ea220c7d88507003e2d542ad8fdb00163efc84d84cf002e0cc44d78a4b05a6443419a8ddc804b1f6400f855b21362e2200fc55b1fb611d4441800b065a003e00b8b5c801700bc773801e800b00142358021005600c426683a11efa08a455084310c620dc441186b9001e16dc187400588d60014010802b110600c426683a104522a8421886310d5600ec2d880370069001623580050d5601bc039808f0a520322002c05f08d6160c02d803b000a023c77c804f04a601da002c46b000a01d4217400580be016c01d8063008200542358583099a13741cc839f00c218c42c2858d0a56077c00286010c1201aa002c0150b062e3400a805b00be00ec031804114162e1c00a805b00be00ec031804107320184338846b099a16340ef804f000a002c7ff802500da00f4399801511de2f6417a8c0480db31e463d831712422ad40e9886280d7167c30a82f10dde1b2c15d8c09144201ac0da8c4880d701ac5ec406388d6160c129806e807701c401d405b80f608b405c801508d623a402d8d3d00da018a03dc22b1df20a1203bc0c900eb14a4039c5851406162a031c0631a1d0186235806e80b7016c030403b8c0a00ec4118025032d01c631585ab001d01be2198431099a46da036c06d1a8634f2036cd4301e1019e10787a11db6208443c4065804225c2031c0eb01ca342202dc0e900b5018607680f301dd015e1e9805680bb0084023405b9a8603b40708d7c802709140094059848a150a01dc2450075015e1038adc809f013c56e4053848a0b5a026c24503f1012e12280aa80930914090404185022b7201fc2451dd900d612281f480630914216402f881a2b72015c2450fd5007e5c88adc803b09148af4019848a0ad2007c2450cd9002e1438adc801309fc56e4007862202a406387a104c64052001c009000e0acc0ee800315ba0cc426b800315ba0c9c19888ab16aa003400382b3001600244be813f11ea1544156800f191a32cc6588caf158e319c2f8855d0df63e5c3668d90801f22ac5aa800d000e0acc004897d027e23d41568b97179629fc2f883a507aa2e92004c8f5000e0acc15688ab03ba00247a28227074a046468f90b11a6237941d6802e8013001c15981dd0006002459f866a801323d400382b300161a34156800315ba003c30b801908ee156c19882190012399c1348257003900260048222803b387c7228ee50fd6031200cc00f11ea001c159800b0d1a0a240ee800315ba0cc410c80191bd619146528c8901963272007c00f11ea001c159800b0d1a0ab40ee800315ba21fc6758119066208646f5864519122b0402c8d1c801f23d400382b300161a3414481dd001a000c56e8027138e08644ea89b901962744675866b0262003a00cccb7195208643228114801f04544e0400b800e0acc15688ab03ba11b443f800b08e20062005c1dd08da089c43f82bf000e0acc15688ab16aa00340018add0c2e002c335801f0062003c1988cbc801f007401a85eb001e00ac561403586623252015c5ed0aa2003c4e18ca9027e01640ab86d719d1007656d89d3194e0074649401f8006001c15981dd08da089c455800b0cd621fc15682bf16aa003456e8617003e2e944be8b971e42285200fc01f0c8a00ac01785ef1dae2a02017ca790bda2e62015c00f06622e6a00fc975174e3e3c5d4400f889e1914730400b8dea1a2433382c4800f22ac01b8b5503ba00340018add0056414c7f48f45044e0e9400585030c2e10dc23690b1066a001c01780351bba003c1468033149e295c30c83b8801f00ac005833511562d5400681dd1fd23d141d290530a0600dc30b822708da42c4003802f006a377421b84e516b22d54247800315ba40dc007801d14a20c9c3858c5c801f007c0078a58806b000c56e803f006a26ec4df89bd019626c201fc00300922b7201ac0351bae26d201ac645206e26dc4e2867503f500be003802b00160cd40ee90530a060e947a28fe9115600dc5aa800d00062b7401a803f005e0d24182403f9386377452d40358066002a017c327135a31d400e8c60800f00ac0058335115607748298503074a42c4113846d1e8a00dc7f4861716aa0034003813f005d00ae013802b004e)) (q (ReplayFast.packedGroup 4 0x2c5c01681db22fe25ac5a7812900aa2d5400d8ce51a05002600280df064e2d2c0088a05002e2d5c0058b59003e00240a8802d03b63a8c4b58b4f02ae117407b886508c62d4a00fc32716960044502801716ae156c0248b55008e004e02286731f2e20044b540058026001417340138046011c0078b570ab615bc04f80df0ce601643b48ea312d600fc470804d169e015403c8cbe800b00440028047001e2d5c0098b5d0aba1d247bd8ce10b6618ac25f4005808e003c5ab8a0501be002c0028b51000e2d4a00ec011140a2d240af8047001e2d5c00e80230e922b2c7bd401d808e003c5ab856f013e0044502819501be0cd48b987c50f7a0cc45ae86730e9225ac64f8b5509f64694024804b06de0022008c1a3008e00e40198b571652075483a8010802f011c007c00f0165004602983d11a2d003e007801f002e371c0084017803a2d7c007801f16ba152400b904b169500760078043003d003e00e8b5b001e010c5af400f801e2d2c00e8b5b14e20bbc5a4400f803a2d6c7a48b5f004a003c471402596b200745ad8f4916be117c0148b490a96339a00ec025003a2d7a012c02100522d2442a884b1db644e45a587cb0045007e010801f16be00440348022803f2d6c00ec8dd00522d2200bcf4916be00a45a48011113e371c5ae400f801a) (ReplayFast.packedGroup 3 0x88e3000625ac0068046800700044718175002e2d5c00a8b4d004222ac00181dd16aa359c2768a051d322cfc5a78b5106ee131c0528c648003017406f8005000e00245028047104600cc0ea800b06e6000400c400980122d641498015169a001c0028097001e3a8c7698b4f12d6117402a815701f6019c3d18b531f3a1b7c79884fb098d003e00280df10450026003800501be002c4114007802e2d5a002c2e7008e003c5ab8005002200745028349224e001c024801316a9001e0048b51002228140038b53000a011c00e8349224e003c5ab80a301be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26848 : (runProg 6 (evenMask 217) (s26848,get4 s26848 0) p26848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h26 h30 h64 h78 h87 h90 h92 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have good : Claims4 f s26848 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3620,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z983 u81 81) u87 87),Z5220,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1982,(R (R Z5610 u26 26) u90 90),Z1982,Z1982⟩,⟨Z2667,Z7412,Z2667,Z2667⟩⟩,⟨⟨Z193,Z3842,Z193,Z193⟩,⟨(R Z1143 u94 94),(R (R Z5337 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2095,Z5789,Z2095,Z2095⟩,Z2819⟩,⟨⟨Z382,(R (R Z4829 u26 26) u90 90),Z382,Z382⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5443,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u107 Z2272 107),(R Z6715 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u92 Z594 92),(R (R Z4977 u23 23) u87 87),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1772,(R (R Z5539 u23 23) u87 87),Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),Z6978,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1017 92),(R (R Z5237 u26 26) u90 90),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2022,(R (R Z5633 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u49 Z2693 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3880,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1224 u23 23),Z5356,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2177,Z5828,Z2177,Z2177⟩,(R Z2865 u64 64)⟩,⟨⟨Z403,Z4866,Z403,Z403⟩,⟨(R Z1517 u94 94),Z5478,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),Z6779,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u109 Z659 109),Z5003,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1828 107),(R (R Z5560 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R Z7174 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1093 u81 81),Z5257,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2054,(R (R Z5651 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2748,Z7609,Z2748,Z2748⟩⟩,⟨⟨Z300,(R (R Z4771 u26 26) u90 90),Z300,Z300⟩,⟨(R (R Z1275 u17 17) u26 26),Z5395,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨(R u43 Z2222 43),Z5972,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u14 Z477 14),(R (R Z4939 u26 26) u90 90),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1585,Z5503,Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3127⟩,⟨⟨Z772,Z5034,Z772,Z772⟩,⟨Z1876,(R (R Z5576 u23 23) u87 87),Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩⟩,⟨⟨⟨Z172,Z3774,Z172,Z172⟩,⟨(R u30 Z1109 30),Z5298,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2076,Z5724,Z2076,Z2076⟩,⟨Z2778,Z7833,Z2778,Z2778⟩⟩,⟨⟨Z354,Z4812,Z354,Z354⟩,⟨(R u92 Z1390 92),(R (R Z5420 u23 23) u87 87),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2240 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2973⟩,⟨⟨(R u107 Z542 107),Z4960,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1623 u87 87),(R (R Z5521 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2361 109),Z6934,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3201⟩,⟨⟨(R Z825 u78 78),Z5200,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1925 109),(R (R Z5592 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5224 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1990,(R (R Z5616 u26 26) u90 90),Z1990,Z1990⟩,⟨Z2672,(R (R Z7422 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,(R (R Z5341 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2099,Z5794,Z2099,Z2099⟩,(R Z2835 u87 87)⟩,⟨⟨Z388,(R (R Z4834 u26 26) u90 90),Z388,Z388⟩,⟨(R u30 Z1467 30),Z5451,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2276 107),Z6719,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u92 Z605 92),(R (R Z4982 u26 26) u90 90),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1778 u97 97),(R (R Z5548 u23 23) u87 87),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R Z2484 u128 128),Z6988,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1029 92),(R (R Z5241 u26 26) u90 90),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2038,(R (R Z5638 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u113 Z2713 113),Z7507,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,Z3884,Z276,Z276⟩,⟨Z1242,Z5365,Z1242,Z1242⟩,⟨Z2201,Z5837,Z2201,Z2201⟩,Z2872⟩,⟨⟨(R u1 Z423 1),Z4898,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 (R u14 Z1529 14) 30),Z5483,(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,⟨(R u109 Z2315 109),Z6790,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u92 Z3093 92)⟩,⟨⟨(R Z665 u78 78),Z5007,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1840,(R (R Z5564 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2531 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3399⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨(R u30 Z1097 30),Z5267,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2058,Z5670,Z2058,Z2058⟩,⟨Z2756,Z7662,Z2756,Z2756⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4786 u26 26) u90 90),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1293,Z5400,Z1293,Z1293⟩,⟨(R u107 Z2226 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z507 u78 78),Z4946,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1599,(R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90),Z1599,Z1599⟩,⟨(R u45 Z2332 45),Z6889,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z776,Z5042,Z776,Z776⟩,⟨Z1885,(R (R Z5580 u23 23) u87 87),Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R Z7295 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩⟩,⟨⟨⟨Z179,Z3810,Z179,Z179⟩,⟨(R u30 Z1113 30),Z5309,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2082,Z5737,Z2082,Z2082⟩,⟨Z2783,(R (R Z7845 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z360,(R (R Z4816 u23 23) u87 87),Z360,Z360⟩,⟨Z1412,(R (R Z5428 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2244 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2986⟩,⟨⟨(R u107 Z551 107),Z4965,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5526 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6942,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R (R Z904 u17 17) u26 26),Z5204,(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1949,(R (R Z5596 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2642,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2642,Z2642⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R (R Z5228 u23 23) u87 87),Z993,Z993⟩,⟨Z1994,(R (R Z5622 u26 26) u90 90),Z1994,Z1994⟩,⟨Z2676,(R (R Z7433 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1216,(R (R Z5345 u26 26) u90 90),Z1216,Z1216⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5814,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2839 u87 87)⟩,⟨⟨Z393,Z4838,Z393,Z393⟩,⟨Z1477,Z5456,Z1477,Z1477⟩,⟨(R u45 Z2299 45),(R Z6748 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z613,(R (R Z4986 u26 26) u90 90),Z613,Z613⟩,⟨(R Z1782 u97 97),(R (R Z5552 u23 23) u87 87),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7033 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1035 92),(R (R Z5245 u26 26) u90 90),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2046,(R (R Z5643 u26 26) u90 90),Z2046,Z2046⟩,⟨(R u113 Z2720 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z4736,Z289,Z289⟩,⟨Z1246,Z5371,Z1246,Z1246⟩,⟨Z2205,Z5848,Z2205,Z2205⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4903,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u14 Z1539 14) 30),Z5489,(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,⟨(R u109 Z2320 109),Z6803,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3105⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5021,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1858,(R (R Z5568 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3433⟩⟩,⟨⟨⟨Z152,Z3761,Z152,Z152⟩,⟨Z1101,Z5282,Z1101,Z1101⟩,⟨Z2062,Z5695,Z2062,Z2062⟩,⟨Z2769,Z7673,Z2769,Z2769⟩⟩,⟨⟨Z333,Z4797,Z333,Z333⟩,⟨(R (R Z1304 u81 81) u90 90),Z5409,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2230 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2949⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4951,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1605,(R (R (R (R Z5513 u23 23) u26 26) u87 87) u90 90),Z1605,Z1605⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6918 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z811,Z5054,Z811,Z811⟩,⟨Z1889,(R (R Z5584 u23 23) u87 87),Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z7320 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3489⟩⟩,⟨⟨⟨Z185,Z3826,Z185,Z185⟩,⟨Z1124,Z5324,Z1124,Z1124⟩,⟨Z2086,Z5743,Z2086,Z2086⟩,Z2787⟩,⟨⟨Z369,(R (R Z4820 u23 23) u87 87),Z369,Z369⟩,⟨(R u92 Z1447 92),(R (R Z5432 u26 26) u90 90),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2248 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u107 Z558 107),(R (R Z4969 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1668 92),(R (R Z5530 u23 23) u87 87),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6959,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5208 u23 23) u87 87),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1964,(R (R Z5600 u26 26) u90 90),Z1964,Z1964⟩,⟨Z2648,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2648,Z2648⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,(R (R Z5233 u23 23) u87 87),Z1001,Z1001⟩,⟨Z2017,(R (R Z5628 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2680,Z7465,Z2680,Z2680⟩⟩,⟨⟨(R u14 Z249 14),Z3870,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1220,(R (R Z5349 u26 26) u90 90),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5819,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2847⟩,⟨⟨Z398,Z4855,Z398,Z398⟩,⟨(R Z1513 u94 94),Z5473,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2307 45),(R Z6765 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4990 u26 26) u90 90),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u107 Z1815 107),(R (R Z5556 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1077,Z5252,Z1077,Z1077⟩,⟨Z2050,(R (R Z5647 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2734,(R (R Z7577 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z296,Z4745,Z296,Z296⟩,⟨(R Z1252 u87 87),Z5387,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2214 43),Z5857,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u14 Z460 14),(R (R Z4924 u26 26) u90 90),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1578,Z5494,Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z6863,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z748 u16 16),Z5027,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1866,(R (R Z5572 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3439⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,⟨Z1105,Z5289,Z1105,Z1105⟩,⟨Z2066,Z5707,Z2066,Z2066⟩,⟨Z2774,Z7707,Z2774,Z2774⟩⟩,⟨⟨(R Z350 u87 87),Z4801,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1384 u28 28),Z5415,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2235 107),Z6296,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2960⟩,⟨⟨(R u43 Z521 43),Z4955,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1614,(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2356 109),(R Z6928 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u30 Z3165 30)⟩,⟨⟨Z821,(R (R Z5195 u26 26) u90 90),Z821,Z821⟩,⟨(R u45 Z1905 45),(R (R Z5588 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2614 113),(R Z7339 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3524⟩⟩,⟨⟨⟨Z189,Z3830,Z189,Z189⟩,⟨Z1131,(R (R Z5331 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2091,Z5759,Z2091,Z2091⟩,Z2804⟩,⟨⟨(R Z378 u16 16),(R (R Z4824 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1457 92),(R (R Z5439 u26 26) u90 90),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u43 Z2252 43),(R (R Z6705 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z587 u16 16),(R (R Z4973 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1754 u33 33),(R (R Z5535 u23 23) u87 87),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R Z2456 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3237⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z5213,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1969,(R (R Z5605 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2661,Z7406,Z2661,Z2661⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z984 u81 81) u87 87),Z5221,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1985,(R (R Z5613 u26 26) u90 90),Z1985,Z1985⟩,⟨Z2669,Z7417,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3843,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1145 u94 94),(R (R Z5338 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2096,Z5791,Z2096,Z2096⟩,Z2821⟩,⟨⟨Z383,(R (R Z4830 u26 26) u90 90),Z383,Z383⟩,⟨(R u92 (R Z1462 u90 90) 92),Z5445,(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,⟨(R u107 Z2273 107),Z6716,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u92 Z597 92),(R (R Z4978 u23 23) u87 87),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1774,(R (R Z5540 u23 23) u87 87),Z1774,Z1774⟩,⟨Z2479,Z6979,Z2479,Z2479⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1024 92),(R (R Z5238 u26 26) u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2028,(R (R Z5634 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u49 Z2694 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z263,Z3881,Z263,Z263⟩,⟨(R Z1226 u23 23),Z5358,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2178,Z5832,Z2178,Z2178⟩,(R Z2866 u64 64)⟩,⟨⟨Z404,Z4870,Z404,Z404⟩,⟨Z1518,Z5479,Z1518,Z1518⟩,⟨(R u45 Z2312 45),Z6780,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u109 Z660 109),Z5004,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1833 u97 97),(R (R Z5561 u23 23) u87 87),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u49 Z2524 49),(R Z7176 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1094 u81 81) u87 87),Z5263,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z2055,(R (R Z5652 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2749,(R (R Z7622 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z302,Z4772,Z302,Z302⟩,⟨(R (R Z1276 u17 17) u26 26),Z5396,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨(R u43 Z2223 43),Z5976,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z489,Z4941,Z489,Z489⟩,⟨Z1588,Z5506,Z1588,Z1588⟩,⟨Z2329,(R (R Z6880 u64 64) u128 128),Z2329,Z2329⟩,(R u109 Z3134 109)⟩,⟨⟨Z773,Z5035,Z773,Z773⟩,⟨Z1877,(R (R Z5577 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u49 Z2577 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3460⟩⟩,⟨⟨⟨Z174,Z3794,Z174,Z174⟩,⟨(R u30 Z1110 30),Z5300,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2077,Z5728,Z2077,Z2077⟩,⟨Z2780,(R (R Z7836 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z356,(R (R (R (R Z4813 u23 23) u26 26) u87 87) u90 90),Z356,Z356⟩,⟨(R u92 Z1391 92),(R (R Z5421 u23 23) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2241 107),Z6356,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2978⟩,⟨⟨(R u107 Z545 107),Z4961,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1624 u87 87),(R (R Z5523 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2363 109),Z6935,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z826 u78 78),Z5201,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1930 109),(R (R Z5593 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2633,(R Z7378 u16 16),Z2633,Z2633⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z5225 u23 23) u87 87),Z989,Z989⟩,⟨Z1991,(R (R Z5617 u26 26) u90 90),Z1991,Z1991⟩,⟨Z2673,Z7428,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1213,(R (R Z5342 u26 26) u90 90),Z1213,Z1213⟩,⟨Z2100,Z5797,Z2100,Z2100⟩,(R Z2836 u87 87)⟩,⟨⟨Z389,(R (R Z4835 u26 26) u90 90),Z389,Z389⟩,⟨(R u30 Z1468 30),Z5452,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2277 107),Z6726,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u92 Z607 92),(R (R Z4983 u26 26) u90 90),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1779 u97 97),(R (R Z5549 u23 23) u87 87),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R Z2485 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1030 92),(R (R Z5242 u26 26) u90 90),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2041,(R (R Z5639 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u113 Z2714 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨Z1243,Z5366,Z1243,Z1243⟩,⟨Z2202,Z5840,Z2202,Z2202⟩,Z2873⟩,⟨⟨Z429,Z4899,Z429,Z429⟩,⟨(R u30 (R u14 Z1533 14) 30),Z5485,(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R u109 Z2316 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u30 (R u14 Z677 14) 30),Z5008,(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1847,(R (R Z5565 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z7189,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3401⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1098,Z5275,Z1098,Z1098⟩,⟨Z2059,Z5684,Z2059,Z2059⟩,⟨Z2757,Z7664,Z2757,Z2757⟩⟩,⟨⟨Z328,Z4793,Z328,Z328⟩,⟨Z1299,Z5404,Z1299,Z1299⟩,⟨(R u107 Z2227 107),Z6044,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2942⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4947,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1601,(R (R (R (R Z5510 u23 23) u26 26) u87 87) u90 90),Z1601,Z1601⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6895,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z808,Z5051,Z808,Z808⟩,⟨Z1886,(R (R Z5581 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u49 Z2591 49),(R Z7303 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3465⟩⟩,⟨⟨⟨Z180,Z3811,Z180,Z180⟩,⟨Z1114,Z5311,Z1114,Z1114⟩,⟨Z2083,Z5739,Z2083,Z2083⟩,⟨Z2784,(R (R Z7848 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z363,(R (R Z4817 u23 23) u87 87),Z363,Z363⟩,⟨(R u92 Z1444 92),(R (R Z5429 u23 23) u87 87),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2245 43),Z6476,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2989⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z4966 u23 23) u26 26) u87 87) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1656 92),(R (R Z5527 u23 23) u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6945 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z905 u17 17) u26 26),Z5205,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨Z1950,(R (R Z5597 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2645,(R Z7392 u16 16),Z2645,Z2645⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R (R Z5230 u23 23) u87 87),Z995,Z995⟩,⟨Z1995,(R (R Z5623 u26 26) u90 90),Z1995,Z1995⟩,⟨Z2677,Z7439,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1217,(R (R Z5346 u26 26) u90 90),Z1217,Z1217⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5815,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2840⟩,⟨⟨Z394,Z4848,Z394,Z394⟩,⟨Z1503,Z5459,Z1503,Z1503⟩,⟨(R u45 Z2300 45),Z6752,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3047⟩,⟨⟨Z618,(R (R Z4987 u26 26) u90 90),Z618,Z618⟩,⟨Z1784,(R (R Z5553 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2506 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1038,(R (R Z5246 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2047,(R (R Z5644 u26 26) u90 90),Z2047,Z2047⟩,⟨(R u113 Z2725 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z292,(R (R Z4737 u23 23) u87 87),Z292,Z292⟩,⟨Z1247,Z5372,Z1247,Z1247⟩,⟨Z2206,Z5849,Z2206,Z2206⟩,Z2889⟩,⟨⟨(R u65 Z446 65),Z4921,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 (R Z1541 u26 26) 30),Z5491,(R u30 (R Z1541 u26 26) 30),(R u30 (R Z1541 u26 26) 30)⟩,⟨(R u109 Z2321 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z724,Z5023,Z724,Z724⟩,⟨Z1859,(R (R Z5569 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3434⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨Z1102,Z5284,Z1102,Z1102⟩,⟨Z2063,Z5697,Z2063,Z2063⟩,⟨Z2771,(R (R Z7677 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z335,Z4798,Z335,Z335⟩,⟨(R (R Z1305 u81 81) u90 90),Z5411,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2232 107),(R Z6248 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2952⟩,⟨⟨Z512,(R (R Z4952 u23 23) u87 87),Z512,Z512⟩,⟨Z1608,(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90),Z1608,Z1608⟩,⟨(R u45 Z2337 45),(R Z6919 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z812,Z5055,Z812,Z812⟩,⟨Z1890,(R (R Z5585 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z7328 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3498⟩⟩,⟨⟨⟨Z186,Z3827,Z186,Z186⟩,⟨Z1125,(R (R (R (R Z5327 u23 23) u26 26) u87 87) u90 90),Z1125,Z1125⟩,⟨Z2088,Z5746,Z2088,Z2088⟩,Z2789⟩,⟨⟨Z372,(R (R Z4821 u23 23) u87 87),Z372,Z372⟩,⟨(R u92 Z1448 92),(R (R Z5435 u26 26) u90 90),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2249 43),(R (R Z6669 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z2997 u90 90)⟩,⟨⟨Z559,(R (R Z4970 u23 23) u87 87),Z559,Z559⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5531 u23 23) u87 87),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6960,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5209 u26 26) u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1965,(R (R Z5601 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2651,Z7398,Z2651,Z2651⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R (R Z5234 u23 23) u87 87),Z1002,Z1002⟩,⟨Z2018,(R (R Z5629 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u49 Z2682 49),Z7474,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3874,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1221,(R (R Z5350 u26 26) u90 90),Z1221,Z1221⟩,⟨Z2155,Z5820,Z2155,Z2155⟩,Z2853⟩,⟨⟨Z399,Z4857,Z399,Z399⟩,⟨(R Z1514 u94 94),Z5474,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2308 45),(R Z6767 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4991,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u107 Z1818 107),(R (R Z5557 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),Z7112,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1089 u81 81) u87 87),Z5253,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z2051,(R (R Z5648 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2736,Z7583,Z2736,Z2736⟩⟩,⟨⟨(R Z297 u78 78),Z4750,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,Z5388,Z1254,Z1254⟩,⟨(R u43 Z2216 43),Z5860,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2893⟩,⟨⟨(R u14 Z466 14),Z4925,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1579,Z5500,Z1579,Z1579⟩,⟨(R u109 Z2325 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z749 u16 16),Z5029,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1869,(R (R Z5573 u23 23) u87 87),Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3451⟩⟩,⟨⟨⟨Z162,Z3767,Z162,Z162⟩,⟨(R u30 Z1106 30),Z5291,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2067,Z5721,Z2067,Z2067⟩,⟨Z2775,(R (R Z7726 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z351 u87 87),Z4802,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1385 u28 28),Z5416,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2236 107),Z6304,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2963⟩,⟨⟨(R u43 Z522 43),Z4957,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1617,(R (R (R (R Z5518 u23 23) u26 26) u87 87) u90 90),Z1617,Z1617⟩,⟨(R u109 Z2357 109),(R Z6930 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u30 Z3176 30)⟩,⟨⟨Z822,Z5196,Z822,Z822⟩,⟨(R Z1913 u33 33),(R (R Z5589 u26 26) u90 90),(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨(R u113 Z2616 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3545⟩⟩,⟨⟨⟨Z190,Z3831,Z190,Z190⟩,⟨Z1134,(R (R Z5333 u23 23) u87 87),Z1134,Z1134⟩,⟨Z2092,Z5766,Z2092,Z2092⟩,(R Z2813 u23 23)⟩,⟨⟨(R Z379 u16 16),(R (R Z4825 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u92 Z1458 92),(R (R Z5440 u26 26) u90 90),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u107 Z2269 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4974 u23 23) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1755 u33 33),(R (R Z5536 u23 23) u87 87),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R Z2457 u16 16),Z6974,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3250⟩,⟨⟨Z936,Z5214,Z936,Z936⟩,⟨Z1975,(R (R Z5606 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2662,Z7408,Z2662,Z2662⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R (R (R Z5222 u23 23) u26 26) u87 87) u90 90),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1986,(R (R Z5614 u26 26) u90 90),Z1986,Z1986⟩,⟨Z2670,Z7418,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1146 u94 94),(R (R Z5339 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2097,Z5792,Z2097,Z2097⟩,Z2830⟩,⟨⟨Z384,(R (R Z4831 u26 26) u90 90),Z384,Z384⟩,⟨(R u92 (R Z1463 u90 90) 92),Z5446,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u107 Z2274 107),Z6717,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u92 Z599 92),(R (R Z4979 u26 26) u90 90),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1775,(R (R Z5541 u23 23) u87 87),Z1775,Z1775⟩,⟨(R Z2482 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z5239 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2032,(R (R Z5635 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2708 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3882,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1238,Z5362,Z1238,Z1238⟩,⟨Z2197,Z5835,Z2197,Z2197⟩,Z2867⟩,⟨⟨Z405,Z4888,Z405,Z405⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5480,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u109 Z2313 109),Z6781,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u92 Z3082 92)⟩,⟨⟨(R u109 Z663 109),Z5005,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1837,(R (R Z5562 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z7183 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5264,Z1095,Z1095⟩,⟨Z2056,Z5658,Z2056,Z2056⟩,⟨Z2750,Z7624,Z2750,Z2750⟩⟩,⟨⟨Z305,Z4773,Z305,Z305⟩,⟨(R (R Z1279 u17 17) u26 26),Z5398,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨(R u43 Z2224 43),Z5984,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z500,Z4943,Z500,Z500⟩,⟨Z1591,Z5507,Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z774,Z5039,Z774,Z774⟩,⟨Z1880,(R (R Z5578 u23 23) u87 87),Z1880,Z1880⟩,⟨(R u49 Z2578 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3462⟩⟩,⟨⟨⟨Z176,Z3799,Z176,Z176⟩,⟨Z1111,Z5307,Z1111,Z1111⟩,⟨Z2078,Z5730,Z2078,Z2078⟩,⟨Z2781,Z7837,Z2781,Z2781⟩⟩,⟨⟨Z357,(R (R Z4814 u23 23) u87 87),Z357,Z357⟩,⟨(R u92 Z1394 92),(R (R Z5425 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2242,Z6384,Z2242,Z2242⟩,Z2983⟩,⟨⟨(R u107 Z547 107),Z4963,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,(R (R Z5524 u23 23) u87 87),Z1625,Z1625⟩,⟨(R Z2381 u78 78),Z6940,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z827 u78 78),Z5202,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1931 109),(R (R Z5594 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2636,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2636,Z2636⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R (R Z5226 u23 23) u87 87),Z990,Z990⟩,⟨Z1992,(R (R Z5618 u26 26) u90 90),Z1992,Z1992⟩,⟨Z2674,Z7429,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1214,(R (R Z5343 u26 26) u90 90),Z1214,Z1214⟩,⟨Z2101,Z5798,Z2101,Z2101⟩,(R Z2837 u87 87)⟩,⟨⟨Z390,(R (R Z4836 u26 26) u90 90),Z390,Z390⟩,⟨(R u30 Z1470 30),Z5453,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2278 107),(R Z6732 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u92 Z608 92),(R (R Z4984 u26 26) u90 90),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1780 u97 97),(R (R Z5550 u23 23) u87 87),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R Z2486 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3322⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨Z1031,(R (R Z5243 u26 26) u90 90),Z1031,Z1031⟩,⟨Z2043,(R (R Z5640 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u113 Z2718 113),Z7552,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨Z1244,Z5369,Z1244,Z1244⟩,⟨Z2203,Z5843,Z2203,Z2203⟩,Z2878⟩,⟨⟨(R u65 Z434 65),Z4900,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1534 30),Z5486,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2317 109),Z6794,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z5011,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1853,(R (R Z5566 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z7190,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3403⟩⟩,⟨⟨⟨Z146,Z3759,Z146,Z146⟩,⟨Z1099,Z5279,Z1099,Z1099⟩,⟨Z2060,Z5690,Z2060,Z2060⟩,⟨Z2762,(R (R Z7666 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z330,Z4795,Z330,Z330⟩,⟨(R (R Z1301 u81 81) u90 90),Z5405,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u107 Z2228 107),Z6056,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2946⟩,⟨⟨(R Z509 u90 90),Z4948,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1602,(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90),Z1602,Z1602⟩,⟨(R u45 Z2334 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z809,Z5052,Z809,Z809⟩,⟨Z1887,(R (R Z5582 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3467⟩⟩,⟨⟨⟨Z182,Z3822,Z182,Z182⟩,⟨(R u30 Z1115 30),Z5312,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2084,Z5741,Z2084,Z2084⟩,⟨Z2785,(R (R Z7851 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z365,(R (R Z4818 u23 23) u87 87),Z365,Z365⟩,⟨(R u92 Z1445 92),(R (R Z5430 u23 23) u87 87),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2246 43),Z6480,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u107 Z556 107),(R (R Z4967 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1657 92),(R (R Z5528 u23 23) u87 87),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6947,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R Z906 u17 17),Z5206,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1956,(R (R Z5598 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2646,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R (R Z5231 u23 23) u87 87),Z996,Z996⟩,⟨Z2006,(R (R Z5624 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2678,Z7440,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1218,(R (R Z5347 u26 26) u90 90),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5816,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2841⟩,⟨⟨Z395,Z4849,Z395,Z395⟩,⟨Z1506,Z5461,Z1506,Z1506⟩,⟨(R u45 Z2301 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3052⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4988 u26 26) u90 90),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u43 Z1789 43),(R (R Z5554 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),(R Z7056 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1068 u17 17) u23 23),Z5247,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z2048,(R (R Z5645 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u113 Z2726 113),Z7573,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4738 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1250 u87 87),Z5380,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2212 43),Z5851,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2890 u128 128)⟩,⟨⟨Z455,Z4922,Z455,Z455⟩,⟨Z1572,Z5492,Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6824,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z746 u16 16),Z5025,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1862,(R (R Z5570 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z7232,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3436⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨(R u30 Z1103 30),Z5286,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2064,Z5701,Z2064,Z2064⟩,⟨Z2772,(R (R Z7681 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4799 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1360,Z5412,Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2957⟩,⟨⟨(R u43 Z516 43),(R (R Z4953 u26 26) u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1610,(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90),Z1610,Z1610⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6920 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3153⟩,⟨⟨Z813,Z5056,Z813,Z813⟩,⟨(R u45 Z1892 45),(R (R Z5586 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3500⟩⟩,⟨⟨⟨Z187,Z3828,Z187,Z187⟩,⟨Z1127,(R (R Z5328 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2089,Z5749,Z2089,Z2089⟩,Z2795⟩,⟨⟨(R Z375 u16 16),(R (R Z4822 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1449 92),(R (R Z5437 u26 26) u90 90),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2250 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z2998 u90 90)⟩,⟨⟨Z565,(R (R Z4971 u23 23) u87 87),Z565,Z565⟩,⟨Z1731,(R (R Z5533 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6965,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z932 u81 81),Z5210,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1966,(R (R Z5603 u26 26) u90 90),Z1966,Z1966⟩,⟨Z2659,Z7399,Z2659,Z2659⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R (R Z5235 u26 26) u90 90),Z1005,Z1005⟩,⟨Z2020,(R (R Z5630 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u49 Z2687 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3875,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1222 u23 23),(R (R Z5351 u26 26) u90 90),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2175,Z5821,Z2175,Z2175⟩,Z2859⟩,⟨⟨Z400,Z4858,Z400,Z400⟩,⟨(R Z1515 u94 94),Z5476,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6776 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u45 Z634 45),Z4997,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1819 107),(R (R Z5558 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1090 u81 81) u87 87),Z5255,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z2052,(R (R Z5649 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2737,Z7584,Z2737,Z2737⟩⟩,⟨⟨(R Z298 u78 78),Z4769,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1266,Z5392,Z1266,Z1266⟩,⟨(R u43 Z2217 43),Z5871,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u14 Z470 14),Z4928,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1582,Z5501,Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z750,Z5032,Z750,Z750⟩,⟨Z1870,(R (R Z5574 u23 23) u87 87),Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z7276,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3452⟩⟩,⟨⟨⟨Z164,Z3769,Z164,Z164⟩,⟨Z1107,Z5292,Z1107,Z1107⟩,⟨Z2068,Z5722,Z2068,Z2068⟩,⟨Z2776,(R (R Z7822 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z352 u87 87),Z4810,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1388 92),(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2238 107),Z6332,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u43 Z525 43),Z4958,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1619 u87 87),(R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2358 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z823,Z5197,Z823,Z823⟩,⟨(R u109 Z1918 109),(R (R Z5590 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),(R Z7345 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3546⟩⟩,⟨⟨⟨Z191,Z3833,Z191,Z191⟩,⟨Z1140,(R (R Z5335 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2093,Z5777,Z2093,Z2093⟩,Z2815⟩,⟨⟨Z380,(R (R Z4826 u26 26) u90 90),Z380,Z380⟩,⟨(R u92 Z1459 92),(R (R Z5441 u26 26) u90 90),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2270 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4975 u23 23) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1768,(R (R Z5537 u23 23) u87 87),Z1768,Z1768⟩,⟨(R (R Z2458 u16 16) u64 64),Z6976,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3255⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z5215,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1979,(R (R Z5607 u26 26) u90 90),Z1979,Z1979⟩,⟨Z2665,(R (R Z7410 u64 64) u128 128),Z2665,Z2665⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u81 81),(R (R Z5223 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1988,(R (R Z5615 u26 26) u90 90),Z1988,Z1988⟩,⟨Z2671,Z7419,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u94 94),(R (R Z5340 u26 26) u90 90),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2098,Z5793,Z2098,Z2098⟩,Z2834⟩,⟨⟨Z387,(R (R Z4833 u26 26) u90 90),Z387,Z387⟩,⟨Z1466,Z5447,Z1466,Z1466⟩,⟨(R u107 Z2275 107),Z6718,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u92 Z603 92),(R (R Z4980 u26 26) u90 90),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1777,(R (R Z5545 u23 23) u87 87),Z1777,Z1777⟩,⟨Z2483,Z6987,Z2483,Z2483⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1026 92),(R (R Z5240 u26 26) u90 90),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2035,(R (R Z5637 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u113 Z2712 113),Z7506,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨Z1241,Z5364,Z1241,Z1241⟩,⟨Z2198,Z5836,Z2198,Z2198⟩,Z2869⟩,⟨⟨(R u1 Z414 1),Z4897,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 (R u14 Z1527 14) 30),Z5481,(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u109 Z2314 109),Z6788,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u109 Z664 109),Z5006,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1838,(R (R Z5563 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u49 Z2530 49),(R Z7186 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5265,Z1096,Z1096⟩,⟨Z2057,Z5662,Z2057,Z2057⟩,⟨Z2754,(R (R Z7642 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z309,Z4782,Z309,Z309⟩,⟨Z1292,Z5399,Z1292,Z1292⟩,⟨(R u43 Z2225 43),Z6012,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4944,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1593 u23 23),Z5508,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2331 45),(R Z6885 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z775,Z5040,Z775,Z775⟩,⟨Z1884,(R (R Z5579 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u49 Z2579 49),(R Z7294 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩⟩,⟨⟨⟨Z178,Z3800,Z178,Z178⟩,⟨(R u30 Z1112 30),Z5308,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2080,Z5734,Z2080,Z2080⟩,⟨Z2782,Z7843,Z2782,Z2782⟩⟩,⟨⟨Z359,(R (R Z4815 u23 23) u87 87),Z359,Z359⟩,⟨(R u92 Z1395 92),(R (R Z5426 u23 23) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2243 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2984⟩,⟨⟨(R u107 Z548 107),Z4964,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1627 30),(R (R Z5525 u23 23) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6941,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z829 u78 78),Z5203,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1939 u97 97),(R (R Z5595 u26 26) u90 90),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2639,(R Z7390 u16 16),Z2639,Z2639⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3653,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z992,(R (R Z5227 u23 23) u87 87),Z992,Z992⟩,⟨Z1993,(R (R Z5621 u26 26) u90 90),Z1993,Z1993⟩,⟨Z2675,Z7430,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1215,(R (R Z5344 u26 26) u90 90),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5807,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2838 u87 87)⟩,⟨⟨Z392,(R (R Z4837 u26 26) u90 90),Z392,Z392⟩,⟨(R u30 Z1471 30),Z5455,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2294,Z6736,Z2294,Z2294⟩,(R u107 Z3044 107)⟩,⟨⟨(R u92 Z611 92),(R (R Z4985 u26 26) u90 90),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1781 u97 97),(R (R Z5551 u23 23) u87 87),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2490 49),Z7031,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1033 92),(R (R Z5244 u26 26) u90 90),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2044,(R (R Z5642 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z7558,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,Z4734,Z286,Z286⟩,⟨Z1245,Z5370,Z1245,Z1245⟩,⟨Z2204,Z5847,Z2204,Z2204⟩,Z2879⟩,⟨⟨(R u65 Z437 65),Z4901,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u14 Z1535 14) 30),Z5487,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u109 Z2319 109),Z6801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z5019,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1856,(R (R Z5567 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3432⟩⟩,⟨⟨⟨Z150,Z3760,Z150,Z150⟩,⟨(R u30 Z1100 30),Z5281,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2061,Z5694,Z2061,Z2061⟩,⟨Z2764,(R (R Z7672 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z331,Z4796,Z331,Z331⟩,⟨(R (R Z1302 u81 81) u90 90),Z5408,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u107 Z2229 107),Z6186,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2947⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4949,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1604,(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90),Z1604,Z1604⟩,⟨(R u45 Z2335 45),(R Z6917 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z810,Z5053,Z810,Z810⟩,⟨Z1888,(R (R Z5583 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,⟨Z1122,(R (R Z5313 u23 23) u87 87),Z1122,Z1122⟩,⟨Z2085,Z5742,Z2085,Z2085⟩,⟨Z2786,(R (R Z7852 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z366,(R (R Z4819 u23 23) u87 87),Z366,Z366⟩,⟨(R u92 Z1446 92),(R (R Z5431 u26 26) u90 90),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u43 Z2247 43),(R (R Z6489 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u107 Z557 107),(R (R Z4968 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1659,(R (R Z5529 u23 23) u87 87),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6954,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3211⟩,⟨⟨(R (R Z907 u17 17) u26 26),Z5207,(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨Z1962,(R (R Z5599 u26 26) u90 90),Z1962,Z1962⟩,⟨Z2647,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2647,Z2647⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R (R Z5232 u23 23) u87 87),Z999,Z999⟩,⟨Z2015,(R (R Z5627 u26 26) u90 90),Z2015,Z2015⟩,⟨Z2679,(R (R Z7443 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1219,(R (R Z5348 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5818,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2844⟩,⟨⟨Z397,Z4854,Z397,Z397⟩,⟨Z1507,Z5463,Z1507,Z1507⟩,⟨(R u45 Z2306 45),(R Z6764 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3054⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4989 u26 26) u90 90),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1807 u33 33),(R (R Z5555 u23 23) u87 87),(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u113 Z2508 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,Z5249,Z1076,Z1076⟩,⟨Z2049,(R (R Z5646 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2731,Z7574,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),Z4740,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1251 u87 87),Z5384,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2213 43),Z5852,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2891 u128 128)⟩,⟨⟨Z459,(R (R Z4923 u23 23) u87 87),Z459,Z459⟩,⟨Z1576,Z5493,Z1576,Z1576⟩,⟨(R u109 Z2323 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z747 u16 16),Z5026,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1863,(R (R Z5571 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z7235,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3437⟩⟩,⟨⟨⟨Z160,Z3764,Z160,Z160⟩,⟨(R u30 Z1104 30),Z5288,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2065,Z5704,Z2065,Z2065⟩,⟨Z2773,(R (R Z7687 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4800 u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1383 u28 28),Z5413,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2234 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2958⟩,⟨⟨(R u43 Z519 43),Z4954,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1611,(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90),Z1611,Z1611⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6927 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3158⟩,⟨⟨Z820,(R (R Z5194 u23 23) u87 87),Z820,Z820⟩,⟨(R u45 Z1899 45),(R (R Z5587 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2613 113),(R Z7336 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3501⟩⟩,⟨⟨⟨Z188,Z3829,Z188,Z188⟩,⟨Z1128,(R (R Z5329 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2090,Z5751,Z2090,Z2090⟩,Z2801⟩,⟨⟨(R Z377 u16 16),(R (R Z4823 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1456 92),(R (R Z5438 u26 26) u90 90),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2251 43),(R (R Z6700 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2999⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4972 u23 23) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1742,(R (R Z5534 u23 23) u87 87),Z1742,Z1742⟩,⟨Z2435,Z6967,Z2435,Z2435⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z5211,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1967,(R (R Z5604 u26 26) u90 90),Z1967,Z1967⟩,⟨Z2660,Z7405,Z2660,Z2660⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1008,(R (R Z5236 u26 26) u90 90),Z1008,Z1008⟩,⟨Z2021,(R (R Z5631 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u49 Z2692 49),Z7480,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3878,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1223 u23 23),Z5352,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2176,Z5825,Z2176,Z2176⟩,(R Z2864 u64 64)⟩,⟨⟨Z402,Z4865,Z402,Z402⟩,⟨(R Z1516 u94 94),Z5477,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u109 Z657 109),Z5001,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1827 107),(R (R Z5559 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7173 u16 16),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5256,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2053,(R (R Z5650 u26 26) u90 90),Z2053,Z2053⟩,⟨Z2742,Z7607,Z2742,Z2742⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4770 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1267,Z5394,Z1267,Z1267⟩,⟨(R u43 Z2218 43),Z5954,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2916⟩,⟨⟨(R u14 Z472 14),(R (R Z4938 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1584,Z5502,Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z6875,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z755,Z5033,Z755,Z755⟩,⟨Z1875,(R (R Z5575 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2575,(R (R Z7277 u64 64) u128 128),Z2575,Z2575⟩,Z3454⟩⟩,⟨⟨⟨Z165,Z3773,Z165,Z165⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨Z2069,Z5723,Z2069,Z2069⟩,⟨Z2777,(R (R Z7826 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z353,Z4811,Z353,Z353⟩,⟨(R u92 Z1389 92),(R (R Z5419 u23 23) u87 87),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2239 107),Z6336,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u43 Z531 43),Z4959,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1620 u87 87),(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2360 109),Z6933,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3189⟩,⟨⟨(R Z824 u78 78),Z5199,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u109 Z1924 109),(R (R Z5591 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2626,Z2626⟩,Z3547⟩⟩,⟨⟨⟨Z192,Z3835,Z192,Z192⟩,⟨(R Z1142 u94 94),(R (R Z5336 u23 23) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2094,Z5788,Z2094,Z2094⟩,Z2818⟩,⟨⟨Z381,(R (R Z4827 u26 26) u90 90),Z381,Z381⟩,⟨(R u92 (R Z1460 u90 90) 92),(R (R Z5442 u26 26) u90 90),(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨(R u107 Z2271 107),Z6713,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4976 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1771,(R (R Z5538 u23 23) u87 87),Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),Z6977,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z960 u17 17),Z5219,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1981,(R (R Z5608 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2666,Z7411,Z2666,Z2666⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26848 ok26848)
