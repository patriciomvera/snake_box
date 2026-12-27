import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s13972 : Store4 := (node (node (node (node (node (node (lf 2617368583) (lf 1098981670956531748) (lf 2617368583) (lf 2617368583)) (lf 1712209) (lf 3178801) (lf 1134999473395925020)) (node (lf 1946329101) (lf 16711885001) (lf 11274616860) (lf 783713203023888414)) (node (lf 131404458745999) (lf 139104396091597) (lf 6198817656675055681552) (lf 98967590010932)) (node (lf 12953575599) (lf 113643749955257345633878072) (lf 9371657641756916432920) (lf 138551351017568))) (node (node (node (lf 1171471) (lf 103358119936042) (lf 1171471) (lf 1171471)) (lf 114912858317001) (lf 3539285) (lf 98962489376796)) (node (lf 6509813785) (lf 2056347) (lf 10603986974) (lf 9150404802561591132190)) (node (lf 64324987412517) (lf 139654084812974) (lf 6715398548333900709904) (lf 1144019870146347054)) (node (lf 140750441922748) (lf 9445872513900345000124) (lf 9150404799263056248856) (lf 1144046255204073568))) (node (node (node (lf 79724190736521) (lf 1153024867290284082) (lf 79724190736521) (lf 79724190736521)) (lf 102762974726248130400632852) (lf 3375481) (lf 1135017065582231580)) (node (lf 31338833174537) (lf 1040479) (lf 13423345736) (lf 1116979577060327454)) (node (lf 135252682399894) (lf 141303419347177) (lf 1143993478645809168) (lf 1116991671688233012)) (node (lf 7969930299079227113608) (lf 70927023841377) (lf 9298086838244058185752) (lf 1044909887320424456))) (node (node (lf 3691192343) (lf 1630359) (lf 3506559) (lf 6420223629252828135454)) (node (lf 1342130966160039946) (lf 66528037642281) (lf 864774701002719248) (lf 9371765736944066543656)) (node (lf 68723570810909) (lf 139104664330421) (lf 1116976278524887064) (lf 9372080996614564446262)) (node (lf 130306155323533) (lf 141303956250817) (lf 918821190502694940) (lf 127550328455204)))) (node (node (node (node (lf 110512261177481) (lf 3758489638) (lf 110512261177481) (lf 110512261177481)) (lf 53331750412361) (lf 3522871) (lf 139649520484380)) (node (lf 1302559) (lf 761931) (lf 14227767324) (lf 7379508364282998194206)) (node (lf 62125695688745) (lf 138554573168844) (lf 864777999537651728) (lf 138550008840288)) (node (lf 140200686117047) (lf 8523849851) (lf 94568201322520) (lf 1144046259633373296))) (node (node (node (lf 25840603750411) (lf 103358119952432) (lf 25840603750411) (lf 25840603750411)) (lf 132505178595473) (lf 3375457) (lf 1144013269854748700)) (node (lf 6509797393) (lf 8389402717) (lf 139648580960286) (lf 900806793335734302)) (node (lf 64325255864357) (lf 1974385) (lf 819734303461523472) (lf 1116988373153349678)) (node (lf 614467) (lf 115457138711704186634747998) (lf 927847086555775000) (lf 116011093688356))) (node (node (node (lf 114358941237384) (lf 1044938474622779448) (lf 114358941237384) (lf 114358941237384)) (lf 9002984002601856041108) (lf 3506553) (lf 1144026463994478620)) (node (lf 57727649128485) (lf 1826975) (lf 1572960) (lf 9298239963929923944478)) (node (lf 31339772715033) (lf 1153054011597586640) (lf 711652306021744664) (lf 9298239976024551850036)) (node (lf 8560262142083443753096) (lf 70926889590897) (lf 1080947480969609240) (lf 846754799298068494))) (node (node (lf 12282224791) (lf 6510288981) (lf 9664462864) (lf 7379454321087469649950)) (node (lf 129754989961356) (lf 136905372803241) (lf 783705503086903312) (lf 1080969474960392232)) (node (lf 12685058221) (lf 8523817079) (lf 774706007527112728) (lf 1144024269400817736)) (node (lf 8707800064226900869260) (lf 3391773) (lf 1116979577059786780) (lf 127550328537124)))) (node (node (node (node (lf 109962438312073) (lf 103358120001574) (lf 109962438312073) (lf 109962438312073)) (lf 62127843418185) (lf 3391821) (lf 927837185984806940)) (node (lf 999886538786652302) (lf 614427) (lf 16912449564) (lf 9150395795362336374814)) (node (lf 1378164161628233746) (lf 69826572574767) (lf 711647912404434960) (lf 819750796135940142)) (node (lf 17114325175) (lf 2072701) (lf 783709904489005080) (lf 954873078608461896))) (node (node (node (lf 113811198713999) (lf 936852081955274800) (lf 113811198713999) (lf 113811198713999)) (lf 132505178546321) (lf 3490145) (lf 1080963973643681820)) (node (lf 10847144907794660253702) (lf 6241820701) (lf 1573036) (lf 9150503881753393463326)) (node (lf 16376103093) (lf 70926083956785) (lf 1116998270368808976) (lf 9298239972726016966702)) (node (lf 13691846853) (lf 141304358887615) (lf 1116998270905679896) (lf 74770012209160))) (node (node (node (lf 46731190542357) (lf 1071961172301299768) (lf 46731190542357) (lf 46731190542357)) (lf 679959) (lf 3416479) (lf 138546787385372)) (node (lf 57728186064937) (lf 876647) (lf 17047224446) (lf 9372080983420424912926)) (node (lf 66524279119897) (lf 68727597867093) (lf 810731499300290584) (lf 9372080995515052818484)) (node (lf 13893214411) (lf 141304359002361) (lf 9298275989428408090648) (lf 7674692289463813898254))) (node (node (lf 84122707067016) (lf 6510288969) (lf 11543969816) (lf 9371702681051725103134)) (node (lf 26941189316623) (lf 136355549880488) (lf 900799095143366672) (lf 900812290893873192)) (node (lf 139101174472877) (lf 16712130743) (lf 864778000074522648) (lf 1144026468424073292)) (node (lf 100949364644900102929465358) (lf 3178789) (lf 810740295393411100) (lf 134148203626532)))) (node (node (node (node (lf 11543904397) (lf 855787287454646310) (lf 11543904397) (lf 11543904397)) (lf 62128917192777) (lf 3375445) (lf 1135002771930857500)) (node (lf 2080612377) (lf 1810587) (lf 98966650126366) (lf 7527091324072197799966)) (node (lf 64325255864371) (lf 140203907735727) (lf 9371657637358869921808) (lf 105564793995310)) (node (lf 9371810785588483047582) (lf 114852675792889672121417788) (lf 810731502253277208) (lf 1144024264971386952))) (node (node (node (lf 927837191354318991) (lf 134148203675698) (lf 927837191354318991) (lf 927837191354318991)) (lf 1745107) (lf 3375473) (lf 12885688348)) (node (lf 22542605918217) (lf 16980353237) (lf 12886327342) (lf 9298086841542593069086)) (node (lf 93696104730989123407757334) (lf 132507192107241) (lf 927820694518611984) (lf 900818887963639860)) (node (lf 13826064583) (lf 9445881518900173848766) (lf 918817893310365720) (lf 846751500763185160))) (node (node (node (lf 14228324501) (lf 8560226102284798001212) (lf 14228324501) (lf 14228324501)) (lf 2023641) (lf 3383707) (lf 1144046255204073500)) (node (lf 1900713) (lf 62129454243881) (lf 17046683744) (lf 783718700582027304)) (node (lf 137451705696410) (lf 68727329169461) (lf 918817891967795224) (lf 1080963973644025910)) (node (lf 59928820162573) (lf 141304358904001) (lf 810734797835190300) (lf 9445579723841686962196))) (node (node (lf 118757524668552) (lf 8120901657) (lf 116558433779736) (lf 1116987276192055326)) (node (lf 61027123585067) (lf 7181262891) (lf 1080943082922541072) (lf 1134999473396383784)) (node (lf 69823216672815) (lf 113643749955258445950943320) (lf 711652310450946072) (lf 1117009268706312276)) (node (lf 8781650092566125297862) (lf 3195179) (lf 918826688060915740) (lf 134148203675684))))) (node (node (node (node (node (lf 1122313) (lf 1153024867290284068) (lf 1122313) (lf 1122313)) (lf 44535523156041) (lf 3326259) (lf 1144006672784883740)) (node (lf 4093878293) (lf 14564270233) (lf 1409052) (lf 9150368773764572102686)) (node (lf 15973466287) (lf 139104396091565) (lf 6420178585559972954128) (lf 100067101638710)) (node (lf 12953575583) (lf 9445854497302812360920) (lf 6715371531134182948888) (lf 139650862661728))) (node (node (node (lf 25840603766799) (lf 855787287454646314) (lf 25840603766799) (lf 25840603766799)) (lf 114912858316945) (lf 3359063) (lf 1080962874132037660)) (node (lf 6509813777) (lf 9224371956932425629850) (lf 131951999451166) (lf 9297978755151535980574)) (node (lf 64324987412501) (lf 131957436039342) (lf 864786795630805008) (lf 900815589428756526)) (node (lf 140750441922748) (lf 9445872513899808129212) (lf 9371765728147973521432) (lf 1135043453861691488))) (node (node (node (lf 114908697043081) (lf 1153055653616320562) (lf 114908697043081) (lf 114908697043081)) (lf 134704470204565) (lf 3408249) (lf 1144024264971190300)) (node (lf 57728185999399) (lf 778271) (lf 13691781196) (lf 1134993975838244894)) (node (lf 31339772813353) (lf 132507057856721) (lf 9298239956233342550032) (lf 1135006070466150452)) (node (lf 8560226109437932765320) (lf 70927023808625) (lf 954846690329395224) (lf 8560136001704948105224))) (node (node (lf 3691241495) (lf 2023575) (lf 3539327) (lf 6641584558137745408030)) (node (lf 163834346430474) (lf 62129453998121) (lf 684626314640162832) (lf 918839888374759464)) (node (lf 12953559221) (lf 138555110105300) (lf 1134990677302804504) (lf 918844288031883336)) (node (lf 130306960629957) (lf 1157564759124410608) (lf 927828389891653660) (lf 140746078601252)))) (node (node (node (node (lf 110512261243017) (lf 103358119936038) (lf 110512261243017) (lf 110512261243017)) (lf 62128917192783) (lf 3547567) (lf 810743593928343580)) (node (lf 86441664369572064459407374) (lf 1007709) (lf 786460) (lf 7527082316872943042590)) (node (lf 62125695688721) (lf 131957301805228) (lf 7379409277394614468624) (lf 139649520484448)) (node (lf 140200686117039) (lf 17114833147) (lf 1135001674298916888) (lf 1135043458425127032))) (node (node (node (lf 43433863667727) (lf 103358120001584) (lf 43433863667727) (lf 43433863667727)) (lf 132505178579145) (lf 3408225) (lf 900819985864507420)) (node (lf 6509764625) (lf 6510321693) (lf 98967321215016) (lf 9298059819944828796958)) (node (lf 64325255864341) (lf 62129722499121) (lf 9371765723749927010320) (lf 1135002771931267118)) (node (lf 1613893) (lf 115457138711704186634616894) (lf 954868684320047128) (lf 116011093688358))) (node (node (node (lf 114358941221000) (lf 1071960072789655608) (lf 114358941221000) (lf 114358941221000)) (lf 729159) (lf 3187075) (lf 1144027563506122780)) (node (lf 31338833158153) (lf 106390194929471084095537232) (lf 16107700336) (lf 9372026940224896368670)) (node (lf 66524279136297) (lf 7852679219) (lf 756688302966538264) (lf 9372026952319524274228)) (node (lf 5302231115) (lf 70926889590881) (lf 1116976278525444120) (lf 846754799298101262))) (node (node (lf 1253401) (lf 5973385289) (lf 79171280199696) (lf 756691605259616286)) (node (lf 129754989961356) (lf 132506789159081) (lf 810727101253779472) (lf 1116998271979421736)) (node (lf 16980091061) (lf 8121147447) (lf 6420178589958019465240) (lf 112163071721548)) (node (lf 8707854109071898132620) (lf 3522845) (lf 1134993975837704220) (lf 140746078683172)))) (node (node (node (node (lf 2885804043) (lf 114354578456614) (lf 2885804043) (lf 2885804043)) (lf 62128917192781) (lf 3359055) (lf 95663954444316)) (node (lf 999903581552459926) (lf 1007643) (lf 92369580261406) (lf 9297969747952281223198)) (node (lf 1482805) (lf 62129856700463) (lf 8855148803294062952464) (lf 900825490267897902)) (node (lf 12819226783) (lf 114852675792889672658419804) (lf 9150368770466037219352) (lf 1080973869248675912))) (node (node (node (lf 95668115996815) (lf 1044938474622779440) (lf 95668115996815) (lf 95668115996815)) (lf 1080978823360118928) (lf 3514795) (lf 1116992771199516700)) (node (lf 1384489) (lf 8389369933) (lf 1409120) (lf 9298077834343338311710)) (node (lf 134153036538004) (lf 111225898279995991999184944) (lf 1135012668878323728) (lf 9298276001523035996206)) (node (lf 14228750533) (lf 9445881521099734106334) (lf 1135012669415194648) (lf 846751500763168776))) (node (node (node (lf 46732801187861) (lf 1153055653616320568) (lf 46732801187861) (lf 46732801187861)) (lf 974919) (lf 3441021) (lf 139646433230876)) (node (lf 57727649128457) (lf 13060808272824844976194) (lf 14227865684) (lf 6715398561528040243240)) (node (lf 66524279021593) (lf 68727597867061) (lf 819738698689249304) (lf 1080969475899916342)) (node (lf 13826097355) (lf 141304359002305) (lf 756691601501437980) (lf 846758097833033748))) (node (node (lf 972861642219094152) (lf 8120967257) (lf 98966247473176) (lf 810742501530304542)) (node (lf 34637770743847) (lf 131957033337000) (lf 918813493921284112) (lf 918826689403387944)) (node (lf 139100905971885) (lf 17114783927) (lf 7379409281792660979736) (lf 1117005970171428942)) (node (lf 100949364644900102929432590) (lf 3162407) (lf 819747494782369820) (lf 140746078699556)))) (node (node (node (node (lf 13691388045) (lf 936852081955274790) (lf 13691388045) (lf 13691388045)) (lf 53331750363153) (lf 3391829) (lf 1144009971319816220)) (node (lf 2080612369) (lf 2056403) (lf 100066161770526) (lf 7600878300367170224158)) (node (lf 33538661834789) (lf 132507191861423) (lf 6420223621556246741008) (lf 1080969475363045422)) (node (lf 141300197744829) (lf 114852675792886373586534460) (lf 864791194214252568) (lf 1117004865827766348))) (node (node (node (lf 1187857) (lf 140746078748722) (lf 1187857) (lf 1187857)) (lf 1744981) (lf 3441009) (lf 109957605818396)) (node (lf 57727112241189) (lf 16980353229) (lf 12886376500) (lf 9150539910550412492830)) (node (lf 93696104730988573316399126) (lf 132507192107217) (lf 1080943082923098128) (lf 918833286473154612)) (node (lf 99135754527527676485861384) (lf 2105473) (lf 9150503878454858579992) (lf 1044909887320277000))) (node (node (node (lf 14228553877) (lf 8781587031169715273788) (lf 14228553877) (lf 14228553877)) (lf 1777815) (lf 3408255) (lf 1135043453861691420)) (node (lf 15570641032) (lf 66527500754985) (lf 684626310076760080) (lf 9371729708147047514152)) (node (lf 16778756250) (lf 139104933028053) (lf 954846689523630104) (lf 1116992771199860790)) (node (lf 100344237589254090412032012) (lf 141304224751857) (lf 819741997224149020) (lf 3221536804))) (node (node (lf 2080612379) (lf 14564368585) (lf 10201333784) (lf 1135001674701570078)) (node (lf 61027123585063) (lf 1941613) (lf 1116971880478375952) (lf 1144006672785342504)) (node (lf 69823216672799) (lf 113643749955258445950943288) (lf 8855148807692109463576) (lf 1144030866470584404)) (node (lf 8191291231262545068174) (lf 3244331) (lf 92365419511836) (lf 140746078748708))))) (node (node (node (node (node (lf 92919001391241) (lf 1153055653616320548) (lf 92919001391241) (lf 92919001391241)) (lf 53331750412365) (lf 3359031) (lf 11543511068)) (node (lf 4093878285) (lf 16711884953) (lf 12080021532) (lf 9297942726354516951070)) (node (lf 15973343374) (lf 132507057627309) (lf 6641539514444890226704) (lf 1080977171810222158)) (node (lf 17114341567) (lf 1121531563521933528) (lf 756688306724732952) (lf 1117024661869101168))) (node (node (node (lf 43432789811215) (lf 936852081955274794) (lf 43432789811215) (lf 43432789811215)) (lf 132505178595529) (lf 3391835) (lf 1116991671687872540)) (node (lf 1946361873) (lf 6510321749) (lf 136350046027806) (lf 9371765731446508404766)) (node (lf 33538930286629) (lf 1144046262788145326) (lf 783705506442493968) (lf 918829987938271278)) (node (lf 17181450430) (lf 9335178535360133824700) (lf 900825488791502872) (lf 1144050653250650208))) (node (node (node (lf 79724123619464) (lf 855787287454646328) (lf 79724123619464) (lf 79724123619464)) (lf 9003002018649834406084) (lf 3424633) (lf 954875276826345500)) (node (lf 57727112241161) (lf 1827023) (lf 13825998926) (lf 1144001175227203614)) (node (lf 31339772813337) (lf 9445818464107210014928) (lf 9372026932528314974224) (lf 1144013269855109172)) (node (lf 8560262138234951729288) (lf 70927023808609) (lf 9150539907251877609496) (lf 8781496930589865377800))) (node (node (lf 10671562903) (lf 9076798002143725928598) (lf 86871082516496) (lf 6715371534432717832222)) (node (lf 12617883788) (lf 66527500509225) (lf 711647907975233552) (lf 927847087629516840)) (node (lf 12953559213) (lf 138555110105268) (lf 1143997876691763224) (lf 109964048465992)) (node (lf 130305886822541) (lf 3252619) (lf 86867861291036) (lf 3758489636)))) (node (node (node (node (lf 109961364504713) (lf 127550328537126) (lf 109961364504713) (lf 109961364504713)) (lf 53331750412305) (lf 3424585) (lf 819750793317302300)) (node (lf 105014032031887) (lf 761883) (lf 16107044892) (lf 7822230222052832739358)) (node (lf 62125695639569) (lf 1957999) (lf 7526983229984559317008) (lf 6715425586424339398702)) (node (lf 140200686117023) (lf 2072827) (lf 1144008873553674264) (lf 1144050657679884408))) (node (node (node (lf 96217938927759) (lf 127550328602672) (lf 96217938927759) (lf 96217938927759)) (lf 114912724066449) (lf 3440993) (lf 918834384642424860)) (node (lf 1315106070263562277) (lf 6241820749) (lf 12886278184) (lf 9371846796239801221150)) (node (lf 64325524299813) (lf 70926084153425) (lf 105562780729360) (lf 1144009971320225838)) (node (lf 46734412161093) (lf 115457138711704186097745982) (lf 105563317600280) (lf 116011093688376))) (node (node (node (lf 3422740499) (lf 1098981670956531768) (lf 3422740499) (lf 3422740499)) (lf 974937) (lf 3219847) (lf 131948912312348)) (node (lf 57728185999397) (lf 843877) (lf 16644571256) (lf 9298275992726942973982)) (node (lf 66524279136281) (lf 2007157) (lf 94568200765464) (lf 9298276004821570879540)) (node (lf 7181279307) (lf 70926889525345) (lf 1134990677303361560) (lf 846754799298150414))) (node (node (lf 84122774184073) (lf 8120901717) (lf 86871619387416) (lf 9150341752166807830558)) (node (lf 26941189349415) (lf 136904835670185) (lf 819734300642738192) (lf 1135012670488936488)) (node (lf 16980091053) (lf 8523800631) (lf 6641539518842936737816) (lf 1080976073640771660)) (node (lf 8707854109071898083468) (lf 3473695) (lf 1144001175226662940) (lf 3758506020)))) (node (node (node (node (lf 1155085) (lf 127550328602662) (lf 1155085) (lf 1155085)) (lf 53331750395921) (lf 3408207) (lf 1080959575597105180)) (node (lf 999903581552459918) (lf 104576584825608356753915930) (lf 11544018974) (lf 9371756724247253647390)) (node (lf 33538930286643) (lf 69826438094895) (lf 9150296708473952649232) (lf 918839888777412654)) (node (lf 17114325151) (lf 114852675792889672658419772) (lf 9297942723055982067736) (lf 1117002666804510792))) (node (node (node (lf 113260302041231) (lf 1071960072789655600) (lf 113260302041231) (lf 113260302041231)) (lf 1080978823225868432) (lf 3228003) (lf 1135007169977434140)) (node (lf 26940786663461) (lf 8389369885) (lf 16644407416) (lf 9371864810638310735902)) (node (lf 93696104730989123407855654) (lf 111225898279995991998988336) (lf 1144019868133081104) (lf 819754094670823476)) (node (lf 5302198343) (lf 9445881521099733975230) (lf 1144019868669952024) (lf 1044909887320260616))) (node (node (node (lf 117110136316053) (lf 8781505966376422457404) (lf 117110136316053) (lf 117110136316053)) (lf 103367511432038938879508502) (lf 3506557) (lf 1117024657037197340)) (node (lf 57728185999369) (lf 7047274535) (lf 16643981408) (lf 864786797241417768)) (node (lf 12752224410) (lf 66528305913909) (lf 105563317043224) (lf 900819987475267638)) (node (lf 1679437) (lf 141304358969585) (lf 94568603435036) (lf 7674692292762348781588))) (node (node (lf 118757524684948) (lf 6510288921) (lf 100065759117336) (lf 819749700785061918)) (node (lf 25841409253391) (lf 136355079848104) (lf 927820693310242832) (lf 1080956277062631464)) (node (lf 1564735) (lf 139654621749430) (lf 7526983234382605828120) (lf 1144027567935701070)) (node (lf 131405666967695) (lf 3211559) (lf 105564390883356) (lf 103358120001572)))) (node (node (node (node (lf 112161729937549) (lf 1044938474622779430) (lf 112161729937549) (lf 112161729937549)) (lf 62127843385361) (lf 3424597) (lf 819754091852234780)) (node (lf 6509813789) (lf 2056395) (lf 12886196254) (lf 819742000042917918)) (node (lf 64325524299827) (lf 140203773255855) (lf 756683908678221840) (lf 1116998272382074926)) (node (lf 12953567420) (lf 141304224719085) (lf 819738701508034584) (lf 1117009263874277460))) (node (node (node (lf 3288473615) (lf 936852081955274802) (lf 3288473615) (lf 3288473615)) (lf 102762974726248130400632900) (lf 3457393) (lf 1080973869248479260)) (node (lf 31339370061863) (lf 794719) (lf 12080382004) (lf 9298113863140357341214)) (node (lf 135252682399894) (lf 141303419363561) (lf 1116971880478933008) (lf 927840485727911988)) (node (lf 128106595131529) (lf 70927023841401) (lf 927825092565123096) (lf 846751500763217928))) (node (node (node (lf 116560313385109) (lf 9445831947411052724284) (lf 116560313385109) (lf 116560313385109)) (lf 2023635) (lf 3441023) (lf 1144050653250650140)) (node (lf 15570641032) (lf 66527500738601) (lf 5829855753602429288464) (lf 810740298346299432)) (node (lf 16778772634) (lf 139104933028021) (lf 83569326391320) (lf 1135007169977778230)) (node (lf 130305886871749) (lf 141304224751809) (lf 105563719712796) (lf 3758407716))) (node (node (lf 1302683) (lf 16711885013) (lf 138548666662936) (lf 1144008873956327454)) (node (lf 91277957943850287122169894) (lf 68727060930661) (lf 1134986279256293392) (lf 9372026945722454507560)) (node (lf 69823216607263) (lf 113643749955258445950812216) (lf 9150296712871999160344) (lf 131954281152608)) (node (lf 8781650092566125297806) (lf 3309867) (lf 1080956277062172700) (lf 936852081955274788))))) (node (node (node (node (node (lf 110511187435657) (lf 103358119886886) (lf 110511187435657) (lf 110511187435657)) (lf 62127843434573) (lf 3424567) (lf 138550008840220)) (node (lf 85837127663780156267462668) (lf 761939) (lf 1572892) (lf 6715425577628246376478)) (node (lf 26941189333009) (lf 139104127393965) (lf 6715326490739862650896) (lf 136350985551968)) (node (lf 106115691372703) (lf 1153058410315186392) (lf 9150341748868272947224) (lf 1135039060378615920))) (node (node (node (lf 43433863553039) (lf 1071960072789655594) (lf 43433863553039) (lf 43433863553039)) (lf 114912858284177) (lf 3318163) (lf 1135006070465789980)) (node (lf 6509797401) (lf 6510321741) (lf 138549069316126) (lf 105563720253470)) (node (lf 64325524332597) (lf 139654017433774) (lf 810727104206766096) (lf 1080959575597514798)) (node (lf 17181450428) (lf 2089087) (lf 918839887301017624) (lf 1144052852273938528))) (node (node (node (lf 114358941237388) (lf 936852081955274808) (lf 114358941237388) (lf 114358941237388)) (lf 9003002018649834406036) (lf 3449251) (lf 1117004865827602460)) (node (lf 31339370061861) (lf 2089183) (lf 14228652116) (lf 9150666011339979096094)) (node (lf 66524279136309) (lf 1153054011731804368) (lf 9372080975723843518480) (lf 9150666023434607001652)) (node (lf 8560262142083443769480) (lf 70927023743073) (lf 9298113859841822457880) (lf 1044912086343680012))) (node (node (lf 12282175639) (lf 1777753) (lf 12886081552) (lf 864783498035396638)) (node (lf 15839232173) (lf 136905372803273) (lf 756683904920027152) (lf 105564391342120)) (node (lf 16980123837) (lf 1135043461982617780) (lf 6198817661073102192664) (lf 1117002671636545608)) (node (lf 130306960629901) (lf 3350935) (lf 1080950779503951900) (lf 103358119936036)))) (node (node (node (node (lf 109962438246537) (lf 140746078683174) (lf 109962438246537) (lf 109962438246537)) (lf 53331750395977) (lf 3293515) (lf 900815587817930780)) (node (lf 105014031999119) (lf 1007691) (lf 16643981340) (lf 810734800788160542)) (node (lf 11216124826914795094032) (lf 69826572574799) (lf 7600770206279531741200) (lf 810743596881182766)) (node (lf 12819292319) (lf 2089211) (lf 864786796167675928) (lf 1144052856703139964))) (node (node (node (lf 113810124972175) (lf 140746078748720) (lf 113810124972175) (lf 113810124972175)) (lf 132505178579089) (lf 3473761) (lf 100062001020956)) (node (lf 30239724216359) (lf 8389369941) (lf 11275075624) (lf 918821191845249054)) (node (lf 12617949332) (lf 70926084153393) (lf 1080969473349779472) (lf 9150666020136072118318)) (node (lf 117111747322053) (lf 115457138711701987074490430) (lf 1080969473886650392) (lf 74769341120520))) (node (node (node (lf 1220629) (lf 1153024867290284088) (lf 1220629) (lf 1220629)) (lf 729111) (lf 3391869) (lf 136347495694364)) (node (lf 57727112224777) (lf 876645) (lf 16913006716) (lf 9372062969021915398174)) (node (lf 66524279119913) (lf 68727597867123) (lf 783709901133414424) (lf 9372062981116543303732)) (node (lf 99740291179273090748661770) (lf 70926621089889) (lf 1143997876692320280) (lf 846754799298215950))) (node (node (lf 119307280490633) (lf 5973385241) (lf 711652308504789016) (lf 9297915704756752678942)) (node (lf 26941189349391) (lf 136355549880520) (lf 105562780172304) (lf 1144019869743693864)) (node (lf 139101174472885) (lf 17114800375) (lf 6715326495137909162008) (lf 1117004870659801164)) (node (lf 100949364644900102929465414) (lf 3490079) (lf 783718697226534940) (lf 103358119952420)))) (node (node (node (node (lf 112711552868493) (lf 140746078748710) (lf 112711552868493) (lf 112711552868493)) (lf 62127843418129) (lf 3457359) (lf 1116988373152940060)) (node (lf 999903581552427150) (lf 1810635) (lf 95668115193886) (lf 7379517371482252951582)) (node (lf 31339638579237) (lf 140203907735759) (lf 9297870661063897497616) (lf 954868685796442158)) (node (lf 140200551768223) (lf 114852675792889672658288700) (lf 864790094702608408) (lf 1135017065582428232))) (node (node (node (lf 113261375783055) (lf 103358120001586) (lf 113261375783055) (lf 113261375783055)) (lf 696403) (lf 3342691) (lf 1144014369366392860)) (node (lf 31338833174565) (lf 14832804045) (lf 16912842876) (lf 927828391100006430)) (node (lf 93696104730989123407855638) (lf 111225898279995991730552880) (lf 900799096754339856) (lf 9371765743541136310324)) (node (lf 13893181639) (lf 9445881521099197104318) (lf 900803494800850968) (lf 74770012225544))) (node (node (node (lf 12080840853) (lf 7674728343549600366652) (lf 12080840853) (lf 12080840853)) (lf 1777863) (lf 3359103) (lf 1135039055815114780)) (node (lf 1384584) (lf 1908841) (lf 16912449632) (lf 7600842277067709333544)) (node (lf 16778772668) (lf 68727329300565) (lf 900803493189877784) (lf 918834385984782390)) (node (lf 59928820162629) (lf 141304358969537) (lf 783713199668314140) (lf 9002857866071852417044))) (node (node (lf 118757524684936) (lf 8120901705) (lf 12886147096) (lf 94568603975710)) (node (lf 61026049810471) (lf 1117024664621220008) (lf 79171279880208) (lf 1116985074618466344)) (node (lf 34638307647519) (lf 2039929) (lf 7600770210677578252312) (lf 116561118232660)) (node (lf 131405532684431) (lf 3162411) (lf 900812289282998300) (lf 127550328602660)))) (node (node (node (node (lf 13691617421) (lf 1071960072789655590) (lf 13691617421) (lf 13691617421)) (lf 62128917192721) (lf 3490133) (lf 900818886352863260)) (node (lf 2080579601) (lf 1663131) (lf 116558836432926) (lf 8855256897381701435422)) (node (lf 29140480991253) (lf 139654084813006) (lf 94567664451600) (lf 1135012670891589678)) (node (lf 140750441922748) (lf 9445872513900345131228) (lf 8855256894083166552088) (lf 1117024657037197408))) (node (node (node (lf 44533509398537) (lf 1098981670956531762) (lf 44533509398537) (lf 44533509398537)) (lf 102762089264516544363790356) (lf 3482023) (lf 1117002666804314140)) (node (lf 57727649128487) (lf 778319) (lf 12214599734) (lf 1080950779504492574)) (node (lf 16510279830) (lf 141303419363537) (lf 1134986279256850448) (lf 1080962874132398132)) (node (lf 128107132035209) (lf 70927023841393) (lf 9150512885654113337368) (lf 846751500763332616))) (node (node (lf 1237015) (lf 2023623) (lf 3473791) (lf 1144052852273938460)) (node (lf 15570641032) (lf 66528037642313) (lf 774702708455309328) (lf 819747497601056808)) (node (lf 1548349) (lf 136905641074869) (lf 1080947480969052184) (lf 1144014369366736950)) (node (lf 130305886871693) (lf 141304224686273) (lf 900806791724777500) (lf 103358119854116))) (node (node (lf 4093878299) (lf 14564368537) (lf 139648178307096) (lf 6715398556030482104350)) (node (lf 91277957943850287122137102) (lf 68727060930637) (lf 1143993478645252112) (lf 95669055127598)) (node (lf 12953575607) (lf 113643749955258445145505848) (lf 9297870665461944008728) (lf 136352327729248)) (node (lf 8781650092566125265038) (lf 3457327) (lf 1116985074618007580) (lf 1044938474622779428))))))
set_option maxRecDepth 524288 in
private def p13972 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ec3db40c5818a1ec246ec0bb017e1f9a45fc8bf06fd236e04d868e818b03143ed48d9813a02842b0474f813a18c2238c4b308e2029c24145a1874e168c2d0474d8e9a0f043a74449854e084c165440f80ae1122112c225062e0d1a0edc00900910206207808103b5025603e809491af05e438741c584b609840e248d581421762469c0a309b5234608e8136919f08c402548cd8ca20ef432948cb8132172a464c3070745231e0fa823290d3072c0f8485d86060e8a0d1c18302ca068a15fc36b06d218da12ac2bf04a91d861b583690ec1210616f83aa8b8709cc2e14803806201222d0c36d0b411e761d7841d883a0b2a2e1c26d04f2170a2e2c5c504ea1e723a3c8c70e9e0f1c3a3446388c6200c434884090070474090880288c72014231885c88af115c16548c7918e0f3c1e2874a918f1cfc1e187448a570da41b5852a918b06b411f441f883e0b32461c35311330e2444c82c091830df445fc2cf0595168e1b4836b0b4522f61b4836b0ebd118e08d88428813102423145c786aa0d4c2e348bb8016019c43248b582ce22d222bc457085122e618883ae916f042c1888336916b05fc0cf48b387120fca42bc1ad10ad22c602987d890ff21fc1bc47d786b2014c0b087d6915f051c1be4435836a10d21c3c28505d20e1a44ec2a504d2083c0d6889c915b0b944494871800a01c21e8c3d107160dbc1d94003809e000c0384077800a01da217c36d10e10e0e17580de8487105c21741c780ca01da0e1c2e7038e070c12f82430705221e443824091570c341d448a39146117a454c2ed03610fb620b83ec88670d3421948a7851e0ea2452c27902a21032451c41703e122861c4836907510bf617e839291230534448486390c608f244fc00905020bb444d4445854a0d54222487983e621e41d64197832e0ed244ec23f10c210ac165488d86d221c61c482c088a301f4048444785fe0cd2222c2cb10c609021dbc38b076d06ee16f81ba88730e2c1d94435839607ba213c31102f20eba212c38908690eae1e18438858b0db444641ff858a07fa09ac3d30269090611b8240847b08dc11e42cb857a0b2a160c2c10755022e161808a875b0b041d643a985820ea20f9c2bf03e507be15f81ee83e30afc0f84411888e111214ac4510529103e2288410839f109c0e74295884a0a520e7c40f039d09ee15e8870848b09ec15b8244875f0b041d7485f86d6217a039c28300e5092611c824883f70b140fd41fd858a07f20fcc2c503f10ece16383b2876f0b1c1db40978592025a048c2c901210ed61c583b4913706dc11381c687070a041ed82e7070500b6016807d0326025616480949133108c1be426384c601d244bc2c5036e09921f9c35907e52216086833688ab019443243f3846e0ad40b083f2883f107c22a43f3872e014c1f9444f84c2071a20dc14b06d60df2206c369077a0e2415a816106a622141cb411186d20ef41c4826d06a20df422184510836113c088440b888e10321f5c40b07d501ce032800700e52256057880888b30dfc220845788b20b0422b83aa889b0b240db82270899224e0a5889186d60dfa123c27f048d08fe11b823e88771114223843a90d709f4435424786c2091a056c2c7015910ce11b804f0481107e219841e88271164209488f871a05ac1ae83a088730b041b48438911b05e4445443986220cdc1d78401087121ae11c886a887f093c1268138848b08e4122443d887e10f21dac2c707a20dbc1da486b86b621aa0f6c2c903d9024e1648092848f08e415c8246911702bc09c43ff887e0ffa444c239048d22161be8885089d221e43f837c910b1144221488384fe01d20c8c23706a20902056c19101592206003886490ff2184221487d87be069a43dc35506f901a61648068880b0e241fc41e583ca1012211c401088109560da84590846095243cc45f082f10fc20b487786c20ae41d04135830a059c0d14111856a08dc1a8839701060902026c13502720134088487580ca21b20cac2c9032a024a123c055048d21ce13b82df06fd10d6160817d086921c61388219059521be017815683ff08a40ff486782ce219a436c2c90306024a435c2b9048d0a8615083a090d304b43f94407888e101a433c38d0741113601781fa889708e415b8246889308e41234245835e091221bc239048910c6219843087730b1c0cb8319077110d618883ac8813102c20443ef87de106a20ec4290803116422b43f985820db40bd83aa87ef06dc0e343f588a2113a1f9c4530482063e223841c80d3063c034809287e3113c1f7c45108b50fa61c7836f058e0f5c0c283b486e710cc1f742d188a20fa2167c4310866112209ec06706e604f2166c389072d07b60328092815b0e3c1b983b48027000407a82cf01620b3416880ad03da004a167c3f307ea112c22683f107f202b4167801281c302a42aa4013802603d407041ed83da0fc20f3c1df03ce0a8a1f3c5d90aa2028431043e586720bca0f2c4590881023e047803283c707940d941dd83c6077415142d385a60f9c21b429787e6112c20041ed88960fda0f4c1ed052e07a20e4c3e5086a0b4a0e1c1c904ae070a121c24303652196141807690c710ac430c4510835076e0e581da82af0b140db81d1044207ea03cc38d02da0562038c07904b601c20aac15705420552049c07d0125217e13c814d06f9) (ReplayFast.packedGroup 6 0x1af436683590d751af61a983550d791a361a8868c86f70da41bd470586220c5438240c1819603043ef412d825a1fb2400c11d02291fbe400811902521fba400c7f5024220da3a5c315004e228c1d4437182c61b920d0c17f02c606820a0c37102fe050238fc14302ed01e603e819300f1199e0f88428891f09cc1b483c705be0b3c462837887470e340b683a287630ec40808324890b1d2c3be8783077e1e0217ac485091e0f3c1e18782837b06f417a45dd8e3e1c641e5871c833311440cc45098a12177447784ee8bbb026c04e852c8a13177433385088f1b13ac31080a30bb11e261de85ca8c8b0efc10b45878dee19142c380a70bfd1916400866d10ea1baa291c523021a1c6a247c789078a1df2242c78d0efd12060c0894088c70a9415382ab0c89115604e86cc86830f2c1e2865e83671b3c1e086cc818b0314003892901ae06cc003828310ca0714130891b05e1031600380d7117e2304038845500aa123c1a0816501890d0624c809d09090316073830306ca0d0404e8493018a129a1a0c4810922031606283cb0682118a247c4a5013a123a426c3cb1099230645f800701ae12bc0628165122e069a45fc00701ae22fc25782f1018922fe0038455000e035c17880c509260274240488984e622fa400c8010bfd21361a988c0907f0f3c364483982ca0f8a400c09d0ded1fe604e86a08fe3063446142cf84e60b7c13d82cf06f11d4611c805a824b0f141e58750823709fc4444115822a1fc441f81251071045608a8801022e213208ac11502361fe20f8c413080207c23fbc0af01fd1f9601981fc817f1f943fb80bf0fb904e61b68138928305940ce425380ca11420f9c36b029605da0f8c1f303e2094c453493f84c20242433c2b906b6219a1c3c36f07aa0e1a1a2c71f079a1c6a033c06706e204fa115c22b05ce0c041a2420584e60812156c26b055923661e388d883870a040e1452f8a6a0f1c29748c9871a0f74464493d8726049c1cc478b87120e623c2c78b079a1e123c6c78d078e1e123a5c74b0f1e0f343c4474b878e0f043c347498f1a0f043c547378e6e1d441e6874a8e6f0f1c1e0874882930524162444b87ba223a13ec27d08951c3639b817d0e1906ee0d681ba927705f444649398062088c0e881fc874b0c1c1d241f983c2077c0fc439783020e5a49bc35507360b3c48a487f90fe090249ac109075524ce172814f06fd072e15381ca92630b844494173860e005c0b980ea925f002449447638432084c3b1492d841e1c4a495c017008d11661b4845883d70aec00b830703d52316220828b118924a61168912924f0c140754925829e1032491c0671101248600280de923f0274243488b890e0274264417780c605dc445491d800a012a48ac14f12290fbe44683ef0321246e11881c0915b09dc456491985be155a48bc34101cd08be00280d683d308bc0f441eb83a2088c0f54435802a011a101c203086906461578190922b0b941264913802e012a460c2a904e623021f6c2df039d0e5e1c6815885df0024177426386a20e5a103c2070056022c1f6826292230bbc06c490f82961cd2443c26d110d24363af81770e59233e00388ce9007089c401490b801203723c8c2df0f21241e0be817b0e21231620082c08f23042c1d543e3834e06740c283e2832309b40c844178712241c446420584da09dc3c841cb8396081418a8417075d0e0e004838291870f640d248af86d2230a1c0c273054e0d541c040ad87b202b243dc3d9033f06140cf486386d622ba1c0c20f035a218c1654313841e115a131c31310d1096612c826286f709b443d424d86f609341c0414180ce0502049c1930125224611881da855b0ab44624001817e0002121c3c7048511161398444884f0db421345c58b861712212c3bf0849073e13c8890835306a40e7439b854a0e6a43bc38d02d621da160c369058107be10481b503dd24261f081a685e70014179490788b60fd41c9426588b60fd4166406d80da0992482c1670339240e0c0819c838b0714432490187ba059c0d347af82e2069a223c16902610e6e13482ca842f085c22340c5818a1eba1cac39505160e6a47fc3bb034d23f633b85890132181247dc0a70ced23e604e80990b111536050854c91ef02a42f348f589ba02a42a448d3813a028446948f38f1a0c543b948f1867a0362477c0a30c7123b604c85cc801f06fc00746a7814217822aac6a70c7202842aa46a7813202742d645718d4e1774053857091d702842af46e582fe0672370c6e50ce205dc37046e582fa05e433246e382ea0672333c0a90d4d00f601e80008beb1b9c37282050dc5152e33580a70acd0b562a5809d0b090a5e2e980a10a95043e3738667013a17d2058c2e10212052c416400180020b54078810f052e02c2474c0410035239e30380a70b15239613e82b906b610da446c3bd1119238e13882090595238613882a90595237e2d282450b4d090e105830f082e0ea412682530596090c0f7441788be118420b843103de092c16548d984e2086422b48cb837a06c23e0c2e105be1bc22c1c14f028e05442c147bb8bda1ede05385808f6b029c2bd47b18f621b04465864e8f6323642f480a70af91ebe3d787f70fc203043da47af8f5e02dc06587ba8f5f1f0405c881481a70ae415d81b2818b031406480bf01a61eba062c0c5019e)) (q (ReplayFast.packedGroup 6 0x1f603e819302b905ae465838482b70d6c0ee824510d60ae411c815b00ae0b2403e838d005e074c151415b871a01f40b5815a8867106439380af0de90cd617f833483bb0b2403e838d03b90f6e219813082530e341ed816b0252223a0b4c169089900be0178252889b111c219c433025d107e034855487af107c1204365813a1b1a19ec07d02b9009e0138836866b084c19a433385fe0cca05ac0b50ff90c6e170893480ef0b5c03b430d830a0672179c4310d150a7e003880283970db40e5429d83061a7a04bc09709a509860bc885084af087445b41ff87ae069a0fec21d0f2107c600382f2837b1dec1e28778812f025c2444199878e109a04bc097098d05b60b684e6827f0c340814097827e025a0b1c17f1209049e1108126827f027443a849e822f08b40038912822b058c48440bb862a07c204bc489014e11e2048c13503f501de00381bc80df0e241b6806302f60fe422d845d07ea101c1c98399127a2342023c20f0aad0046023802f00220984037829d053e056a008c229005e07f418d831700ee011c048829f089a01bc12f8097002204fc0cc88f1034d0046008804880ef011c017806503fa024404b829f00de095c08b860500ee069c1f0833d06ca02ec08a84aa822f0a7c037825f06360c5c09f8198808f045c02341d18dde0f043734117862e07f2023c02f045201240178229008e07f404a802f03fe0984032806f03a211442c58891022e02ec256411785ce15c419e82e7017a0d9408b84aa8b17004406c833d05d215c41b28117097511460b6801e83ff00bc22841fd805e08a40fe81ff053e24fa094c29902b5048604e8690822f045c41d87f30252210a08bc1170ff60484429454d813217ea05ec0bd0a9a20bc05a88168a9b02dc2c540bd8ff61fac05e87e288e311c42a647bb814e02842e9405980b204ba3a8c0f1100d1b861ef87ae8a9b153447e41fb8f760274370406f845207ea036c06f0ea201b239dc0990b9d1b8605085648da702743ee468b878e112205fc0bf0d291476345809d0e750c8619c83208313002c17680de827b062409e412d825a161a132c38904ca0b02273c38d074b0aec1d2428389ce1404141866a89cf139c04d809d0a39139e27380a30bf50ec637083b10da52016013859e87b3051c206434980a60902141c0a30152174a0dec283113506ee113832282330f640de83488007000c0dd4117822e046440245c58aba084c2af45c38b861c621a2c3450e31170e38d83cf0e39070614081c084df17142e1826904de172a407c8650af12006407880090cf0264432c09d0136138a407c099013a1662400c56d014e1a3a3f7c0a50a211fa605485148fc3026c29347dd815214123edc0a309d91e3e0f281f2813f027c27b4783814217a23acc0a10bd51d2605485168db702742bf467b81ca12d2330c0af102118e602e88b0867f05a419f43b18db605ec330433f82c612c20fac1f5067e0ec22b8c5710e921dfa2b8c3770cf60f141de8780824f0a0c00583f6822b049c3f78114824f200409344b78b5a14b40528638883b0aa4139841d096d0b3e1e782ce837708440dd4289878a0a22068c2bb01a108ae1ed822a896f0ef4450441787ba219a0ddc26d0375059e136887e81a3059c46440c984ee24ca063c3bd082d030e00b8926817f02743a240bb818e02ec05f80bd01861fa2063c0d10192031c066880c81a31f743ed80d10fc102ee05a80bb096d15562aa8570812b060c01780948ea7058c1f1470982c61bf60c1819c861f06041ea41ef86da0c3c0f743d582c60672096c8870df9049e08a8127025a1fba093c115024e1fba1dcc36f07aa0ee2124c35f04fe092233dc67b0e921e9237ec6fd079e1bea33dc78f07961e0a227c8650506113a304c3bd115d181e02a888287470ef41d1447190ea11c22c5c0c7101d05661c6807d0306059c0ac428f84160c3c14741cb82f2072a1d0c35b074112de05b882c84fb1c2413e88e684930154124427d8b1619ec3038708846b015413e409380ca024a0dfc1bf046912d625884b502ce12da302c16710f9162e43a84b0896f0eec0d384b0896b12cc25b84b50782162c33e809d0c11162e25888750b15163617480d88b1712d444c86050b161d4c30283c1113212d43ac858a829301840a4458b8b1a0f042c546058c0a12c41dd88f90cee228e0c181a491331754258487980ae21aa2eac16711fd12d62ea84b4902b008431844b5896a12da2eac135096115362a685d481932054064880890bb03043dc47e5830a230a25ac7e5072212d23f2c3e9096103d640587cd01ea20822a6c09d0a99181e04e8606896b12cc25a83cb096d1d6605386068ea7029c304474f862a080a01cc7e5007110de13f84368407080c156469f87c20692333c3df02e22172318c0050089167e18a8878851f199c1cd428984e60da4147828908ad10fe203843e87470d441b4889883df229c0f7439f85760c1c1d141dd857208e41ad88e5073e07740d844198d3e167c3a786308407106420982028e9f029c3ac427d86be09f210dc21b08ad1a7e34f88750ea51a7e3ac874f0d3d221e1e183c50de922161aa888682a704240a9882a906f041c3fb478781ca12c23c2c78507960f3c3c345d58ad223ec2ea47ed85c222120b7c16f0d770f740d3468d8d761a3235ec6bb0d211a3634686928d77) (q (ReplayFast.packedGroup 6 0x12d407280b9020a127c18288e8886b0c0c25a43458e36170c1a283d10869127e0d380e7096112260c18502873303bc38d411f814e138207ac829023e1f9a070c0e1096d03be07780f483a307441cc44358e420f1c38c44338ee21dac1e2876e884714c429a83c50a59030606084ca87ef1ba437383cf0dd50ece1d986e8870b1ba437383c70ddd03ee07d8384879302a404e8502864f0a041fb832687671b9c1e686ec83a3074439483cd0e6507461e783c90e5503ee3c283b30efd03e640d882501ee216a060c4c9079a133a05cc0b910ba204205cc0f9017203043fa40f98f6602dc3df40d58f7a03e43e240cd81f6033442480b70ffd033e0e886ec819b237407d40cb81961ffc3d980d50fe9032e06780cb019a1f0a067c849019e1efa07cc0f70f7103ce21180f9103e03cc41344239046215407b881881f720743ef80cd102103e607d80f9100d047e08f87d287db010c06d42f5834e0bd2076c82501da206a1efc83d0ffa047c3ea43b387921e02077c0ef0f9603b43e440ef81de1d4214dc5450a860f0429d425d84ba0a6c1d943d7878a1b421a0c3410c9e19741e0865a86830d0446643a38cb219341e0865687331cbc39383cb0e610e163c2877c86b314cc29883cb0a590cae3f3880b016e20aa192c4f9020e18520ebc1d70bf106fe1a181be801f010c00742b38ed61ddc0d6876484db14b43be810d0dcd009601284f5005613a2012c023004a1842131c9190ac109662f385e905be177a0edc2b30f1506462a783110ac904ae095880e830f0ac40c88421031e0fac22980870526098a0a6c6cf11661b32095c0990fdd03a602080d6814b026c29f40958a7e21d404d86c280f30d642e385d080df15b4459857e80a3014404c84b3014a1074052816500f2014403d808900de1d1439a806302f6026c29389031212069c387873f07ba109c3a1845b08c20ad41c483f506e60e6404582ff0042096428e8223125501be052816500f2014426c80e9012a240c48481a707ba04ac38887270e560ad403782fb05fe0534392412b897e02540b281a707ba240c484822f0256048c37c82b500de0bec17f86f3029b005c075412b8dea10cc0a18810812b059403d80f10136120429485250a76241c031836d084e116c22e81a705a20fd420383dd0a7e0ad4037842305f60252078c165121103a602880a500f213640b2807b070a16742e6806302f60db415a840500de116c22e82fb05a20fd42038423012b0254043801501d101e603c84b28007000c1564079814a01440788097083a0594158807b029a01e42e587410eb61e94062890300a6018c0bd836d0f2a1ca413588b30f4618143cf81231172161c22d846105a20dcc0ed4079829a0594158807b117a09b409580c5120606740ba81870e8a1cd4387806300f2181439f828511721b7422d846110e20b441b9804f03b7021c0458015102901e63a280790e85061e45e82b100a60ddc1aa81670ebe1d5413282df0eba181420c414d829a054e04d853c829b22f43f083770273026c294412b8b320ddc2ce40f1814a0144095841d09b201ec04d814d097a135425f8481120e0ae41c6866702ca051c41580f1018a244417b881110921f0421940f180c614ec292842708ba11842038373027203c4045414d89b2120425e8907013601ec0a687a30eb61ca429e82b500c60db4202845b08ba118416883f5080e0dcc211871f011602542c38021010e0054318414d920e0e8c26b40c983ca03220a2c09b0a8104ae052805100f6173c2cc85cb10ce04ac2e6841d0c0a17242e585990b3a05142408590828b051c0bd806306d2109c091845d08c21614208837310e6022c2db80210056076c11385bc8257059437183a280b7016c438412386da109c204871e814b222c0284095824604ac09b407986a20994240817b0e190116003804480a30f5c04a84c9014a1a3c3808745030e05c439a807900a201ac4278879029a1d0203cc73507ba1d040a68171030601e446b8844814b0f5c04a84c9064a19dc0b886e502e21a740a2884f0d8a05c41ee83df0d821afc34e8145014a14440ce82790d3a0db40c0868102a6109c335845d08220fb41bf86a905ae242a192c09502b21322028c06b00a109f621a8086812b132404a868f0dfa059438040958992025413e81f588f61b0a04ac49f07ae132404a81f50ced098622e8407058907d6362841d07120ad434e814502ca213c41583e10d7e12040ce86810622109c425845b07ea20441cc80f106561f3c0fa8846812b122423d80a50a3e01a43818145030600b404a869f0dfe0c943828260893f0f5c264849f0d861b1445286c0893f127c23d827c893f1224452847b0e0d122623d870a80a3025c02e80510fb111ee0b286fc88f30f743d7445182121fda1c2c5ad0b3216241ee8171082e0e120c3c18702e20672226c1710df908d60a7823488470ad4166441d82ca1b921ebc4c908f621d425043a386a609921c2c639012d099615a826486ef051c11a42a38e4a06b4391428586d222e4211893084b31c3c015873c84930b9422c40198032035a08dc2b7023508e6136835107ad08d615880531109064e0c986bc83df0f2c20e41dd84da0e8a00cc0410031074e1e381ee83270ddc346416b84ee0de20aec0a70ba101c6142835f00aa08d4124807104b205aa013c315004d) (ReplayFast.packedGroup 6 0xd4c20782b70b7506fe2e0819f0b7d06b62ca8593033f09cc1ec40798556025c13780790691066e1a9803c817306f4239401f814e06fc0cf81bf0b5e06b42da81bd0b2e0aac2c781db0336166c213845b08c20fd421880b904f6099c13985b1003e16cc15c835b081d007e0b082cd003e0d3446f41db837e107a0e8c21905be22220dfc47b08e1035606a84d0837b029c3848476817309ec05c41bb85320a820d6c5af078e16d20cdc2ab0b5e163c2cd85b50b5606641b6831102f209a40cd4035806a06620cfc02d0031066e230879d0862086405c4079847601e20cbc3c7051d062e19f80508267066c4154059867e0162098c33f026504be19f8130823f0cfc073411b867e0f6a087c33f025d009e0bc8026820b05e41424103879a0cd2080c273050900061dd800081f70bdc05840f984d209d42ad40f78eea0f143b940b9889202e2066c08d019903d632781530d8103ce04d869c81df04e434e40ed841e177a074c0e9013a028c27f40e98bda02a428c40e18792175c05184e881bb1a7406dc0990b39034e06988eb0bcd034e04e87b48173169c05c85a4819f17142ac40cd8bd6028c27e40cb923e1272060c02108a102e605482cb09c2082c43785a8816f23d405580a709c902d605080a70bcd02ce05986db0ac502ce05387588033006408f84ee811f08dc157829480930d341a88048811b02743a44057813a1fa2024c11b012d010e054850680830dac1bb403f80a61d3a00fc3bf003d00ee349803b0d2900f61de826480770ef411c40378c4e00dc32d40398bb2051c2ed4037828e18d201ac3f10f15007e17f81da803705ec0a38608802705f4304400f91e61c72006c2b301ee00163b483c50ecd0006002800d001e0c5c18c8013000200da009c00d093e003c19c80cd000a0c64000831706760ca407780130a361b6436b820d10621f4442c803d1035004e24f800f01e60032000c005001a003c18c849f06720004009867b0082033407781a70da9004e0008005001a003c18b8319093e0cec19c80cb00261b5400d84b5060a17d2009c19f00090006002800d001e0c6424f833b0672069c33d801f0082002425a80ef00760ca418280130001007e19c80dc80271c544968718800320c43e888590002206a007c00f034e0302007c00f034e023401a8013093e00140d3800f076a0dbc00683e5050200e4191801f011e225c05b84ac803f007c0778523065500e600281a70026065c2844013802600d60d3800f019a12b200fc0ef0da9004e24f8005034e003c00f83b50716003401a803f00820404009803903c500fe0d380ef0972003c0d38005032e043c05c81f10aa900d602180350172065c087403981a60e8201ac1bb07c9007e24f84d9093e0394185400f834e030427384d3034e19ec00f800f007200d406d8041073100e6006800f064619ec0d3801f007203a407740398b861c6c44f88a911ca1c6438a87130e2e1d8c42b400f801e0034002801f034e065c1da81010072012200fc49f0cf607840d38005001a007c11988c7063a00fa00fc67b0086035a00dc0ed1061004e1f2832303ee0702007c0d905de035a002c00501b2003a002c1a70cf6006c00780d7000a010c00f80cf090a127c006800f096a0c1c17681b111ca0c8400d831f006202cc265805900ae004c19883df0975006e0d3801a803b007414d401b8cf6033c242849f096a0c1c00d40198032038200fc0cf05e9004e40587cd0fce208407a8012801f069c00f80cf001a127c1c28485019a0c8418f867b0062003a00fc0cf003e069c1c24035806a0cc41968832803f007c066403590620cbc42c401f803e033c24f800d07ca0c7c11381a7070a132c07c80b4803f069c0678385019a127c00680cf063e0f940ab8035070a02e40df80b5003e03e6198832a819f069c06740f7886606b40de82b281e70ce406c40d58782133a067c49f001a0ce406c849f001a0ce40668435019d023617880cd07ed00e60028554806b14bc296401f8eda08543be401d89560f1c1d94019815612da006c3450cf6003400c801f034e007200fc2e907da0d1a00cc1a7001a19ec1a28019003b03a41364019801a006406184b48033006426484cd0796133a00cc67b093e0c0c00f400d834e0c0400c83d1001a030200cc00d060219ec24f801d0032134c0ef81e1006a03bc079818d007100d624f84d903a10076006830104ba0b1c33d849f04da03ec1db838b0872097c26981e703f2023401a400d834e003200cc18b02050036180834500320ba41c380db003a00fc0068225006d00fe07784b8803b04141dc800d044a00d200cc49f00320c142584019803219ec1a2849f003a17741ac80ef11d203dc06d80d5068600fc07c4019868a127c33d810501ae23a418280188603069c2698301090a139e24f84d9860e12d2269c01b0cf50c060d38345060216342b84301860219ea255c547079a0eca1a2c1a7068902de3d587a9016e1eb21d9c5410a760efc29f434589560d141d9838507a20fda1a2c67b095609b405c80410182033424f82f107a2003a136c0ef020a0d12007c0cd0172003c05a832b04da12c4198852f042a0c1c3b644ab895a12ac05c84d3097203bc020878689a712ac25c80f7020e119a07bc80b104203dc41a44ab895612b2180c49f06020076181801c816b20c405a881a8957)))) (q (q (ReplayFast.packedGroup 6 0x66202ec34d091d012e02682730142012a026c6530c5e157432882790035012e2b285530036158a01dc8bd0af21a7434086c50d7e01840bc842708ba104420388d110bd002604c807b0b9617242ce85cf0b7216442d188b900c6026c103845d09c616f4208837d049a21cc13382d70b6e002444d402d805a00c60b08000805f083c444401f8d121ab44928668802b035c2c040078152001a006c3ad085e0c4433f4007813a037c04e8015001a181400380050fca024a00ac00d000e24240b284b4801b001c2ea8007000a00341d383e9013a020406a83cb0d8d00360038005013a00bc36883c70d91001e04e800d012e09a400282ab000e00c43028193003e0134033803b00a622cc0b083f304820a4c2108861031e0fac221842b08a6021c1658395002a080417d81d9119e2474025805d008201cc48a866480bb1b3c358811903d100ee0028605003e019c026868700761f9434a403b800a1a4415583a7017604440ba814b033a198c0af8871009e00ea00fc60504d2001415580ad02fe01740298241003e2184491844308560674165815f0402053403786d10d5a061c48a8015123a19c2037c2ab04d2014c120886108860014459836906f6059c0a782d7124219ba02ec005083a19ca018c007001a025c00282ab0062013402e805300de04d407b83550082111420c86a5041608641b4869b00e601dc0b3406f812e0174029800d000e00c413480050556064c1208861088620e433c88630ce9019e05c86cc80bb00340028498809b0014053807d0f6100c60bf89050062248c20e8007001a025c13480050556064c026805304822184215805d116604f433e405d8d9209ec355404d800a19ca018c00702c600c2022c005100100c6006805d012e00141b380a70ada15fc3eb81650ad1001e006809704d200141f4800707c218142c680bd0cc619c4459866e800f24041f4800d012e0014026801f0952001415580670d261b24351805306da001c342890302be00c4148829304861ae414f86ab04f6227421486b3080222ac49c4031800a0aac02286b900620a7c355827b113a10ac35982d1044609f2022c0050556065c1058021073610a4215841308020b440e980870d560054022400786da09a41888179084e1e7422d82010416086443086b90d5608fc00381b703560702033c269000a22cc24c404d87d2003404b8067003f09a400280a700de07ea00cc14b015e0132006c019001a181400f4117840208a43ce83150d7102ee1a880ba81ef001425240198032027406fc00508c903561e783cd010204d4367401981aa003404e80050032129c09a84a881ab003400280d5078a0f1c1b240d5813a00341b88097000a0aac02c849b0946129406a822f09250356134893101aa110a06bc57b0ade109c2b5401987221d4a006c11507d200140068019013a144c1e385188033003404b809d07d20cfc13480050a26146400c851706ba0f7422581bb03420aec283850d089210a42008427072e140a00cc3e9000a146428982690032050406b830f0a05035e002850706da0e24155831102f2109c3ce88d908be082c109850b07fe143c28681570042114428080c18016035a006c09d07d2001400680c1005f0f341e086ca801b025c0028371001a00bc060c4a706ba04ba017c33f12060fa4002802f09520014251826905560304213845b01ab218408d40c1800a125a017c269000a1064352867f07120c44060802f0759030600282ab08c210c4224827b0cea1a6408b8696801b0cfc481800d06e2025c13480050556029c1f4857b0b0215fc2b7856b06da112c188817905761e741098574801b0dc404b826907d2001405380d303f615bc1c4800d061e15aa006c36d014e0014155831102f2109c3ce88d908be082c109857307fe00342ba889f02ae03042b340bb87de020c01e40b98d260104351409383660f2c1eb4081907e1b3203ec56d008215ba03cc3d3034d01ce34480410d2d00fe00580de805f05d41ea4019800a029c26e400f86ae0bf2006c005014e02742bb4005803201940ca800500da1342002c06d00fa0f1406a800501520eec266815b08cd0016054807d074e0064032806d000a003c00c83a701aa01b4002802f001a119a017c01900da0e9c03e800500ca2204297400f9102108a006c093000e01cc03c80b8800b006403683a700fa0f14155818d03aa00fc21180050ef200341298093005e083c010800f01ee21a41018081082900fe0368467003201b406a81ad0252063401784c1098e02ec25d803f0989063603684c301aa01f41dd806d031906b603e83c700da132a06ac07d074e01b406a40bb812612e203ec0a900fa0064032806d1102119a03ec0a9003201b40d6801900da0aac0da838d098a130403e820911c6094c25c8429004202ea0dac06d0032131426084cf041206d40f6825301260e240ba80210b3e12e20d6c02f08cd06361cf84b0824b0c443ce40b98462070a03cc2e7045a0c9c1154075841e2382036c875003101a613f807503720dd4036401f86c604ba00cc01f0032029c054801f0306250426f401f814e11dc00f818d071e0cf200fc0a708ee007c1dd88a2805b04943a6401f814e00b405c801f00d211fc436825b037a004430282ab053a168423a81ad02f206fc18a81cb075e116c43083f500f211f40b082cd069a) (ReplayFast.packedGroup 6 0x10040648612809b11ec01280f1083a038c0128001021a006e31785e50ca6193c310801b009a09dc01f863a821b059407180e90f1a06740ba80390102028c08640398bd200e408c410d89ca056c27d403f85d600fa071c0ff0049025616f816a804b120420e847b0002003c0128187071202542f285e70bb613942eb82a9043e0db40cc817902160c4446c879d08be07bc03b85df049610f42f4800b05da2014322844f01c6178a04ac00f000220e404a81038146122a04ac18702520e2427b84ed09f20254154836d09b623640c484f081ff059443d40fd8272048a06bc0d7024503be04e868280831064020873e81c708842f04025832e0e8c01283c70cbd025627280a109ed023e0a5808d815e109c0bc8105087e1172007c16507d2003a02fc15f0339010e021817902f61a02021c90d0d8900a60ae809d0d9e1a0c05d857c801f21ec1f1400182ca0004006c14d0339000600088750505000620e8001001a0254036808c80030594240805f12120034021800f000201c41f4801d013621d4013c1b5077e1afa000c00102c21cfc1f483bf0255003e021805f001a040c038809703fe040c038887501de2424086819d02ea003c36286bf0d0214442178311015e117c1ff843d004e03fc10b86b700421abc0ab86a905c6095a007c10d056a0b0c03d806303660e241b6842f08b6117422f846101360fd4047840707fe10f41b9852508d614ec007808b062202bc015802901fa04ec17c80e307f60ff40d482ff06660e4c16c834b0391040e1f4812b024604f407bc16111b603da021c05f001a001c038806d1212040c0408042820701b40ce81a7013a02a428185050a26037c0a1810902650036248800d00bd00960cb83cd074500360b2848110ea0fa4484815502ea061c00683c1032d00361c480250282175c2f285e7001a176a012c389031a139427684e909ee13e41b6840505520c4446c845f09e20ffc21e845102060084012815709e50036154821f001a0db422b845d049e09a420382c5012e050c03885d8828304a40a0817700460c44212845f07fe20dc0404185829e18220afc1a502be0eec0c540a5814a1b0a0a0c0e10c25041e0a7890e80bf107402f40df8a2e0584282405f90ea0a0c0b2848110ea06fc0a081b902ca120443a81bf028206f402f81c10a0d017e0b2848110ea06fc0a0805f019a1b0a02fc48110ea06fc0b2819d02ea06140a081bd0356052c446845d080e017c0548681015e041c404405f8296144428180df058a017c30341ab835614620dec5d709ca176c083814b1129050614181a70776054c0a081bc838302a434e4141813602740a041bf82ca0c320dcc5e900ae1b020a9c1c1013a054a0c2c41d10ea06fc0c281b8836f175c2f385db020a17b20c2c1bf012e21d40b2819d02ea06140da81b7050607740a585db000e1a720dfc875107212040b2887b034e0eec14181bf0382001c0a941c189f6028c32741bf837a001c04d81418a8214a429281410a7d06f604980cd014613fc27684e90283052c0a041bb82f604fa019c03302ad06e636080070bd106de36180070bd506d636280070bd906ce003814483631e3c45641ad84ea09e432741ab81521b120d1c7890b9d06863c18560832f194432683bf0ca506360c68324816b02d405082130bc104b604b812d031e001c04f86f6832b23542a84193871a0e9415c81b1086d063e2f885fb0bfe17e41c085f6829b060c03b410d829a14940868726831b042408684e8830f03a43294177814619320b3c43b06fd058e1e18426829b041c084853a829302ec367413f8a4205f4283413d90ea04e40b086dd0e1e1cd405d83bb034504ae095812281930db406441018aa6153c2b0855f02f20402091c00100a1046e39d86c4819304fc1d440bd8d8a0ef436040bb829205e4204842e8173014405c80510192031404d80f6812702f42fd4067813a024a009c3410176004c2f485ed0bae17ac2ec85db04e6019a05dc3b10235004e09e814d0c4e18d432d8619024602ec32b80c50186004a0a6c14d0c2e1834305815b84e6006a0a6c17d028218cc08c861c8283018c1308404827b18dc314865f0c3619741a9827303e6079420d41398b9a05842cc412b8f4e05843a2412982fa05ec30640738a92175c2ed814902f2101c22e888c80df02840378073127610240f9411182221b7208dc6030bfe18042f8811984e61822064c05102321e8c3ae872b0e861e5c45e80c88233058405f87410e1e1ce41c4817d04ee0922009c0130bd217642f585df0bc20afc08c40138026189c31a865b0ec2186432080c981921c7a009c11b071204a4319860d0c3a09cc009412987f20db422e8411080e05dc30b88ad0c1d046e31b86290cba190c324836b0233083c42640bd817a193a088c16100a103de29381610a7d02f62f286130ca202f4329840708ba24ea06fc27301d20334054809d081a141205dc0bb04e603a407080cd0c1205e40be85da81af05843a040d58dee001c2ff40bd8c5e17940f986128177176405184ea813f1b7436f80410bf501de04f8076810f021c2a585d281731a3c0b086c2816f0584400409f91a6219c04f855c810f0b543dd854c8103020409c862e810302743ed407d84e603843c7893080ef02dc09585e480e7167404e855280df164404e854e80cf05e430440618802)) (q (ReplayFast.packedGroup 6 0x8c00e81710dfa00844004055877621dc3a3401d805605c437e802100aa007445a83dd03410076018802b02e21bf4010801d078e034a00ec055005605c437e8021003a105c0d0401d890200ac04b82a5004203e401181710dfa00c40ca805500ae176c2f385e90bae0db40688179062200742f04057814205bc2b04055883a00ac02b803102e21bf4010802300020f9c1b0816d0902015415386a70ab1015e20e802b012e0a9401881710dfa0084011800107ce120402ac0d3078a09cc1b480550bb615242eb8179062205cc05a879c80ab034c1e280a1025205cc03b4031805605c437e8091004300ac01188750042001c123809d09310086000802b0f5e0f740628171033a05d41dd8903083a008c02a80210c4a195431f86330c2e091c138821906da0c4404b82a50f39008602a800100561ebc1ee80c502e206740ba83bb1206107443a802300ae025c15280310bce01840104057848e064c30f805d0c4500c602a800100561ebc1ee80c502e206740ba83bb1206107403080210c7a185420c81b10bf90086139836905ee015c188879d0062086401085f680af183401085ee80ab000401587af07ba03141dd841d026a008c314865d0cb2190c12382bf0432025c152839b059e10ac216834d10c2102c0b680030c91013e0b889028047008c0278005014e0274236404f805605c40008023000e1ebc1ee80c500d9009e04e84a8804700ac23c841d00aa00ac0118561014205642f44023805605c437e805501a6015c0278055005605c401386e300e2054405082590046177a038c55304c6155c0a38022804f015c027805500e209cc1b4802b02e200040ce8481125e05d403b80a10bae009c2f0407784e60da41d38559019e0644153879c80e3015c0278055052e09cc1d38481020202840db4057801e00aa027c02b02e21bf4015804f03f601560158171033a060c02a40238432008a02ac48d000200ac3d783bb07ba0f4c062841d00aa015c030c00100561ebc1ee80c51221015e0008481083a00ac3d783dd018a0f4c1dd817100ae01b4231806080db064c1ce80e680c3044c04b812d00da086413d8937085218cc030861680db18ac31f808f0c1d015e00b830701d5015632c86370bda19743218063057e09cc0a381d110e60a1c15384410c9209540f5864a80570594015405180fe0a52018c419043218aa015c02b006100fe34e8681017619aa019c0b700a100ae000801701c900861b5814b01620744307400f87761eba000c001077600aa000c00102e21aec00081710dfa003c01084a080470da4139888905161162007c4810066008c01080010dc223dc02a80230042003c02b802100020384139821f02e202a401f819d0ba605d40fe85df015622ec2a4403f86220da401f83710bb100fe17087ed029e059a007c0550046008402b80e1004201dc01f810b06d209cc10f8179020a003c420828907560a2c15582a70bbe1d2c16b85d30bc2049c2f1405780ae17a202ac00102e201e4074403f8152176a011c02100461444019c44d0001008e240802280571ebc0004023883a00ac01080010dc205c437e85150a261394281802304e60da418882ab0f3a086410582130a16143c019850c8057015401085410a3201b427f4021800211e400081710dca008404d81028043120400086e100e2000402a808902e21b8403e819d02ea00fc141815301020084234808901d202741398199006a13ca010c08100c614ac0b6834d011a150427b842700f61174230841106e6022c010802b0a72055c04a8536811b0d34044807701d2027424780c109e101f6038803f0112054c040807d029602342a0407189f2027429d40558002013e1e987ae807f13a404e8524806b0bcc23040318612039a013c311054e0076109879c801f087c092400d801a053c0a186a0801b1a1c0a586908017041c3a081430eb50006000814d128100060008875019a02943284001883a003c0b289090902059437e8077000200c4005800f07d200340388189012e00d400e809b004d00d602a803501e6010c217845f087a026c34086bf0d520c44085821d021a0cda01ac2b500aa14ec28885250a6e1094135845b10c205a2018c00b001a003c0b283e90246058425e400b801e0034003800b06be111a005c00f02ca242400783e902ca003400580310e6d008e0dd850302f204fa005c00d000a001c00783e902ca0ad40008077013a02a40748481033a1224289850701be0e240ba803506da0bfc46c850d0a16002c17681af0389003e011870900ee00fc0ba8023001e00340268049009d01560a286c4809f043c027809700aa0fbc07a4055828a06d2026c00700930154087403f87aa008a012c0990345008e20e8165001e00340d3819d0776060c01180f700a1008e0b2819d0306003c00686d3013a02a40748057033e141a006c025009a0cfc484841d0046013419f800c8047038c1a0804d004a21d401f85e509ee194c327862f080a0e24031817b08b611841fa837307aa0604309802301160a34024834d06a204c402a809680930e4c17d811e807f000401f887505520f540ba80e90712012405185e90bbe09cc1b4821a80930e2415484e509da13ec29584f1080a09cc22e84570822083c279804906f2043616b80d88193193c1a98389028e21d40c1855d035a217c304844102f2) (q (ReplayFast.packedGroup 6 0x12fc26a82c108ba104420384af115a1aa40f98722801f11ec004833f0002000c43d86c50ebe1cb43d285cf018a08bc47f879903621bea005c41d08f6002419f80031212001c32785e50c5e002419f80010006181443d8653068205ec217845d0822002c31d88ad0bf60034117855c801b04340e7400b80120cfc000800310f6001c30284810706024a003c47b00120cfc001890900120cfc001860510f6002c004833f000621ec0038605083a1204059800100061814004833f033a05d400380c5045e004c00682ab013a19bc36686d10d461a1435586b3029602bc13987610021003630085eb0cb618d430c81b10c81001e20e80068017019c1a04007800600240058481067e000443d82a9033a23fc0ba81fb0712003404e80070706030c05387b10ae615d42d082730625001e00580030c0a0024240833f10f623fc0ce817503f6003404e80070226003c35080290cd9003e1c482a9057a09cc1b4888d014e021c22d845d0ade15ac2378411080e052c44980af083622b416282db05ba0d341a7857304a2006412284030aea0b4c40881cd00a100361c482a900120cfc00180010f6209cc1b4800d08ae021c0618383001e028407685e0801f011c2ac400d80de01ca005c009067e0004001887b061e08bc0078013009a0e24004800107aa05d419f88ff018a0aa4006836d085e1184218800b04e6115c00a8049012d0056217845d0822116c4308351018e08f420d81d680270cfc061400f8002002419f88ff018a009c30185ed0c6e197430d81b10c85002600784bd0012003c001860509ad002623d801500061814007816510f6005c0098009114a035a004c0030c0a003c0b2887b0012107400d40178256194a009c013001e157400780030c0a059443d80fc801f003c0098045001e004c2a880a108f61762007c013000618140b286fd016605940018909001d00560788002801f004c0078165000621ec37e81fb0dc61ec40b0819a801f059437e800310f6004c00785490bda17a413a81510dc61822007c41d02ca000c43d86050dfa003c009c001045e0022006c6330c5618b413982bf0625002e31f80750c8d002600180f109020024006800b0026000c30285cd013207d2009c00b037e003400480130306017a009c033004a02f2005c00d0006181426b800d037e002402f817f001a06fc004805f030600340df8009000618140b288ff0222002c05c400d883a000c3028009000a0034059800d00061814004816510f6001404e802d00261fe42be8683029219b2009c003013a059443d8005100209cc0028583081a1eda006c001000618140048165000a03140ce88ff001a115400180010c0a059406180050026027434940138002000c302816510f61d8413981750556001404e86a30da219bc35986ab0d0a051c0578011841e045c409400d8012059400280110ff203bc090800502c202742c3800d0cc1004600080090006059443d819d02ea23fc06280c3000a0044009809d001a198a009c273000a02fc04e8389003e0924331401184e605d4155800502c20d4c04e803d003e1a9433886b505ca050c1b5802e8013120400480030c0a19442fd86210c9e184c0a78011015a194c009860902fa11ec2f240138c9e000413c82770aba031431d40118012188400186050c5e004407f80928023000c30286510fe2194c1a080c8801310740df800902ca1bf40018605033a05d400983e702ca1bf40018605001f012c3d8400982ca1b940078001033a05d4001887b018a1814004809704fe004c164801100ca01a40e340138bd6176401c85ec80131b940ce81830011003e044800310f618140098037001e17fc2f885f302b6180a007c00f0c3a053c319400984d200040ce81750006069c1dd887b01860314302818f002600dc004800f0c3a0614319400f8286052c31240098c52050c31b4003805611e4015800f083a0024001802b06c204ba001c00300b20022001c02b001200540b88001048e0314481806105ee000c06a879f0eb61e543948109015e0b8c4064003801201840158171000206740ba801d048e025c48180c50dfa04d400a88bd040a008400186bf0e4e1e4c20c81b10de9000e17b87c1002e000c388814b0db1000e3e088b908b61174430841108160de41a6816d00461bcc00186f08047023c18d875504221d5a00bc2b106fe21242208443010a020c20088610f8e22e411f801705450086000802b02e2240c0628135002a1e843af872d00c203ec37d40098056003c20e8021005605c437e87b1003a00540158171026a048c37e802100121a3c2bc804f02a200ea004c01d002a00ac010813502e21bf40918801002a00ac09a81710dfa0074000804f01b622f40318147008602642e485cf0b22058c047845d0b0a10442038873026e16dc08e892f0011008601580010f5e0f4c062801d002a05c44818023012e0ac401087410f3e1ca43ad87950f4a014c213826b08b6218412082ad069a05b43cd40218042008e000802b02e2031403687ae8043007400a80970082007404b8015005600043d783d3117a05c448180c500b60bdc04f87c1001608d441681090e1d00762458015805605c437e801d000e105c01087b1083a120402b801d000e00ac1b0816d004604d420b8055006209cc0b886fd0042027405380150aea00d42bd40578056) (ReplayFast.packedGroup 3 0x10006001c0028486800f000406580038992000600084b30006120c00284948007027424140018006002408a8481083a002c00380030c0a002419f847b0d8623fc00380030c0a002c32888ed0002000c302800700161d7439587a3018a08bc3cb81b10df1002e20e8009067e000c4848481001e01ac23d8009067e000c43d800b000e067447f817502361ec41c4806b0582117420880dd0132003401f400f88f6002419f8001000621ec003800f071200442bc859d0346172c2c885a107f21174208840703e6021c1c180d90b6e0b5c13b8379069a04ba008c38908f6002419f8001018a08bc0ce88ff02ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13972 : (runProg 6 (evenMask 217) (s13972,get4 s13972 0) p13972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h81 h88 h92 h93 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u80 := (R u16 Z777 16)
  have u17 := (R u81 Z830 81)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s13972 := ⟨⟨⟨⟨⟨⟨(R u1 Z100 1),(R Z7459 u82 82),(R u1 Z100 1),(R u1 Z100 1)⟩,Z2049,Z3545,(R Z5086 u78 78)⟩,⟨(R u16 Z682 16),(R u107 Z2276 107),(R u81 (R Z4126 u78 78) 81),(R Z5230 u112 112)⟩,⟨Z1194,Z2774,Z4768,(R (R Z5438 u22 22) u112 112)⟩,⟨(R u93 Z1600 93),Z3078,Z4936,(R (R Z5781 u32 32) u112 112)⟩⟩,⟨⟨⟨Z300,(R (R Z7569 u85 85) u88 88),Z300,Z300⟩,Z2076,Z3715,(R (R Z5122 u78 78) u112 112)⟩,⟨(R u16 Z784 16),(R u109 Z2327 109),(R (R u81 Z4234 81) u112 112),Z5255⟩,⟨Z1316,(R (R Z2835 u115 115) u117 117),Z4814,(R Z5550 u32 32)⟩,⟨(R (R Z1674 u80 80) u92 92),Z3207,Z4999,(R Z5865 u112 112)⟩⟩,⟨⟨⟨Z380,(R Z7704 u89 89),Z380,Z380⟩,Z2178,Z3858,(R Z5163 u78 78)⟩,⟨Z997,(R u45 (R u43 Z2394 43) 45),(R u81 (R Z4554 u32 32) 81),(R Z5304 u112 112)⟩,⟨(R (R Z1411 u83 83) u92 92),Z2877,(R Z4897 u112 112),(R Z5644 u112 112)⟩,⟨Z1885,Z3267,Z5040,(R Z6843 u92 92)⟩⟩,⟨⟨(R u43 Z522 43),(R u107 Z2239 107),Z3885,Z5194⟩,⟨(R (R Z1065 u17 17) u22 22),Z2646,(R Z4741 u32 32),Z5362⟩,⟨Z1538,Z2991,(R Z4918 u78 78),Z5707⟩,⟨Z1985,Z3308,(R Z5065 u78 78),(R (R Z7406 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R (R Z7502 u83 83) u88 88) u92 92),Z186,Z186⟩,Z2054,Z3579,(R (R Z5101 u22 22) u78 78)⟩,⟨Z724,(R u45 Z2299 45),(R u81 (R Z4166 u78 78) 81),Z5238⟩,⟨Z1208,(R (R Z2781 u114 114) u117 117),(R Z4774 u32 32),(R (R Z5501 u22 22) u112 112)⟩,⟨Z1605,(R u45 Z3108 45),(R (R Z4961 u22 22) u112 112),(R Z5785 u32 32)⟩⟩,⟨⟨⟨Z314,(R (R Z7634 u88 88) u89 89),Z314,Z314⟩,Z2085,Z3758,(R Z5126 u78 78)⟩,⟨(R u16 Z792 16),(R u45 Z2332 45),(R u81 Z4250 81),(R Z5280 u112 112)⟩,⟨Z1322,Z2840,(R Z4844 u112 112),(R Z5578 u112 112)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z3232,(R Z5014 u32 32),(R Z6314 u82 82)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u88 88),(R Z7736 u92 92),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z2205,Z3863,(R Z5171 u78 78)⟩,⟨Z1002,(R u109 (R u107 Z2421 107) 109),(R (R u81 (R Z4570 u32 32) 81) u112 112),Z5308⟩,⟨Z1421,(R Z2892 u88 88),(R Z4904 u78 78),Z5648⟩,⟨Z1889,Z3275,(R Z5047 u112 112),(R Z7086 u83 83)⟩⟩,⟨⟨(R u107 Z557 107),(R u43 Z2243 43),(R (R u81 Z4030 81) u112 112),Z5199⟩,⟨(R (R Z1145 u85 85) u88 88),Z2672,(R Z4754 u78 78),(R Z5378 u32 32)⟩,⟨(R u93 Z1550 93),(R u43 Z3005 43),(R Z4922 u22 22),(R Z5760 u32 32)⟩,⟨Z1992,Z3452,(R Z5070 u78 78),(R (R Z7429 u82 82) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z7522 u83 83) u92 92),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z2061,Z3672,(R Z5108 u78 78)⟩,⟨(R Z772 u80 80),(R u45 Z2310 45),(R u81 (R Z4182 u78 78) 81),Z5244⟩,⟨(R (R Z1279 u17 17) u29 29),Z2796,(R Z4779 u112 112),(R Z5527 u112 112)⟩,⟨(R u93 Z1611 93),Z3158,(R Z4974 u112 112),(R Z5802 u112 112)⟩⟩,⟨⟨⟨Z336,(R Z7654 u88 88),Z336,Z336⟩,Z2094,Z3762,(R Z5134 u78 78)⟩,⟨(R Z959 u17 17),(R u45 Z2336 45),(R u81 (R (R Z4330 u22 22) u32 32) 81),Z5289⟩,⟨(R (R (R Z1355 u82 82) u89 89) u92 92),Z2860,(R Z4865 u32 32),Z5582⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),Z3246,(R Z5018 u32 32),(R (R Z6781 u82 82) u88 88)⟩⟩,⟨⟨⟨Z472,(R Z7745 u92 92),Z472,Z472⟩,(R u43 Z2218 43),Z3875,(R (R Z5185 u78 78) u112 112)⟩,⟨Z1007,(R u49 Z2495 49),(R u81 (R Z4586 u32 32) 81),Z5312⟩,⟨Z1429,Z2958,(R Z4908 u78 78),Z5652⟩,⟨(R u109 Z1918 109),Z3291,Z5054,Z7139⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R u43 Z2247 43),(R u81 (R Z4062 u22 22) 81),Z5207⟩,⟨Z1154,(R (R Z2676 u114 114) u115 115),(R Z4759 u78 78),(R Z5385 u112 112)⟩,⟨Z1560,(R u107 Z3035 107),(R Z4927 u32 32),(R Z5767 u32 32)⟩,⟨Z2020,Z3488,(R Z5075 u78 78),(R (R Z7442 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),(R Z7531 u83 83),(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,Z2066,Z3707,(R Z5113 u78 78)⟩,⟨(R u16 Z778 16),(R u109 Z2317 109),(R u81 Z4202 81),Z5250⟩,⟨Z1311,Z2822,Z4783,(R (R Z5546 u32 32) u112 112)⟩,⟨Z1623,Z3182,(R Z4986 u112 112),(R Z5810 u112 112)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z7695 u89 89) u92 92),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u109 (R u107 Z2129 107) 109),Z3826,(R (R (R Z5152 u32 32) u78 78) u112 112)⟩,⟨Z992,(R u109 Z2361 109),(R u81 (R Z4382 u32 32) 81),Z5296⟩,⟨Z1385,Z2867,(R Z4884 u112 112),(R Z5620 u112 112)⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),Z3262,(R Z5031 u112 112),(R Z6797 u83 83)⟩⟩,⟨⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z7782,(R (R (R Z507 u66 66) u73 73) u78 78),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,(R u107 Z2229 107),Z3881,(R Z5189 u78 78)⟩,⟨(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92),Z2635,(R (R u81 Z4706 81) u112 112),(R Z5335 u112 112)⟩,⟨(R u93 (R Z1516 u85 85) 93),Z2965,(R Z4913 u78 78),(R Z5698 u112 112)⟩,⟨Z1959,Z3299,(R Z5060 u78 78),Z7264⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R u43 Z2252 43),(R u81 Z4098 81),(R Z5219 u22 22)⟩,⟨Z1163,(R u49 Z2700 49),(R Z4764 u78 78),(R Z5410 u112 112)⟩,⟨Z1590,Z3073,(R Z4932 u112 112),(R Z5776 u32 32)⟩,⟨Z2043,Z3519,(R Z5080 u78 78),(R (R Z7451 u82 82) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R Z7460 u82 82),Z141,Z141⟩,Z2050,Z3561,(R Z5087 u78 78)⟩,⟨(R u16 Z683 16),(R u107 Z2277 107),(R u81 (R (R Z4130 u22 22) u78 78) 81),Z5232⟩,⟨(R (R (R Z1196 u83 83) u85 85) u88 88),Z2775,Z4770,(R (R Z5449 u22 22) u112 112)⟩,⟨(R u93 Z1601 93),Z3099,Z4940,(R (R Z5782 u32 32) u112 112)⟩⟩,⟨⟨⟨Z308,(R Z7597 u85 85),Z308,Z308⟩,Z2079,Z3716,(R Z5123 u78 78)⟩,⟨(R u16 Z786 16),(R u109 Z2328 109),(R u81 Z4238 81),Z5256⟩,⟨Z1317,(R (R Z2836 u115 115) u117 117),(R Z4816 u32 32),(R Z5554 u112 112)⟩,⟨(R (R Z1675 u80 80) u88 88),Z3208,Z5001,(R Z5866 u112 112)⟩⟩,⟨⟨⟨Z392,(R Z7732 u89 89),Z392,Z392⟩,Z2201,Z3859,(R Z5164 u78 78)⟩,⟨Z998,(R u45 (R u43 Z2395 43) 45),(R u81 (R Z4558 u32 32) 81),(R Z5305 u112 112)⟩,⟨Z1415,Z2878,Z4899,(R Z5645 u112 112)⟩,⟨Z1886,Z3269,(R Z5042 u112 112),Z6851⟩⟩,⟨⟨(R u43 Z531 43),(R u107 Z2240 107),Z3886,Z5195⟩,⟨(R (R (R Z1067 u17 17) u22 22) u29 29),Z2647,(R Z4746 u112 112),(R Z5374 u32 32)⟩,⟨(R u93 Z1546 93),(R (R Z2993 u114 114) u121 121),(R Z4919 u78 78),(R Z5753 u32 32)⟩,⟨Z1986,(R Z3311 u112 112),(R Z5066 u78 78),(R (R Z7410 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z7503 u83 83) u88 88),Z187,Z187⟩,Z2057,Z3620,(R Z5102 u78 78)⟩,⟨Z750,(R u45 Z2300 45),(R (R u81 (R Z4170 u78 78) 81) u112 112),Z5239⟩,⟨Z1211,(R (R Z2783 u114 114) u117 117),Z4775,(R (R Z5502 u22 22) u112 112)⟩,⟨Z1607,(R u109 Z3134 109),(R Z4964 u22 22),(R Z5786 u32 32)⟩⟩,⟨⟨⟨Z320,(R (R Z7643 u88 88) u92 92),Z320,Z320⟩,Z2087,Z3759,(R Z5129 u78 78)⟩,⟨(R u16 Z795 16),(R u45 Z2333 45),(R u81 Z4262 81),Z5283⟩,⟨Z1323,Z2856,Z4848,(R Z5579 u112 112)⟩,⟨Z1731,Z3234,(R Z5015 u32 32),(R Z6366 u83 83)⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u88 88),(R Z7738 u92 92),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u43 Z2212 43),Z3866,(R Z5177 u78 78)⟩,⟨Z1003,Z2456,(R u81 (R Z4574 u32 32) 81),Z5309⟩,⟨Z1422,(R u49 Z2902 49),(R Z4905 u78 78),Z5649⟩,⟨(R u45 Z1892 45),Z3276,(R Z5048 u112 112),(R Z7098 u85 85)⟩⟩,⟨⟨Z565,(R u43 Z2244 43),(R Z4031 u112 112),(R Z5203 u112 112)⟩,⟨(R (R Z1147 u82 82) u88 88),Z2673,(R Z4755 u78 78),(R Z5379 u32 32)⟩,⟨(R u93 Z1552 93),(R u43 Z3009 43),Z4923,(R (R Z5763 u32 32) u112 112)⟩,⟨Z1993,Z3458,(R Z5071 u78 78),(R (R Z7433 u82 82) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R (R Z7525 u83 83) u92 92),(R u1 Z206 1),(R u1 Z206 1)⟩,Z2063,Z3680,(R (R Z5110 u78 78) u112 112)⟩,⟨(R Z773 u80 80),(R u45 Z2311 45),(R u81 Z4190 81),Z5245⟩,⟨Z1307,Z2797,Z4780,(R Z5542 u32 32)⟩,⟨(R u93 Z1612 93),Z3179,Z4976,(R Z5807 u112 112)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7655 u88 88),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R Z2099 u112 112),Z3763,(R Z5135 u78 78)⟩,⟨Z989,(R u45 Z2337 45),(R (R u81 (R Z4350 u22 22) 81) u112 112),Z5290⟩,⟨(R (R Z1359 u82 82) u92 92),Z2862,(R Z4866 u32 32),Z5584⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),Z3258,(R Z5019 u32 32),(R Z6784 u82 82)⟩⟩,⟨⟨⟨Z478,(R Z7768 u92 92),Z478,Z478⟩,(R u43 Z2222 43),Z3876,(R (R Z5186 u78 78) u112 112)⟩,⟨Z1008,(R u49 (R Z2505 u17 17) 49),(R (R u81 Z4674 81) u112 112),Z5328⟩,⟨Z1433,Z2959,(R Z4909 u78 78),(R Z5668 u32 32)⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),Z3294,(R Z5057 u78 78),(R Z7229 u88 88)⟩⟩,⟨⟨(R Z613 u80 80),(R u43 Z2248 43),(R u81 Z4070 81),(R Z5209 u22 22)⟩,⟨Z1159,(R (R Z2677 u114 114) u115 115),(R Z4760 u78 78),(R Z5392 u112 112)⟩,⟨Z1563,(R u107 Z3044 107),Z4928,(R Z5771 u32 32)⟩,⟨Z2021,Z3498,(R Z5076 u78 78),(R (R Z7443 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R Z7533 u83 83),(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z2067,Z3708,(R Z5114 u78 78)⟩,⟨(R u16 Z779 16),(R u109 Z2323 109),(R u81 Z4206 81),Z5251⟩,⟨Z1312,Z2823,Z4785,(R Z5547 u32 32)⟩,⟨Z1655,Z3184,(R Z4992 u32 32),(R Z5829 u112 112)⟩⟩,⟨⟨⟨Z353,(R (R Z7696 u89 89) u92 92),Z353,Z353⟩,Z2155,Z3828,(R (R Z5160 u78 78) u112 112)⟩,⟨Z993,(R u109 Z2363 109),(R u81 (R Z4430 u32 32) 81),Z5300⟩,⟨Z1386,Z2869,(R Z4894 u112 112),(R Z5627 u112 112)⟩,⟨Z1863,Z3264,Z5033,(R Z6801 u83 83)⟩⟩,⟨⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z7784,(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,(R u107 Z2230 107),Z3882,(R Z5190 u78 78)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u88 88),Z2637,(R Z4733 u78 78),Z5339⟩,⟨(R u93 (R (R Z1517 u85 85) u89 89) 93),Z2984,(R Z4915 u78 78),(R Z5699 u112 112)⟩,⟨Z1965,Z3301,(R Z5061 u78 78),(R (R (R Z7399 u82 82) u83 83) u88 88)⟩⟩,⟨⟨(R u45 Z622 45),(R u107 Z2270 107),(R (R u81 Z4102 81) u112 112),(R Z5220 u22 22)⟩,⟨Z1166,Z2734,(R Z4765 u78 78),(R Z5411 u112 112)⟩,⟨Z1591,Z3074,Z4933,(R Z5778 u32 32)⟩,⟨Z2044,Z3521,(R (R Z5083 u78 78) u112 112),(R (R Z7452 u82 82) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z184,(R Z7488 u82 82),Z184,Z184⟩,Z2051,Z3572,(R (R (R Z5097 u22 22) u78 78) u112 112)⟩,⟨(R u16 Z685 16),(R u107 Z2278 107),(R u81 (R Z4138 u78 78) 81),Z5233⟩,⟨(R (R (R Z1197 u83 83) u85 85) u88 88),Z2776,Z4771,(R Z5490 u22 22)⟩,⟨(R u93 Z1602 93),(R Z3102 u92 92),(R Z4947 u112 112),(R Z5783 u32 32)⟩⟩,⟨⟨⟨Z309,(R Z7599 u85 85),Z309,Z309⟩,Z2081,Z3735,(R Z5124 u78 78)⟩,⟨(R u16 Z788 16),(R u45 Z2330 45),(R u81 Z4242 81),Z5257⟩,⟨Z1318,(R Z2838 u115 115),(R Z4821 u112 112),(R Z5561 u112 112)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z3209,(R Z5012 u32 32),(R Z5867 u112 112)⟩⟩,⟨⟨⟨(R (R Z400 u80 80) u88 88),(R Z7733 u92 92),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z2202,Z3860,(R Z5166 u78 78)⟩,⟨Z999,(R u109 (R u107 Z2419 107) 109),(R u81 (R Z4562 u32 32) 81),(R Z5306 u112 112)⟩,⟨Z1416,Z2887,Z4900,(R Z5646 u112 112)⟩,⟨Z1887,Z3270,Z5044,Z6853⟩⟩,⟨⟨(R u107 Z545 107),(R u107 Z2241 107),(R u81 Z3982 81),Z5196⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z2648,(R Z4751 u78 78),(R Z5375 u32 32)⟩,⟨(R u93 Z1547 93),(R (R Z2994 u114 114) u121 121),(R Z4920 u78 78),(R (R Z5756 u32 32) u112 112)⟩,⟨Z1988,Z3322,(R (R Z5068 u78 78) u112 112),(R (R (R Z7424 u82 82) u88 88) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z7507 u83 83) u88 88),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z2058,Z3654,(R Z5103 u78 78)⟩,⟨Z764,(R u45 Z2301 45),(R u81 (R Z4174 u78 78) 81),Z5241⟩,⟨Z1220,Z2787,Z4776,Z5509⟩,⟨Z1608,(R u109 (R u93 Z3141 93) 109),(R Z4965 u22 22),(R Z5787 u32 32)⟩⟩,⟨⟨⟨Z334,(R (R Z7647 u88 88) u92 92),Z334,Z334⟩,Z2088,Z3760,(R Z5130 u78 78)⟩,⟨(R (R Z905 u17 17) u22 22),(R u45 Z2334 45),(R u81 (R Z4274 u32 32) 81),Z5284⟩,⟨Z1325,Z2857,(R (R Z4863 u32 32) u112 112),(R Z5580 u112 112)⟩,⟨Z1742,Z3235,(R (R Z5016 u32 32) u112 112),(R Z6534 u92 92)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z7739 u92 92),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u43 Z2213 43),Z3868,(R (R Z5183 u78 78) u112 112)⟩,⟨Z1004,(R u49 Z2490 49),(R u81 (R Z4578 u32 32) 81),Z5310⟩,⟨Z1423,Z2946,(R (R Z4906 u22 22) u78 78),Z5650⟩,⟨(R u45 Z1898 45),Z3278,(R Z5049 u112 112),(R Z7109 u88 88)⟩⟩,⟨⟨Z593,(R u43 Z2245 43),(R u81 Z4054 81),Z5205⟩,⟨Z1149,Z2674,(R Z4756 u78 78),(R Z5380 u32 32)⟩,⟨(R u93 Z1554 93),(R u43 Z3018 43),Z4924,(R Z5764 u32 32)⟩,⟨Z1995,Z3464,(R Z5072 u78 78),(R (R (R Z7434 u82 82) u89 89) u92 92)⟩⟩⟩,⟨⟨⟨⟨Z247,(R (R Z7526 u83 83) u92 92),Z247,Z247⟩,Z2064,Z3682,(R Z5111 u78 78)⟩,⟨(R Z774 u80 80),(R u45 Z2312 45),(R u81 (R Z4194 u22 22) 81),Z5246⟩,⟨Z1308,Z2807,Z4781,(R Z5543 u32 32)⟩,⟨(R u93 Z1614 93),Z3180,Z4977,(R Z5808 u112 112)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7657 u88 88),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z2101 u112 112),Z3769,(R Z5136 u78 78)⟩,⟨Z990,(R u45 Z2339 45),(R u81 (R Z4358 u22 22) 81),Z5291⟩,⟨Z1382,Z2864,(R Z4867 u32 32),(R Z5593 u112 112)⟩,⟨(R u43 Z1789 43),Z3260,(R Z5020 u32 32),(R Z6788 u82 82)⟩⟩,⟨⟨⟨Z501,Z7773,Z501,Z501⟩,(R u43 Z2225 43),Z3878,(R Z5187 u78 78)⟩,⟨Z1009,(R u49 Z2579 49),(R (R u81 Z4698 81) u112 112),(R Z5330 u32 32)⟩,⟨(R u93 (R (R Z1513 u85 85) u89 89) 93),Z2962,(R (R Z4911 u32 32) u78 78),(R Z5675 u112 112)⟩,⟨Z1943,Z3295,(R (R Z5058 u22 22) u78 78),Z7259⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R u43 Z2249 43),(R u81 Z4074 81),(R Z5210 u22 22)⟩,⟨Z1160,(R (R Z2678 u114 114) u115 115),(R Z4761 u78 78),(R Z5408 u112 112)⟩,⟨Z1572,(R (R Z3047 u115 115) u121 121),Z4929,(R Z5773 u32 32)⟩,⟨Z2032,Z3500,(R (R Z5078 u32 32) u78 78),(R (R Z7444 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R Z297 u69 69) u78 78),(R Z7534 u83 83),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z2068,Z3710,(R Z5115 u78 78)⟩,⟨(R u16 Z781 16),(R u109 Z2325 109),(R u81 (R Z4214 u32 32) 81),(R Z5253 u112 112)⟩,⟨Z1314,Z2833,(R Z4794 u112 112),(R Z5548 u32 32)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z3195,(R Z4997 u112 112),(R Z5854 u112 112)⟩⟩,⟨⟨⟨(R u16 Z361 16),(R Z7699 u89 89),(R u16 Z361 16),(R u16 Z361 16)⟩,Z2176,Z3829,(R Z5161 u78 78)⟩,⟨Z994,(R u45 (R u43 Z2383 43) 45),(R (R u81 Z4450 81) u112 112),Z5301⟩,⟨(R (R Z1409 u89 89) u92 92),Z2871,(R Z4895 u112 112),(R Z5633 u112 112)⟩,⟨Z1879,Z3265,(R Z5037 u112 112),(R Z6809 u85 85)⟩⟩,⟨⟨⟨(R (R Z511 u66 66) u78 78),Z7796,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,(R u107 Z2233 107),Z3883,(R Z5191 u78 78)⟩,⟨(R (R (R Z1040 u83 83) u88 88) u92 92),Z2643,Z4734,(R Z5347 u112 112)⟩,⟨(R u93 (R (R Z1518 u85 85) u89 89) 93),Z2985,(R (R Z4916 u78 78) u112 112),(R Z5700 u112 112)⟩,⟨Z1975,Z3303,(R (R Z5063 u32 32) u78 78),(R (R (R Z7401 u82 82) u83 83) u92 92)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R u107 Z2271 107),(R u81 Z4114 81),(R Z5221 u22 22)⟩,⟨Z1170,Z2745,(R Z4766 u78 78),Z5414⟩,⟨Z1592,Z3075,Z4934,(R (R Z5779 u32 32) u112 112)⟩,⟨Z2046,Z3524,(R Z5084 u78 78),(R Z7455 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z185,(R (R Z7492 u83 83) u85 85),Z185,Z185⟩,Z2052,Z3575,(R (R Z5100 u22 22) u78 78)⟩,⟨Z696,(R u45 Z2298 45),(R u81 (R (R Z4150 u32 32) u78 78) 81),Z5235⟩,⟨Z1207,Z2780,Z4772,(R (R Z5500 u22 22) u112 112)⟩,⟨Z1604,(R Z3103 u92 92),Z4949,(R Z5784 u32 32)⟩⟩,⟨⟨⟨Z310,(R Z7602 u85 85),Z310,Z310⟩,Z2082,Z3756,(R Z5125 u78 78)⟩,⟨(R u16 Z790 16),(R u45 Z2331 45),(R u81 Z4246 81),(R (R Z5272 u32 32) u112 112)⟩,⟨Z1320,(R (R Z2839 u115 115) u117 117),(R Z4833 u112 112),(R Z5577 u112 112)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z3211,(R Z5013 u32 32),(R Z5868 u112 112)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u88 88),(R Z7735 u92 92),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,Z2204,Z3861,(R Z5169 u78 78)⟩,⟨Z1000,(R u109 (R u107 Z2420 107) 109),(R u81 (R Z4566 u32 32) 81),Z5307⟩,⟨Z1417,(R Z2891 u88 88),Z4903,Z5647⟩,⟨Z1888,Z3272,Z5045,(R Z6996 u92 92)⟩⟩,⟨⟨(R u107 Z548 107),Z2242,(R u81 (R Z4010 u32 32) 81),(R Z5198 u32 32)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z2671,(R Z4752 u78 78),(R (R Z5377 u32 32) u112 112)⟩,⟨(R u93 Z1549 93),(R Z2998 u114 114),Z4921,(R Z5758 u32 32)⟩,⟨Z1989,Z3328,(R Z5069 u78 78),(R (R Z7425 u82 82) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7511 u83 83) u88 88),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z2060,Z3668,(R Z5106 u78 78)⟩,⟨Z767,(R u45 Z2309 45),(R u81 (R Z4178 u78 78) 81),(R Z5242 u112 112)⟩,⟨(R Z1224 u22 22),Z2795,Z4777,(R Z5516 u112 112)⟩,⟨(R u93 Z1610 93),(R u109 (R u93 Z3147 93) 109),(R Z4969 u32 32),(R Z5788 u32 32)⟩⟩,⟨⟨⟨Z335,(R (R Z7651 u88 88) u92 92),Z335,Z335⟩,Z2091,Z3761,(R (R Z5133 u78 78) u112 112)⟩,⟨Z941,(R u45 Z2335 45),(R (R u81 Z4294 81) u112 112),(R Z5287 u112 112)⟩,⟨(R (R (R Z1354 u82 82) u89 89) u92 92),Z2858,(R Z4864 u32 32),Z5581⟩,⟨Z1768,Z3236,(R Z5017 u32 32),(R (R Z6779 u82 82) u83 83)⟩⟩,⟨⟨⟨Z459,(R Z7740 u92 92),Z459,Z459⟩,(R u43 Z2214 43),Z3874,(R (R Z5184 u78 78) u112 112)⟩,⟨Z1005,(R u49 Z2491 49),(R u81 (R Z4582 u32 32) 81),Z5311⟩,⟨Z1428,Z2947,(R Z4907 u78 78),Z5651⟩,⟨Z1913,Z3281,(R Z5050 u112 112),(R Z7128 u92 92)⟩⟩,⟨⟨Z606,(R u43 Z2246 43),Z4055,Z5206⟩,⟨Z1151,(R (R Z2675 u114 114) u115 115),(R (R Z4758 u32 32) u78 78),(R Z5381 u32 32)⟩,⟨Z1558,(R u107 Z3031 107),Z4925,(R Z5765 u32 32)⟩,⟨Z2017,Z3465,(R Z5074 u78 78),(R (R Z7435 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z289,(R (R Z7530 u83 83) u92 92),Z289,Z289⟩,Z2065,Z3684,(R Z5112 u78 78)⟩,⟨(R Z775 u80 80),(R u109 Z2315 109),(R u81 Z4198 81),Z5249⟩,⟨Z1309,Z2821,Z4782,(R Z5545 u32 32)⟩,⟨Z1618,Z3181,(R Z4981 u32 32),(R Z5809 u112 112)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7688 u89 89) u92 92),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u45 (R u43 Z2103 43) 45),Z3774,(R Z5137 u78 78)⟩,⟨Z991,(R u109 Z2360 109),(R u81 (R Z4362 u22 22) 81),(R Z5293 u112 112)⟩,⟨Z1383,Z2865,(R Z4871 u112 112),Z5597⟩,⟨(R u107 Z1815 107),Z3261,(R Z5024 u112 112),(R (R Z6794 u83 83) u88 88)⟩⟩,⟨⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),Z7776,(R (R (R Z506 u66 66) u73 73) u78 78),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,(R u107 Z2228 107),Z3880,(R Z5188 u78 78)⟩,⟨(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92),Z2628,(R (R u81 Z4702 81) u112 112),Z5333⟩,⟨(R u93 (R (R Z1514 u85 85) u89 89) 93),Z2963,(R Z4912 u78 78),(R Z5682 u112 112)⟩,⟨Z1955,Z3297,(R Z5059 u78 78),Z7263⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R u43 Z2250 43),(R u81 (R Z4082 u32 32) 81),(R (R Z5217 u22 22) u112 112)⟩,⟨Z1161,(R Z2680 u114 114),(R (R Z4763 u78 78) u112 112),(R Z5409 u112 112)⟩,⟨Z1589,Z3052,Z4930,(R (R Z5774 u32 32) u112 112)⟩,⟨Z2041,Z3517,(R Z5079 u78 78),(R (R Z7448 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R Z7536 u83 83),(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z2069,Z3713,(R Z5118 u78 78)⟩,⟨(R u16 Z782 16),(R u109 Z2326 109),(R u81 Z4230 81),Z5254⟩,⟨Z1315,(R (R Z2834 u115 115) u117 117),(R (R Z4808 u22 22) u112 112),(R Z5549 u32 32)⟩,⟨(R (R Z1673 u88 88) u92 92),Z3205,Z4998,(R Z5863 u112 112)⟩⟩,⟨⟨⟨Z372,(R Z7703 u89 89),Z372,Z372⟩,Z2177,Z3830,(R Z5162 u78 78)⟩,⟨Z996,(R u45 (R u43 Z2393 43) 45),(R (R u81 Z4494 81) u112 112),(R Z5303 u112 112)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u92 92),Z2874,(R Z4896 u112 112),(R Z5643 u112 112)⟩,⟨Z1882,Z3266,Z5039,(R Z6839 u92 92)⟩⟩,⟨⟨Z512,(R u107 Z2238 107),Z3884,(R Z5192 u78 78)⟩,⟨(R (R (R Z1041 u82 82) u88 88) u92 92),Z2645,(R Z4736 u22 22),(R Z5358 u112 112)⟩,⟨Z1519,Z2988,(R Z4917 u78 78),(R Z5701 u112 112)⟩,⟨Z1979,Z3305,(R Z5064 u78 78),(R (R Z7402 u82 82) u83 83)⟩⟩,⟨⟨(R u16 Z674 16),(R u107 Z2272 107),(R u81 Z4118 81),Z5223⟩,⟨Z1173,Z2748,(R Z4767 u78 78),(R (R Z5426 u22 22) u112 112)⟩,⟨(R u93 Z1599 93),Z3077,Z4935,(R (R Z5780 u32 32) u112 112)⟩,⟨Z2047,Z3540,(R Z5085 u78 78),(R Z7456 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13972 ok13972)
