import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s31170 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 65922747) (lf 3589) (lf 3589)) (node (lf 17055249) (lf 27700019278) (lf 17055249) (lf 17055249)) (node (lf 33738815147) (lf 6345166727175208) (lf 33738815147) (lf 33738815147)) (node (lf 108183) (lf 16385209588774) (lf 108183) (lf 108183))) (node (node (lf 4758336132710927364) (lf 218399) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14105727525) (lf 12801175221264) (lf 14105727525) (lf 14105727525)) (node (lf 13219822918814) (lf 14179599162414) (lf 13219822918814) (lf 13219822918814)) (node (lf 54887) (lf 6273006981097480) (lf 54887) (lf 54887))) (node (node (lf 21378702983) (lf 216393) (lf 21378702983) (lf 21378702983)) (node (lf 5444222897855679502) (lf 13214572118040) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31325522569) (lf 13769698218048) (lf 31325522569) (lf 31325522569)) (node (lf 31333388969) (lf 6626913094231054) (lf 31333388969) (lf 31333388969))) (node (node (lf 24333593221) (lf 213919) (lf 24333593221) (lf 24333593221)) (node (lf 64318131) (lf 26875039772) (lf 64318131) (lf 64318131)) (node (lf 107089) (lf 14311929716744) (lf 107089) (lf 107089)) (node (lf 15195757161) (lf 8175028698899494) (lf 15195757161) (lf 15195757161)))) (node (node (node (lf 99975) (lf 33354305) (lf 99975) (lf 99975)) (node (lf 22051) (lf 5921439209238544) (lf 22051) (lf 22051)) (node (lf 21723960600604) (lf 12529524829224) (lf 21723960600604) (lf 21723960600604)) (node (lf 31765017) (lf 29985120304) (lf 31765017) (lf 31765017))) (node (node (lf 7047339141565572) (lf 204075) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 87595) (lf 19360432144) (lf 87595) (lf 87595)) (node (lf 102083) (lf 7190830224801844) (lf 102083) (lf 102083)) (node (lf 124611) (lf 12937530990600) (lf 124611) (lf 124611))) (node (node (lf 7259959083209862) (lf 218453) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16380782791822) (lf 12390725860380) (lf 16380782791822) (lf 16380782791822)) (node (lf 61710027) (lf 16518477307968) (lf 61710027) (lf 61710027)) (node (lf 62773995) (lf 8174201649253396) (lf 62773995) (lf 62773995))) (node (node (lf 40185479) (lf 26213891100) (lf 40185479) (lf 40185479)) (node (lf 10915272581735462) (lf 32245342236) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 13040390673) (lf 16385202773004) (lf 13040390673) (lf 13040390673)) (node (lf 29676081) (lf 12943168136240) (lf 29676081) (lf 29676081)))) (node (node (node (lf 37032581) (lf 208131) (lf 37032581) (lf 37032581)) (node (lf 60117669) (lf 19352533008) (lf 60117669) (lf 60117669)) (node (lf 8740695583) (lf 14178793856040) (lf 8740695583) (lf 8740695583)) (node (lf 113307) (lf 15972898492476) (lf 113307) (lf 113307))) (node (node (lf 44899979) (lf 219445) (lf 44899979) (lf 44899979)) (node (lf 62225067) (lf 6555171302161432) (lf 62225067) (lf 62225067)) (node (lf 8036632260609156) (lf 16516866695220) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64344805) (lf 8388192490790920) (lf 64344805) (lf 64344805))) (node (node (lf 12853769) (lf 207203) (lf 12853769) (lf 12853769)) (node (lf 7932765715) (lf 22581628956) (lf 7932765715) (lf 7932765715)) (node (lf 27567950477) (lf 27411923020) (lf 27567950477) (lf 27567950477)) (node (lf 63298277) (lf 7331838297147412) (lf 63298277) (lf 63298277))) (node (node (lf 8141339) (lf 26216546344) (lf 8141339) (lf 8141339)) (node (lf 48065177) (lf 11978420542494) (lf 48065177) (lf 48065177)) (node (lf 43603) (lf 15346762271764) (lf 43603) (lf 43603)) (node (lf 64349875) (lf 8175854943239218) (lf 64349875) (lf 64349875)))) (node (node (node (lf 10235399) (lf 202005) (lf 10235399) (lf 10235399)) (node (lf 24607805063) (lf 8455813530144784) (lf 24607805063) (lf 24607805063)) (node (lf 5733016363415919646) (lf 12530323844142) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 24418845) (lf 16385220598864) (lf 24418845) (lf 24418845))) (node (node (lf 53813901) (lf 205117) (lf 53813901) (lf 53813901)) (node (lf 8468586023) (lf 7049264343574552) (lf 8468586023) (lf 8468586023)) (node (lf 14114132549) (lf 13219129229370) (lf 14114132549) (lf 14114132549)) (node (lf 64869095) (lf 15961736372236) (lf 64869095) (lf 64869095))) (node (node (lf 40708755) (lf 205711) (lf 40708755) (lf 40708755)) (node (lf 8201201189) (lf 13218583964700) (lf 8201201189) (lf 8201201189)) (node (lf 6020685853485732934) (lf 32245342304) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6597218146260130862) (lf 6697971986495524) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 16530959) (lf 16516863002164) (lf 16530959) (lf 16530959)) (node (lf 8202774059) (lf 7472302250819614) (lf 8202774059) (lf 8202774059)) (node (lf 7755433910044820) (lf 15352403632164) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16868812368052) (lf 8600954971672636) (lf 16868812368052) (lf 16868812368052))))) (node (node (node (node (lf 9735) (lf 64346813) (lf 9735) (lf 9735)) (node (lf 17054233) (lf 32263430240) (lf 17054233) (lf 17054233)) (node (lf 8809175004832922) (lf 7259960408300584) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 126663) (lf 15349989276714) (lf 126663) (lf 126663))) (node (node (lf 22722974343) (lf 202021) (lf 22722974343) (lf 22722974343)) (node (lf 10421727417093128) (lf 13213492084752) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 17071677) (lf 16516057710638) (lf 17071677) (lf 17071677)) (node (lf 6381115388755739682) (lf 8595175556261896) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27824824975) (lf 216397) (lf 27824824975) (lf 27824824975)) (node (lf 32123999911) (lf 14176638508056) (lf 32123999911) (lf 32123999911)) (node (lf 31329718921) (lf 14044576127040) (lf 31329718921) (lf 31329718921)) (node (lf 32407655081) (lf 8175712672446478) (lf 32407655081) (lf 32407655081))) (node (node (lf 12389946041476) (lf 215423) (lf 12389946041476) (lf 12389946041476)) (node (lf 32930883221) (lf 27411912732) (lf 32930883221) (lf 32930883221)) (node (lf 10892384785) (lf 16385201724424) (lf 10892384785) (lf 10892384785)) (node (lf 29679209) (lf 8175715893671974) (lf 29679209) (lf 29679209)))) (node (node (node (lf 99987) (lf 31777377) (lf 99987) (lf 99987)) (node (lf 87715) (lf 6765864145661968) (lf 87715) (lf 87715)) (node (lf 49641141) (lf 12804402738216) (lf 49641141) (lf 49641141)) (node (lf 29180924056) (lf 32807643184) (lf 29180924056) (lf 29180924056))) (node (node (lf 7048439728771716) (lf 215343) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10492234942923786) (lf 10878086297624) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 13578312261) (lf 13768079740980) (lf 13578312261) (lf 13578312261)) (node (lf 117349) (lf 7330599735944200) (lf 117349) (lf 117349))) (node (node (lf 6581132813) (lf 214359) (lf 6581132813) (lf 6581132813)) (node (lf 15179472401) (lf 14177439071260) (lf 15179472401) (lf 15179472401)) (node (lf 14651005509) (lf 8458294947518536) (lf 14651005509) (lf 14651005509)) (node (lf 62772907) (lf 13076581081108) (lf 62772907) (lf 62772907))) (node (node (lf 48053911) (lf 51167260) (lf 48053911) (lf 48053911)) (node (lf 48064167) (lf 6415121812836382) (lf 48064167) (lf 48064167)) (node (lf 32401366729) (lf 15347297571854) (lf 32401366729) (lf 32401366729)) (node (lf 32409246441) (lf 14318905096240) (lf 32409246441) (lf 32409246441)))) (node (node (node (lf 39131781) (lf 198921) (lf 39131781) (lf 39131781)) (node (lf 60115589) (lf 5921851526102032) (lf 60115589) (lf 60115589)) (node (lf 17062723103) (lf 22581657640) (lf 17062723103) (lf 17062723103)) (node (lf 108235) (lf 16385215355964) (lf 108235) (lf 108235))) (node (node (lf 72205) (lf 214327) (lf 72205) (lf 72205)) (node (lf 62212749) (lf 10878111464472) (lf 62212749) (lf 62212749)) (node (lf 5876288089845695494) (lf 12806283359286) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62245573) (lf 5780426305054732) (lf 62245573) (lf 62245573))) (node (node (lf 19499129481) (lf 202089) (lf 19499129481) (lf 19499129481)) (node (lf 5516420955041973266) (lf 14179586563100) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 31867640517) (lf 14596203128910) (lf 31867640517) (lf 31867640517)) (node (lf 123629) (lf 7329778860313636) (lf 123629) (lf 123629))) (node (node (lf 41760395) (lf 26216561704) (lf 41760395) (lf 41760395)) (node (lf 50686633) (lf 6767790170073118) (lf 50686633) (lf 50686633)) (node (lf 108179) (lf 14525081352212) (lf 108179) (lf 108179)) (node (lf 8813030826419378) (lf 8316593774820412) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 52236935) (lf 213273) (lf 52236935) (lf 52236935)) (node (lf 8104935923207842) (lf 6556269740055568) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25954186911) (lf 12805201753134) (lf 25954186911) (lf 25954186911)) (node (lf 114271) (lf 16386969361516) (lf 114271) (lf 114271))) (node (node (lf 10607664651) (lf 222127) (lf 10607664651) (lf 10607664651)) (node (lf 14914708015) (lf 12389932099608) (lf 14914708015) (lf 14914708015)) (node (lf 5912387943877872708) (lf 13768885047354) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62770887) (lf 6909074999375884) (lf 62770887) (lf 62770887))) (node (node (lf 7400970914441363) (lf 199029) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717393957) (lf 13219120837660) (lf 15717393957) (lf 15717393957)) (node (lf 6020685853350202382) (lf 15343537888264) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32409245359) (lf 8316453114640420) (lf 32409245359) (lf 32409245359))) (node (node (lf 15277104901262) (lf 13426116558906) (lf 15277104901262) (lf 15277104901262)) (node (lf 16525325867) (lf 13765126950942) (lf 16525325867) (lf 16525325867)) (node (lf 45639) (lf 16797525927972) (lf 45639) (lf 45639)) (node (lf 33353271) (lf 8177094309748804) (lf 33353271) (lf 33353271))))) (node (node (node (node (lf 4650039322884967428) (lf 33618507964) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25461277) (lf 42794080) (lf 25461277) (lf 25461277)) (node (lf 8740173365) (lf 11979770584104) (lf 8740173365) (lf 8740173365)) (node (lf 25473621) (lf 16385210637354) (lf 25473621) (lf 25473621))) (node (node (lf 22720877189) (lf 197927) (lf 22720877189) (lf 22720877189)) (node (lf 44387977) (lf 14038132103184) (lf 44387977) (lf 44387977)) (node (lf 17070641) (lf 16516061388846) (lf 17070641) (lf 17070641)) (node (lf 117443) (lf 7329637663262728) (lf 117443) (lf 117443))) (node (node (lf 23529856647) (lf 216399) (lf 23529856647) (lf 23529856647)) (node (lf 25681546895) (lf 16513104920600) (lf 25681546895) (lf 25681546895)) (node (lf 8177644761352328) (lf 14594324080704) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16524007542952) (lf 11289871009812) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 14592728181380) (lf 13422884311056) (lf 14592728181380) (lf 14592728181380)) (node (lf 47532693) (lf 27680349212) (lf 47532693) (lf 47532693)) (node (lf 15192072783) (lf 15346491738124) (lf 15192072783) (lf 15192072783)) (node (lf 15195742769) (lf 8177090283216934) (lf 15195742769) (lf 15195742769)))) (node (node (node (lf 9703941) (lf 199555) (lf 9703941) (lf 9703941)) (node (lf 13566757381) (lf 10464720859152) (lf 13566757381) (lf 13566757381)) (node (lf 99005) (lf 8457466018824232) (lf 99005) (lf 99005)) (node (lf 63051) (lf 16247773780018) (lf 63051) (lf 63051))) (node (node (lf 11279883) (lf 201009) (lf 11279883) (lf 11279883)) (node (lf 49108619) (lf 13214557419544) (lf 49108619) (lf 49108619)) (node (lf 28642218693) (lf 14042965514292) (lf 28642218693) (lf 28642218693)) (node (lf 27576869) (lf 8175711867140104) (lf 27576869) (lf 27576869))) (node (node (lf 10876100105) (lf 212315) (lf 10876100105) (lf 10876100105)) (node (lf 10703754299202600) (lf 21237873692) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 5984586550283113540) (lf 26875052104) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 121453) (lf 8597238751192084) (lf 121453) (lf 121453))) (node (node (lf 9857674860046344) (lf 51179548) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50163351) (lf 8455815409192990) (lf 50163351) (lf 50163351)) (node (lf 28105347729) (lf 15349713500174) (lf 28105347729) (lf 28105347729)) (node (lf 32408983784) (lf 16792815695920) (lf 32408983784) (lf 32408983784)))) (node (node (node (lf 51718789) (lf 199949) (lf 51718789) (lf 51718789)) (node (lf 5298136284355380230) (lf 10877029858320) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8471207455) (lf 6556686083450926) (lf 8471207455) (lf 8471207455)) (node (lf 104091) (lf 15352410447934) (lf 104091) (lf 104091))) (node (node (lf 9431338016052228) (lf 210235) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 31720032396) (lf 11565304664088) (lf 31720032396) (lf 31720032396)) (node (lf 60661447) (lf 14180672904246) (lf 60661447) (lf 60661447)) (node (lf 60132005) (lf 8172963624921100) (lf 60132005) (lf 60132005))) (node (node (lf 19498866824) (lf 200045) (lf 19498866824) (lf 19498866824)) (node (lf 32664021683) (lf 23386938396) (lf 32664021683) (lf 32664021683)) (node (lf 7754883078391948) (lf 16520354783310) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 121549) (lf 12254091698212) (lf 121549) (lf 121549))) (node (node (lf 12803069781130) (lf 23396663342) (lf 12803069781130) (lf 12803069781130)) (node (lf 25817606312) (lf 6767927609027614) (lf 25817606312) (lf 25817606312)) (node (lf 6128983214411523140) (lf 16247765915668) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271059509) (lf 8317006091683900) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 43855495) (lf 211229) (lf 43855495) (lf 43855495)) (node (lf 86569) (lf 11976547785744) (lf 86569) (lf 86569)) (node (lf 25684700847) (lf 13217524908078) (lf 25684700847) (lf 25684700847)) (node (lf 48671) (lf 5850244757067784) (lf 48671) (lf 48671))) (node (node (lf 10611335695) (lf 204101) (lf 10611335695) (lf 10611335695)) (node (lf 14910510631) (lf 12527371054104) (lf 14910510631) (lf 14910510631)) (node (lf 31325523653) (lf 24996003898) (lf 31325523653) (lf 31325523653)) (node (lf 119401) (lf 8386818638116876) (lf 119401) (lf 119401))) (node (node (lf 11416121877) (lf 203659) (lf 11416121877) (lf 11416121877)) (node (lf 15719492117) (lf 24997557276) (lf 15719492117) (lf 15719492117)) (node (lf 32132931215) (lf 15347295998984) (lf 32132931215) (lf 32132931215)) (node (lf 32138698415) (lf 8177090014781476) (lf 32138698415) (lf 32138698415))) (node (node (lf 7824008685366414) (lf 25812582464) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5660817893911712794) (lf 8458839066191902) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 36375) (lf 15348377609254) (lf 36375) (lf 36375)) (lf 31779433)))) (node (node (node (node (lf 83589) (lf 33349183) (lf 83589) (lf 83589)) (node (lf 25461265) (lf 32263437424) (lf 25461265) (lf 25461265)) (node (lf 11122667829094428) (lf 12392085874728) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 25473609) (lf 29979867184) (lf 25473609) (lf 25473609))) (node (node (lf 22722978441) (lf 216361) (lf 22722978441) (lf 22722978441)) (node (lf 61166245) (lf 14587887921168) (lf 61166245) (lf 61166245)) (node (lf 50691773) (lf 12806007059508) (lf 50691773) (lf 50691773)) (node (lf 118467) (lf 7329775102217224) (lf 118467) (lf 118467))) (node (node (lf 7258857692533894) (lf 211285) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 13080233331854) (lf 16513108598808) (lf 13080233331854) (lf 13080233331854)) (node (lf 20748875) (lf 16518473629760) (lf 20748875) (lf 20748875)) (node (lf 28628523) (lf 6907426805663764) (lf 28628523) (lf 28628523))) (node (node (lf 14429715) (lf 13424497027096) (lf 14429715) (lf 14429715)) (node (lf 32930876053) (lf 32241664028) (lf 32930876053) (lf 32930876053)) (node (lf 10891858449) (lf 15349712975884) (lf 10891858449) (lf 10891858449)) (node (lf 29678161) (lf 7331291494119466) (lf 29678161) (lf 29678161)))) (node (node (node (lf 18094597) (lf 203659) (lf 18094597) (lf 18094597)) (node (lf 5263726380768838660) (lf 12388846811152) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740697647) (lf 8458290652551208) (lf 8740697647) (lf 8740697647)) (node (lf 114397) (lf 14526165583932) (lf 114397) (lf 114397))) (node (node (lf 40704651) (lf 197939) (lf 40704651) (lf 40704651)) (node (lf 49632933) (lf 20432566296) (lf 49632933) (lf 49632933)) (node (lf 28642216581) (lf 16516863017012) (lf 28642216581) (lf 28642216581)) (node (lf 30722629) (lf 7331424369671176) (lf 30722629) (lf 30722629))) (node (node (lf 6581131785) (lf 207763) (lf 6581131785) (lf 6581131785)) (node (lf 10703754299199504) (lf 13216704909340) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 5984586550283110412) (lf 14595934693452) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 25028950542412) (lf 8386819711858708) (lf 25028950542412) (lf 25028950542412))) (node (node (lf 40184457) (lf 26213924894) (lf 40184457) (lf 40184457)) (node (lf 25683650215) (lf 6415534129699870) (lf 25683650215) (lf 25683650215)) (node (lf 14390073069712) (lf 15972886433806) (lf 14390073069712) (lf 14390073069712)) (node (lf 32408457424) (lf 16386939738160) (lf 32408457424) (lf 32408457424)))) (node (node (node (lf 3936775) (lf 208141) (lf 3936775) (lf 3936775)) (node (lf 24607806119) (lf 6766963657297936) (lf 24607806119) (lf 24607806119)) (node (lf 17062194735) (lf 12392891181102) (lf 17062194735) (lf 17062194735)) (node (lf 25475669) (lf 16797532743742) (lf 25475669) (lf 25475669))) (node (node (lf 27552717451) (lf 220475) (lf 27552717451) (lf 27552717451)) (node (lf 6589011495) (lf 11977621527576) (lf 6589011495) (lf 6589011495)) (node (lf 102985) (lf 24460705846) (lf 102985) (lf 102985)) (node (lf 31252071) (lf 8174200575511564) (lf 31252071) (lf 31252071))) (node (node (lf 27955370120) (lf 209261) (lf 27955370120) (lf 27955370120)) (node (lf 8527149196461202) (lf 16516862994460) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8318658068973708) (lf 16521160089684) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 15195741743) (lf 16789594464292) (lf 15195741743) (lf 15195741743))) (node (node (lf 16005645) (lf 26218131502) (lf 16005645) (lf 16005645)) (node (lf 25817075864) (lf 6768202486936606) (lf 25817075864) (lf 25817075864)) (node (lf 32940337813) (lf 15348377084964) (lf 32940337813) (lf 32940337813)) (node (lf 64349877) (lf 8388199470112828) (lf 64349877) (lf 64349877)))) (node (node (node (lf 9804456457) (lf 220445) (lf 9804456457) (lf 9804456457)) (node (lf 6587436553) (lf 8456638163871760) (lf 6587436553) (lf 6587436553)) (node (lf 6768549873409182) (lf 14042160207918) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 52837) (lf 8172413332232200) (lf 52837) (lf 52837))) (node (node (lf 4866635143709463558) (lf 206151) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 14914706983) (lf 12802255254552) (lf 14914706983) (lf 14914706983)) (node (lf 29180138181) (lf 24997589050) (lf 29180138181) (lf 29180138181)) (node (lf 6489413298765219880) (lf 6625951021549582) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 4974933053048890372) (lf 215971) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 10844766129637396) (lf 25801293852) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 7825252091006094) (lf 15349711927304) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16524813900974) (lf 14315952300070) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 25443869) (lf 25812597824) (lf 25443869) (lf 25443869)) (node (lf 25416263323) (lf 21239480350) (lf 25416263323) (lf 25416263323)) (node (lf 111303) (lf 15350793537574) (lf 111303) (lf 111303)) (lf 33355323))))) (node (node (node (node (node (lf 5637) (lf 65923821) (lf 5637) (lf 5637)) (node (lf 25443857) (lf 27700031566) (lf 25443857) (lf 25443857)) (node (lf 25145726619) (lf 6415535471877160) (lf 25145726619) (lf 25145726619)) (node (lf 114375) (lf 16797526452262) (lf 114375) (lf 114375))) (node (node (lf 4758337232222555140) (lf 205089) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14103628297) (lf 12801181512720) (lf 14103628297) (lf 14103628297)) (node (lf 13150432353438) (lf 14591908161582) (lf 13150432353438) (lf 13150432353438)) (node (lf 58983) (lf 6624850704607240) (lf 58983) (lf 58983))) (node (node (lf 23526186631) (lf 211277) (lf 23526186631) (lf 23526186631)) (node (lf 5444222897720151054) (lf 13214573690904) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 31329723081) (lf 14044568262720) (lf 31329723081) (lf 31329723081)) (node (lf 32407669449) (lf 6697969033705486) (lf 32407669449) (lf 32407669449))) (node (node (lf 28628560517) (lf 210303) (lf 28628560517) (lf 28628560517)) (node (lf 32932981427) (lf 26876612636) (lf 32932981427) (lf 32932981427)) (node (lf 10892384841) (lf 15352396292104) (lf 10892384841) (lf 10892384841)) (node (lf 29679213) (lf 6697972254930982) (lf 29679213) (lf 29679213)))) (node (node (node (lf 75403) (lf 33350241) (lf 75403) (lf 75403)) (node (lf 26147) (lf 6132545443344400) (lf 26147) (lf 26147)) (node (lf 50690747) (lf 12529526402088) (lf 50690747) (lf 50690747)) (node (lf 56994505) (lf 31197024304) (lf 56994505) (lf 56994505))) (node (node (lf 7048438653193348) (lf 207147) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 10488934797427722) (lf 16512033284112) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 104131) (lf 13218323922996) (lf 104131) (lf 104131)) (node (lf 124579) (lf 14311925768200) (lf 124579) (lf 124579))) (node (node (lf 74257) (lf 221525) (lf 74257) (lf 74257)) (node (lf 6589010449) (lf 12528165338140) (lf 6589010449) (lf 6589010449)) (node (lf 54367883) (lf 25802895424) (lf 54367883) (lf 54367883)) (node (lf 62248619) (lf 6696732888421396) (lf 62248619) (lf 62248619))) (node (node (lf 48050839) (lf 26216517660) (lf 48050839) (lf 48050839)) (node (lf 10915272581735446) (lf 33091612) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 6056784125626454032) (lf 16797519636492) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 15194169905) (lf 16791473513520) (lf 15194169905) (lf 15194169905)))) (node (node (node (lf 39129733) (lf 209815) (lf 39129733) (lf 39129733)) (node (lf 24337795717) (lf 16512031143952) (lf 24337795717) (lf 24337795717)) (node (lf 17062723127) (lf 14591102855208) (lf 17062723127) (lf 17062723127)) (node (lf 114379) (lf 16246165788732) (lf 114379) (lf 114379))) (node (node (lf 53288587) (lf 220469) (lf 53288587) (lf 53288587)) (node (lf 62215821) (lf 6766277536267288) (lf 62215821) (lf 62215821)) (node (lf 8036632797480068) (lf 24192282676) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196997) (lf 8599298724896776) (lf 61196997) (lf 61196997))) (node (node (lf 21242377) (lf 209251) (lf 21242377) (lf 21242377)) (node (lf 5514450355327091730) (lf 12392873352220) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105345677) (lf 27413495884) (lf 28105345677) (lf 28105345677)) (node (lf 32408718029) (lf 11429457447972) (lf 32408718029) (lf 32408718029))) (node (node (lf 15481371) (lf 16515265781800) (lf 15481371) (lf 15481371)) (node (lf 50687657) (lf 8456227726056478) (lf 50687657) (lf 50687657)) (node (lf 109267) (lf 15347299144724) (lf 109267) (lf 109267)) (node (lf 65924851) (lf 6909218880781372) (lf 65924851) (lf 65924851)))) (node (node (node (lf 37556871) (lf 205077) (lf 37556871) (lf 37556871)) (node (lf 31052357287) (lf 11564230922256) (lf 31052357287) (lf 31052357287)) (node (lf 5733016363414871070) (lf 12530330135598) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 58043085) (lf 16248993536104) (lf 58043085) (lf 58043085))) (node (node (lf 53811845) (lf 208189) (lf 53811845) (lf 53811845)) (node (lf 6589009423) (lf 7190001832978456) (lf 6589009423) (lf 6589009423)) (node (lf 10890807817) (lf 8457468434743354) (lf 10890807817) (lf 10890807817)) (node (lf 61198023) (lf 16374054805516) (lf 61198023) (lf 61198023))) (node (node (lf 47000211) (lf 209263) (lf 47000211) (lf 47000211)) (node (lf 8201201173) (lf 24452819996) (lf 8201201173) (lf 8201201173)) (node (lf 6020121941324106766) (lf 33091680) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6597710796860988462) (lf 6909078220601380) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 5155429569463331854) (lf 26219704372) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8202769947) (lf 13215371132958) (lf 8202769947) (lf 8202769947)) (node (lf 8600134121530516) (lf 15972892200996) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 126583) (lf 8390123615475772) (lf 126583) (lf 126583))))) (node (node (node (node (lf 34311) (lf 64338621) (lf 34311) (lf 34311)) (node (lf 25442841) (lf 42791008) (lf 25442841) (lf 25442841)) (node (lf 8809175004828826) (lf 11979762719784) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 102039) (lf 15350794586154) (lf 102039) (lf 102039))) (node (node (lf 27017941639) (lf 204069) (lf 27017941639) (lf 27017941639)) (node (lf 44388005) (lf 13213498376208) (lf 44388005) (lf 44388005)) (node (lf 17071665) (lf 23385391150) (lf 17071665) (lf 17071665)) (node (lf 118501) (lf 5851894024521736) (lf 118501) (lf 118501))) (node (node (lf 27829019279) (lf 210255) (lf 27829019279) (lf 27829019279)) (node (lf 25681548943) (lf 14588955371544) (lf 25681548943) (lf 25681548943)) (node (lf 8177645701663940) (lf 14182007217216) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524007557320) (lf 8316450161850382) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 14588969297028) (lf 217471) (lf 14588969297028) (lf 14588969297028)) (node (lf 49638053) (lf 27413485596) (lf 49638053) (lf 49638053)) (node (lf 13040393801) (lf 16797518587912) (lf 13040393801) (lf 13040393801)) (node (lf 15195755057) (lf 8316453383075878) (lf 15195755057) (lf 15195755057)))) (node (node (node (lf 6836920372497540) (lf 31777345) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 91811) (lf 10464712994832) (lf 91811) (lf 91811)) (node (lf 96955) (lf 12804404311080) (lf 96955) (lf 96955)) (node (lf 48733) (lf 15349722937394) (lf 48733) (lf 48733))) (node (node (lf 71179) (lf 216367) (lf 71179) (lf 71179)) (node (lf 49110699) (lf 11565283686424) (lf 49110699) (lf 49110699)) (node (lf 5840188786643076100) (lf 8458017385254964) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28627557) (lf 6697968228399112) (lf 28627557) (lf 28627557))) (node (node (lf 10876100109) (lf 217431) (lf 10876100109) (lf 10876100109)) (node (lf 8737018385) (lf 14589757504540) (lf 8737018385) (lf 8737018385)) (node (lf 10891856397) (lf 14183080959048) (lf 10891856397) (lf 10891856397)) (node (lf 65918635) (lf 16787446980628) (lf 65918635) (lf 65918635))) (node (node (lf 6414433838244998) (lf 32263430172) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 48064151) (lf 6555859302240286) (lf 48064151) (lf 48064151)) (node (lf 28105872017) (lf 29967802382) (lf 28105872017) (lf 28105872017)) (node (lf 32409246417) (lf 15968178829360) (lf 32409246417) (lf 32409246417)))) (node (node (node (lf 43326085) (lf 201993) (lf 43326085) (lf 43326085)) (node (lf 8034428933981316) (lf 6132957760207888) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8471211567) (lf 16515254509608) (lf 8471211567) (lf 8471211567)) (node (lf 128723) (lf 16795921606716) (lf 128723) (lf 128723))) (node (node (lf 3896777227) (lf 217399) (lf 3896777227) (lf 3896777227)) (node (lf 62225037) (lf 6555858496933912) (lf 62225037) (lf 62225037)) (node (lf 54366919) (lf 13218592358454) (lf 54366919) (lf 54366919)) (node (lf 62245541) (lf 5850795049756684) (lf 62245541) (lf 62245541))) (node (node (lf 28089589389) (lf 207209) (lf 28089589389) (lf 28089589389)) (node (lf 5516420955310408722) (lf 23379074076) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 29715958413) (lf 16520352677966) (lf 29715958413) (lf 29715958413)) (node (lf 63298253) (lf 8174203796737060) (lf 63298253) (lf 63298253))) (node (node (lf 49102491) (lf 12392877287470) (lf 49102491) (lf 49102491)) (node (lf 50686617) (lf 12390737405982) (lf 50686617) (lf 50686617)) (node (lf 109141) (lf 15349983509524) (lf 109141) (lf 109141)) (node (lf 125557) (lf 8386962519522364) (lf 125557) (lf 125557)))) (node (node (node (lf 39657095) (lf 214297) (lf 39657095) (lf 39657095)) (node (lf 8104385361822854) (lf 7259957187075088) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25954184879) (lf 12805208044590) (lf 25954184879) (lf 25954184879)) (node (lf 49759) (lf 16799286225004) (lf 49759) (lf 49759))) (node (node (lf 6312697351) (lf 198981) (lf 6312697351) (lf 6312697351)) (node (lf 14911036943) (lf 8456639237613592) (lf 14911036943) (lf 14911036943)) (node (lf 5911824443228325896) (lf 14043762956346) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770855) (lf 7331287467587596) (lf 62770855) (lf 62770855))) (node (node (lf 76309) (lf 202101) (lf 76309) (lf 76309)) (node (lf 15717393941) (lf 24989692956) (lf 15717393941) (lf 15717393941)) (node (lf 32132931275) (lf 15344343197704) (lf 32132931275) (lf 32132931275)) (node (lf 32409243343) (lf 8386821859342372) (lf 32409243343) (lf 32409243343))) (node (node (lf 15281266963606) (lf 26221264954) (lf 15281266963606) (lf 15281266963606)) (node (lf 5658706694147429402) (lf 14040004859934) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 45591) (lf 15347303863334) (lf 45591) (lf 45591)) (lf 64874167)))) (node (node (node (node (lf 69253) (lf 33616410812) (lf 69253) (lf 69253)) (node (lf 17052177) (lf 33079363) (lf 17052177) (lf 17052177)) (node (lf 8740173341) (lf 6556685278144552) (lf 8740173341) (lf 8740173341)) (node (lf 23374409) (lf 16797527500842) (lf 23374409) (lf 23374409))) (node (node (lf 27015844485) (lf 200999) (lf 27015844485) (lf 27015844485)) (node (lf 61166247) (lf 14038133676048) (lf 61166247) (lf 61166247)) (node (lf 17070641) (lf 23386976302) (lf 17070641) (lf 17070641)) (node (lf 117411) (lf 8174062599686152) (lf 117411) (lf 117411))) (node (node (lf 27824823943) (lf 218447) (lf 27824823943) (lf 27824823943)) (node (lf 32128196263) (lf 20432601112) (lf 32128196263) (lf 32128196263)) (node (lf 8177645701663880) (lf 8458843629594688) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16524007018664) (lf 6274108103346196) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 77335) (lf 26210254864) (lf 77335) (lf 77335)) (node (lf 64318117) (lf 28479367196) (lf 64318117) (lf 64318117)) (node (lf 13040393745) (lf 15346760174604) (lf 13040393745) (lf 13040393745)) (node (lf 29678185) (lf 8600952018882598) (lf 29678185) (lf 29678185)))) (node (node (node (lf 18092549) (lf 199939) (lf 18092549) (lf 18092549)) (node (lf 10277415441155076) (lf 10877012555792) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 96949) (lf 13216719601704) (lf 96949) (lf 96949)) (node (lf 38427) (lf 16385212734514) (lf 38427) (lf 38427))) (node (node (lf 11286027) (lf 203057) (lf 11286027) (lf 11286027)) (node (lf 61699755) (lf 14588952197144) (lf 61699755) (lf 61699755)) (node (lf 30791799493) (lf 14180396604468) (lf 30791799493) (lf 30791799493)) (node (lf 30726757) (lf 8316449356544008) (lf 30726757) (lf 30726757))) (node (node (lf 12853775) (lf 215387) (lf 12853775) (lf 12853775)) (node (lf 10703752285147152) (lf 21239446556) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 5984022775292528652) (lf 26876624968) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 25028950545508) (lf 6909076073117716) (lf 25028950545508) (lf 25028950545508))) (node (node (lf 20574972553) (lf 42794012) (lf 20574972553) (lf 20574972553)) (node (lf 64847543) (lf 11566109970462) (lf 64847543) (lf 64847543)) (node (lf 32401365649) (lf 15349981936654) (lf 32401365649) (lf 32401365649)) (node (lf 16593399697616) (lf 15970863194160) (lf 16593399697616) (lf 16593399697616)))) (node (node (node (lf 51726981) (lf 203021) (lf 51726981) (lf 51726981)) (node (lf 5299825684777029154) (lf 8455126335372304) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062196783) (lf 7471479764576302) (lf 17062196783) (lf 17062196783)) (node (lf 128667) (lf 15972899016766) (lf 128667) (lf 128667))) (node (node (lf 9434636550935556) (lf 212283) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 31724754060) (lf 6345164579691544) (lf 31724754060) (lf 31724754060)) (node (lf 54365831) (lf 14592981903414) (lf 54365831) (lf 54365831)) (node (lf 118375) (lf 6625950753114124) (lf 118375) (lf 118375))) (node (node (lf 14313150027912) (lf 203117) (lf 14313150027912) (lf 14313150027912)) (node (lf 32664020627) (lf 13218315528220) (lf 32664020627) (lf 32664020627)) (node (lf 8317833031813260) (lf 16521157984340) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 122479) (lf 12941289087012) (lf 122479) (lf 122479))) (node (node (lf 16005659) (lf 23379084846) (lf 16005659) (lf 16005659)) (node (lf 25817606296) (lf 7260508821941278) (lf 25817606296) (lf 25817606296)) (node (lf 6128138514200037396) (lf 15346766466084) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13096848487663668) (lf 8387374836385852) (lf 13096848487663668) (lf 13096848487663668)))) (node (node (node (lf 52252295) (lf 212253) (lf 52252295) (lf 52252295)) (node (lf 6587436581) (lf 11976549358608) (lf 6587436581) (lf 6587436581)) (node (lf 25684700831) (lf 13217526480942) (lf 25684700831) (lf 25684700831)) (node (lf 114383) (lf 9638992943112) (lf 114383) (lf 114383))) (node (node (lf 10615529999) (lf 206149) (lf 10615529999) (lf 10615529999)) (node (lf 8468059663) (lf 12527377345560) (lf 8468059663) (lf 8468059663)) (node (lf 31327621831) (lf 24997576762) (lf 31327621831) (lf 31327621831)) (node (lf 16270021161) (lf 6273007786403854) (lf 16270021161) (lf 16270021161))) (node (node (lf 11422413333) (lf 211321) (lf 11422413333) (lf 11422413333)) (node (lf 15717386773) (lf 14594320924700) (lf 15717386773) (lf 15717386773)) (node (lf 32132404879) (lf 29966229512) (lf 32132404879) (lf 32132404879)) (node (lf 16524813913294) (lf 8600951750447140) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 8141337) (lf 26222837824) (lf 8141337) (lf 8141337)) (node (lf 25685227187) (lf 14589768542238) (lf 25685227187) (lf 25685227187)) (node (lf 60951) (lf 14525086070822) (lf 60951) (lf 60951)) (lf 13237654830239832)))) (node (node (node (node (lf 99973) (lf 6885977045520137278) (lf 99973) (lf 99973)) (node (lf 10139704829163536) (lf 51182712) (lf 10139704829163536) (lf 10139704829163536)) (node (lf 21723960603700) (lf 12392087447592) (lf 21723960603700) (lf 21723960603700)) (node (lf 31769177) (lf 29980392496) (lf 31769177) (lf 31769177))) (node (node (lf 27017945737) (lf 197931) (lf 27017945737) (lf 27017945737)) (node (lf 31317117577) (lf 14587889494032) (lf 31317117577) (lf 31317117577)) (node (lf 50691260) (lf 8457055312573492) (lf 50691260) (lf 50691260)) (node (lf 118435) (lf 8174200038640648) (lf 118435) (lf 118435))) (node (node (lf 7259957204161670) (lf 212309) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16380782793894) (lf 20434186264) (lf 16380782793894) (lf 16380782793894)) (node (lf 54368971) (lf 25801310272) (lf 54368971) (lf 54368971)) (node (lf 29152843) (lf 8174064210298900) (lf 29152843) (lf 29152843))) (node (node (lf 14433815) (lf 26212352024) (lf 14433815) (lf 14433815)) (node (lf 93751) (lf 31506460) (lf 93751) (lf 93751)) (node (lf 15192072781) (lf 15350786721804) (lf 15192072781) (lf 15192072781)) (node (lf 29678129) (lf 8175716430542890) (lf 29678129) (lf 29678129)))) (node (node (node (lf 9710085) (lf 205711) (lf 9710085) (lf 9710085)) (node (lf 10280715586651140) (lf 12801165244432) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8740697631) (lf 14041354901544) (lf 8740697631) (lf 8740697631)) (node (lf 113363) (lf 15350799304764) (lf 113363) (lf 113363))) (node (node (lf 44898955) (lf 202035) (lf 44898955) (lf 44898955)) (node (lf 44911245) (lf 20434139160) (lf 44911245) (lf 44911245)) (node (lf 8036632798268098) (lf 24190697524) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722597) (lf 7331836686534664) (lf 30722597) (lf 30722597))) (node (node (lf 10876099081) (lf 220075) (lf 10876099081) (lf 10876099081)) (node (lf 91699) (lf 22573764636) (lf 91699) (lf 91699)) (node (lf 28105348805) (lf 14595940984908) (lf 28105348805) (lf 28105348805)) (node (lf 32408721101) (lf 8597925945964564) (lf 32408721101) (lf 32408721101))) (node (node (lf 56963733) (lf 26213937182) (lf 56963733) (lf 56963733)) (node (lf 8668436843023510) (lf 6556271619103774) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 16520780028048) (lf 16247764342798) (lf 16520780028048) (lf 16520780028048)) (node (lf 124531) (lf 8175717504284722) (lf 124531) (lf 124531)))) (node (node (node (lf 10228231) (lf 197903) (lf 10228231) (lf 10228231)) (node (lf 23532490375) (lf 7189176125509648) (lf 23532490375) (lf 23532490375)) (node (lf 17062194719) (lf 12392892753966) (lf 17062194719) (lf 17062194719)) (node (lf 25475613) (lf 16247778498628) (lf 25475613) (lf 25475613))) (node (node (lf 53811851) (lf 198973) (lf 53811851) (lf 53811851)) (node (lf 8468586027) (lf 11977623100440) (lf 8468586027) (lf 8468586027)) (node (lf 14112034373) (lf 16517133557814) (lf 14112034373) (lf 14112034373)) (node (lf 29150791) (lf 8385306809617420) (lf 29150791) (lf 29150791))) (node (node (lf 75283) (lf 197999) (lf 75283) (lf 75283)) (node (lf 8527424074368146) (lf 24190674972) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 106063) (lf 16521161662548) (lf 106063) (lf 106063)) (node (lf 17074802223) (lf 6626916047021092) (lf 17074802223) (lf 17074802223))) (node (node (lf 8194894349) (lf 23396678702) (lf 8194894349) (lf 8194894349)) (node (lf 95803) (lf 12803054269470) (lf 95803) (lf 95803)) (node (lf 29718055573) (lf 14525085546532) (lf 29718055573) (lf 29718055573)) (node (lf 64342741) (lf 8599305704218684) (lf 64342741) (lf 64342741)))) (node (node (node (lf 9808650761) (lf 210207) (lf 9808650761) (lf 9808650761)) (node (lf 14105727527) (lf 12388864649232) (lf 14105727527) (lf 14105727527)) (node (lf 13219823971502) (lf 14179591298094) (lf 13219823971502) (lf 13219823971502)) (node (lf 54885) (lf 9776431897608) (lf 54885) (lf 54885))) (node (node (lf 21378702987) (lf 211273) (lf 21378702987) (lf 21378702987)) (node (lf 14910508559) (lf 12802256827416) (lf 14910508559) (lf 14910508559)) (node (lf 31327621829) (lf 7472856570040384) (lf 31327621829) (lf 31327621829)) (node (lf 6489131342348980264) (lf 6626088460504078) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 24333593235) (lf 221561) (lf 24333593235) (lf 24333593235)) (node (lf 49638067) (lf 25802866716) (lf 49638067) (lf 49638067)) (node (lf 8389164252632206) (lf 15349980363784) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16524812852398) (lf 15965226033190) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 8139281) (lf 26222853184) (lf 8139281) (lf 8139281)) (node (lf 33738290867) (lf 16513912332318) (lf 33738290867) (lf 33738290867)) (node (lf 126681) (lf 15352404156454) (lf 126681) (lf 126681)) (lf 128755))))) (node (node (node (node (node (lf 9733) (lf 65923773) (lf 9733) (lf 9733)) (node (lf 25461279) (lf 27700034638) (lf 25461279) (lf 25461279)) (node (lf 6697975103968410) (lf 6556272961281064) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 126687) (lf 29975142442) (lf 126687) (lf 126687))) (node (node (lf 20573393543) (lf 198949) (lf 20573393543) (lf 20573393543)) (node (lf 14105727497) (lf 12801183085584) (lf 14105727497) (lf 14105727497)) (node (lf 98881) (lf 14591914453038) (lf 98881) (lf 98881)) (node (lf 58987) (lf 6695219449309192) (lf 58987) (lf 58987))) (node (node (lf 27821153927) (lf 212301) (lf 27821153927) (lf 27821153927)) (node (lf 25681548967) (lf 13764321644568) (lf 25681548967) (lf 25681548967)) (node (lf 29180138121) (lf 8458293873776704) (lf 29180138121) (lf 29180138121)) (node (lf 32407669417) (lf 6909075267811342) (lf 32407669417) (lf 32407669417))) (node (node (lf 28635902613) (lf 211867) (lf 28635902613) (lf 28635902613)) (node (lf 24340417173) (lf 27405621276) (lf 24340417173) (lf 24340417173)) (node (lf 13040393805) (lf 15972884860936) (lf 13040393805) (lf 13040393805)) (node (lf 15195757137) (lf 6909078489036838) (lf 15195757137) (lf 15195757137)))) (node (node (node (lf 99979) (lf 33350209) (lf 99979) (lf 99979)) (node (lf 84643) (lf 6343651677450256) (lf 84643) (lf 84643)) (node (lf 50690747) (lf 6768203829113896) (lf 50690747) (lf 50690747)) (node (lf 56994457) (lf 31733897264) (lf 56994457) (lf 56994457))) (node (node (lf 7048439726935172) (lf 208171) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 10492234943714850) (lf 16512034856976) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 100933) (lf 13218330214452) (lf 100933) (lf 100933)) (node (lf 100003) (lf 15961199501320) (lf 100003) (lf 100003))) (node (node (lf 2285640201) (lf 210263) (lf 2285640201) (lf 2285640201)) (node (lf 15179472425) (lf 12803044293660) (lf 15179472425) (lf 15179472425)) (node (lf 8247326714725514) (lf 7262026287585352) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65920747) (lf 12251944214548) (lf 65920747) (lf 65920747))) (node (node (lf 41758355) (lf 26222821404) (lf 41758355) (lf 41758355)) (node (lf 10915272581729302) (lf 6133646834028574) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 28105874121) (lf 15346492262414) (lf 28105874121) (lf 28105874121)) (node (lf 29663793) (lf 13081949796400) (lf 29663793) (lf 29663793)))) (node (node (node (lf 43324037) (lf 220075) (lf 43324037) (lf 43324037)) (node (lf 47532677) (lf 19358824464) (lf 47532677) (lf 47532677)) (node (lf 8740691487) (lf 16515252404264) (lf 8740691487) (lf 8740691487)) (node (lf 128735) (lf 16247776401468) (lf 128735) (lf 128735))) (node (node (lf 44906123) (lf 210231) (lf 44906123) (lf 44906123)) (node (lf 49629837) (lf 10878103600152) (lf 49629837) (lf 49629837)) (node (lf 101959) (lf 6768205708162102) (lf 101959) (lf 101959)) (node (lf 61196965) (lf 9776968768524) (lf 61196965) (lf 61196965))) (node (node (lf 10884489737) (lf 199017) (lf 10884489737) (lf 10884489737)) (node (lf 5516420955310679586) (lf 12805191785500) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 29717011085) (lf 16520086347852) (lf 29717011085) (lf 29717011085)) (node (lf 63298277) (lf 6274247689784356) (lf 63298277) (lf 63298277))) (node (node (lf 15482395) (lf 22591369256) (lf 15482395) (lf 15482395)) (node (lf 50687641) (lf 11978428406814) (lf 50687641) (lf 50687641)) (node (lf 108227) (lf 29969375252) (lf 108227) (lf 108227)) (node (lf 64874163) (lf 7331431348993084) (lf 64874163) (lf 64874163)))) (node (node (node (lf 39654023) (lf 206101) (lf 39654023) (lf 39654023)) (node (lf 31050256007) (lf 11564232495120) (lf 31050256007) (lf 31050256007)) (node (lf 25954186935) (lf 12530331708462) (lf 25954186935) (lf 25954186935)) (node (lf 113365) (lf 16386432490600) (lf 113365) (lf 113365))) (node (node (lf 14038137640068) (lf 197951) (lf 14038137640068) (lf 14038137640068)) (node (lf 14911036967) (lf 7260370577680408) (lf 14911036967) (lf 14911036967)) (node (lf 14112033289) (lf 13219135520826) (lf 14112033289) (lf 14112033289)) (node (lf 61197991) (lf 6626912825795596) (lf 61197991) (lf 61197991))) (node (node (lf 47001235) (lf 216433) (lf 47001235) (lf 47001235)) (node (lf 15719492147) (lf 24459111452) (lf 15719492147) (lf 15719492147)) (node (lf 6020685853485732878) (lf 32245346416) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6597710796859939886) (lf 7331290688813092) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 25677346447) (lf 26220216374) (lf 25677346447) (lf 25677346447)) (node (lf 16524801579) (lf 13215377424414) (lf 16524801579) (lf 16524801579)) (node (lf 8600133718083732) (lf 16247770109988) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33354359) (lf 7331843934292030) (lf 33354359) (lf 33354359))))) (node (node (node (node (lf 9739) (lf 33618516188) (lf 9739) (lf 9739)) (node (lf 17054225) (lf 51179616) (lf 17054225) (lf 17054225)) (node (lf 8809037429298330) (lf 8456229068233768) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 126615) (lf 15352405205034) (lf 126615) (lf 126615))) (node (node (lf 27022135943) (lf 207141) (lf 27022135943) (lf 27022135943)) (node (lf 22726658697) (lf 13213499949072) (lf 22726658697) (lf 22726658697)) (node (lf 17071665) (lf 23386964014) (lf 17071665) (lf 17071665)) (node (lf 120549) (lf 11288260397064) (lf 120549) (lf 120549))) (node (node (lf 23529856651) (lf 213327) (lf 23529856651) (lf 23529856651)) (node (lf 32128196267) (lf 14588961663000) (lf 32128196267) (lf 32128196267)) (node (lf 7614145052117128) (lf 14182013508672) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16524007557288) (lf 8386818906552334) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 14592728181394) (lf 26210220048) (lf 14592728181394) (lf 14592728181394)) (node (lf 49638037) (lf 27674057756) (lf 49638037) (lf 49638037)) (node (lf 15187877449) (lf 15343538936844) (lf 15187877449) (lf 15187877449)) (node (lf 29679185) (lf 8386822127777830) (lf 29679185) (lf 29679185)))) (node (node (node (lf 68101) (lf 31769153) (lf 68101) (lf 68101)) (node (lf 84517) (lf 8454714018508816) (lf 84517) (lf 84517)) (node (lf 50690741) (lf 7190828614189096) (lf 50690741) (lf 50690741)) (node (lf 47691) (lf 15349991373874) (lf 47691) (lf 47691))) (node (node (lf 3938827) (lf 219439) (lf 3938827) (lf 3938827)) (node (lf 45962891) (lf 11977602119704) (lf 45962891) (lf 45962891)) (node (lf 5840189336398889988) (lf 13768087605300) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30724709) (lf 6909074462504968) (lf 30724709) (lf 30724709))) (node (node (lf 4464137) (lf 218455) (lf 4464137) (lf 4464137)) (node (lf 15179469329) (lf 21231582236) (lf 15179469329) (lf 15179469329)) (node (lf 14651005453) (lf 8458432386473032) (lf 14651005453) (lf 14651005453)) (node (lf 61707947) (lf 6626913899537428) (lf 61707947) (lf 61707947))) (node (node (lf 78361) (lf 42790940) (lf 78361) (lf 78361)) (node (lf 64843443) (lf 6766965536346142) (lf 64843443) (lf 64843443)) (node (lf 32401366673) (lf 15348371317774) (lf 32401366673) (lf 32401366673)) (node (lf 32409244369) (lf 16243057784880) (lf 32409244369) (lf 32409244369)))) (node (node (node (lf 51714693) (lf 206089) (lf 51714693) (lf 51714693)) (node (lf 85543) (lf 6555170228419600) (lf 85543) (lf 85543)) (node (lf 8471211551) (lf 16515256082472) (lf 8471211551) (lf 8471211551)) (node (lf 108187) (lf 16797532219452) (lf 108187) (lf 108187))) (node (node (lf 3896777221) (lf 219447) (lf 3896777221) (lf 3896777221)) (node (lf 25277581452) (lf 11565298372632) (lf 25277581452) (lf 25277581452)) (node (lf 60658375) (lf 13218600222774) (lf 60658375) (lf 60658375)) (node (lf 64342725) (lf 10189285632012) (lf 64342725) (lf 64342725))) (node (node (lf 28089589385) (lf 209257) (lf 28089589385) (lf 28089589385)) (node (lf 25146780339) (lf 16516057685020) (lf 25146780339) (lf 25146780339)) (node (lf 31863442061) (lf 27680358478) (lf 31863442061) (lf 31863442061)) (node (lf 62245581) (lf 8596416264948772) (lf 62245581) (lf 62245581))) (node (node (lf 49100435) (lf 13424502794286) (lf 49100435) (lf 49100435)) (node (lf 47534745) (lf 12390745270302) (lf 47534745) (lf 47534745)) (node (lf 15727897109) (lf 15350788818964) (lf 15727897109) (lf 15727897109)) (node (lf 16271074901) (lf 7331843665856572) (lf 16271074901) (lf 16271074901)))) (node (node (node (lf 43851399) (lf 218393) (lf 43851399) (lf 43851399)) (node (lf 8104935117636742) (lf 11976541494288) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25954184863) (lf 12805209617454) (lf 25954184863) (lf 25954184863)) (node (lf 48719) (lf 5005819820644360) (lf 48719) (lf 48719))) (node (node (lf 10607664647) (lf 200005) (lf 10607664647) (lf 10607664647)) (node (lf 8468059687) (lf 12389938391064) (lf 8468059687) (lf 8468059687)) (node (lf 5912387943877872648) (lf 14593518774330) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64868007) (lf 8175712404011020) (lf 64868007) (lf 64868007))) (node (node (lf 7121152531) (lf 205173) (lf 7121152531) (lf 7121152531)) (node (lf 8201194005) (lf 16517668303900) (lf 8201194005) (lf 8201194005)) (node (lf 28105873039) (lf 15346490689544) (lf 28105873039) (lf 28105873039)) (node (lf 32409243311) (lf 8597928093448228) (lf 32409243311) (lf 32409243311))) (node (node (lf 15281266963598) (lf 26221277242) (lf 15281266963598) (lf 15281266963598)) (node (lf 5660817894048293914) (lf 14177451678750) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 42567) (lf 28363481126) (lf 42567) (lf 42567)) (lf 64868023)))) (node (node (node (node (lf 71301) (lf 17212680288444) (lf 71301) (lf 71301)) (node (lf 25440785) (lf 51182688) (lf 25440785) (lf 25440785)) (node (lf 8202775069) (lf 12392079583272) (lf 8202775069) (lf 8202775069)) (node (lf 31765077) (lf 29977240624) (lf 31765077) (lf 31765077))) (node (node (lf 27017941637) (lf 202023) (lf 27017941637) (lf 27017941637)) (node (lf 31317118601) (lf 8458424870280208) (lf 31317118601) (lf 31317118601)) (node (lf 33341) (lf 12531129150516) (lf 33341) (lf 33341)) (node (lf 120551) (lf 11425699351560) (lf 120551) (lf 120551))) (node (node (lf 27829026447) (lf 221519) (lf 27829026447) (lf 27829026447)) (node (lf 32123997839) (lf 20434173976) (lf 32123997839) (lf 32123997839)) (node (lf 8177645701662856) (lf 14594330372160) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 120427) (lf 6625951826855956) (lf 120427) (lf 120427))) (node (node (lf 8139287) (lf 26212317208) (lf 8139287) (lf 8139287)) (node (lf 64318101) (lf 28485658652) (lf 64318101) (lf 64318101)) (node (lf 13040392777) (lf 29967278092) (lf 13040392777) (lf 13040392777)) (node (lf 15195230801) (lf 12942094393386) (lf 15195230801) (lf 15195230801)))) (node (node (node (lf 5511685) (lf 201607) (lf 5511685) (lf 5511685)) (node (lf 10280715587439138) (lf 11564209944592) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 97855) (lf 13216721174568) (lf 97855) (lf 97855)) (node (lf 63003) (lf 16797529598002) (lf 63003) (lf 63003))) (node (node (lf 19682827) (lf 204081) (lf 19682827) (lf 19682827)) (node (lf 31590276779) (lf 20426274840) (lf 31590276779) (lf 31590276779)) (node (lf 28641168005) (lf 14180404468788) (lf 28641168005) (lf 28641168005)) (node (lf 28625477) (lf 8386818101245960) (lf 28625477) (lf 28625477))) (node (node (lf 10884489743) (lf 218459) (lf 10884489743) (lf 10884489743)) (node (lf 10703754299202576) (lf 11979749609500) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 5984585725245949964) (lf 14183617829964) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 12814822679300172) (lf 7331288541329428) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 40185493) (lf 51182620) (lf 40185493) (lf 40185493)) (node (lf 48058007) (lf 11566111543326) (lf 48058007) (lf 48058007)) (node (lf 32401363601) (lf 15350787246094) (lf 32401363601) (lf 32401363601)) (node (lf 32408983760) (lf 16248963387440) (lf 32408983760) (lf 32408983760)))) (node (node (node (lf 6907426824589445) (lf 204045) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 5299825134215644166) (lf 10877036149776) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062196767) (lf 12392884889646) (lf 17062196767) (lf 17062196767)) (node (lf 8811378329097370) (lf 16247776925758) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 9434638161548292) (lf 215355) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 31724750988) (lf 6767377047903256) (lf 31724750988) (lf 31724750988)) (node (lf 60657287) (lf 16517131452470) (lf 60657287) (lf 60657287)) (node (lf 29151847) (lf 11426236222476) (lf 29151847) (lf 29151847))) (node (node (lf 27955371148) (lf 204141) (lf 27955371148) (lf 27955371148)) (node (lf 6556824359486610) (lf 14042952394780) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 8318658068976780) (lf 28485664852) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17075330639) (lf 14315683864612) (lf 17075330639) (lf 17075330639))) (node (node (lf 7612941) (lf 26218119214) (lf 7612941) (lf 7612941)) (node (lf 24474898584) (lf 12528176360478) (lf 24474898584) (lf 24474898584)) (node (lf 6128983214411523092) (lf 15347303339044) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 13096641922902068) (lf 8177093236006972) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 6977933276680327) (lf 215325) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5513169417) (lf 6556682056919056) (lf 5513169417) (lf 5513169417)) (node (lf 25684696735) (lf 14042152343598) (lf 25684696735) (lf 25684696735)) (node (lf 114335) (lf 6624300948789256) (lf 114335) (lf 114335))) (node (node (lf 10615537167) (lf 209221) (lf 10615537167) (lf 10615537167)) (node (lf 14914706987) (lf 12527378918424) (lf 14914706987) (lf 14914706987)) (node (lf 28104298121) (lf 16517670428730) (lf 28104298121) (lf 28104298121)) (node (lf 15194165801) (lf 6624851509913614) (lf 15194165801) (lf 15194165801))) (node (node (lf 11422415381) (lf 213369) (lf 11422415381) (lf 11422415381)) (node (lf 10844766129644580) (lf 25795002396) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 32132402831) (lf 12937537026056) (lf 32132402831) (lf 32132402831)) (node (lf 16524813913262) (lf 6626366559638566) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 8141329) (lf 25812594752) (lf 8141329) (lf 8141329)) (node (lf 25685227179) (lf 16513910226974) (lf 25685227179) (lf 25685227179)) (node (lf 6165082517612825622) (lf 15349719791654) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 128635)))) (node (node (node (node (lf 71303) (lf 33354353) (lf 71303) (lf 71303)) (node (lf 18979) (lf 10464695169040) (lf 18979) (lf 18979)) (node (lf 21723960603676) (lf 6556822717099048) (lf 21723960603676) (lf 21723960603676)) (node (lf 25473561) (lf 28371355696) (lf 25473561) (lf 25473561))) (node (node (lf 27022140041) (lf 199979) (lf 27022140041) (lf 27022140041)) (node (lf 61166217) (lf 16512031178768) (lf 61166217) (lf 61166217)) (node (lf 35395) (lf 12806013350964) (lf 35395) (lf 35395)) (node (lf 124651) (lf 6626362533106696) (lf 124651) (lf 124651))) (node (node (lf 7259959083474570) (lf 214357) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 16378768215182) (lf 11566088993820) (lf 16378768215182) (lf 16378768215182)) (node (lf 61709003) (lf 25802883136) (lf 61709003) (lf 61709003)) (node (lf 29152811) (lf 8596276678510612) (lf 29152811) (lf 29152811))) (node (node (lf 40185491) (lf 26212364312) (lf 40185491) (lf 40185491)) (node (lf 8470160935) (lf 33079324) (lf 8470160935) (lf 8470160935)) (node (lf 13040392721) (lf 15352397340684) (lf 13040392721) (lf 13040392721)) (node (lf 15195218481) (lf 8316453919946794) (lf 15195218481) (lf 15195218481)))) (node (node (node (lf 18098693) (lf 206083) (lf 18098693) (lf 18098693)) (node (lf 47534757) (lf 13213483677712) (lf 47534757) (lf 47534757)) (node (lf 17062723131) (lf 14178785991720) (lf 17062723131) (lf 17062723131)) (node (lf 113355) (lf 15352409923644) (lf 113355) (lf 113355))) (node (node (lf 53287563) (lf 205107) (lf 53287563) (lf 53287563)) (node (lf 62215845) (lf 5921852599843864) (lf 62215845) (lf 62215845)) (node (lf 7473132551373956) (lf 24192270388) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 26511909) (lf 8177086256685064) (lf 26511909) (lf 26511909))) (node (node (lf 12853773) (lf 197987) (lf 12853773) (lf 12853773)) (node (lf 7933291059) (lf 16515252375580) (lf 7933291059) (lf 7933291059)) (node (lf 28105348749) (lf 14595942557772) (lf 28105348749) (lf 28105348749)) (node (lf 62248653) (lf 8386957150813204) (lf 62248653) (lf 62248653))) (node (node (lf 56963721) (lf 26213940254) (lf 56963721) (lf 56963721)) (node (lf 50687669) (lf 6767377853209630) (lf 50687669) (lf 50687669)) (node (lf 16520780026000) (lf 16385203297294) (lf 16520780026000) (lf 16520780026000)) (node (lf 30729779) (lf 8386823738390578) (lf 30729779) (lf 30729779)))) (node (node (node (lf 18616839) (lf 203023) (lf 18616839) (lf 18616839)) (node (lf 31050257063) (lf 7259544870211600) (lf 31050257063) (lf 31050257063)) (node (lf 17062190623) (lf 6556823522405422) (lf 17062190623) (lf 17062190623)) (node (lf 24422989) (lf 16797534316612) (lf 24422989) (lf 24422989))) (node (node (lf 38083205) (lf 199997) (lf 38083205) (lf 38083205)) (node (lf 6589011471) (lf 6415945641256984) (lf 6589011471) (lf 6589011471)) (node (lf 9816541705) (lf 16517135130678) (lf 9816541705) (lf 9816541705)) (node (lf 29150759) (lf 6626363069977612) (lf 29150759) (lf 29150759))) (node (node (lf 13380115) (lf 201071) (lf 13380115) (lf 13380115)) (node (lf 8527424342803602) (lf 24192247836) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 14919441935) (lf 28487250004) (lf 14919441935) (lf 14919441935)) (node (lf 17074789935) (lf 8175028430464036) (lf 17074789935) (lf 17074789935))) (node (node (lf 5119330265992800268) (lf 24201969716) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8471737907) (lf 12803060560926) (lf 8471737907) (lf 8471737907)) (node (lf 32939281045) (lf 15349719267364) (lf 32939281045) (lf 32939281045)) (node (lf 64342709) (lf 8319479992864828) (lf 64342709) (lf 64342709)))) (node (node (node (lf 9808654857) (lf 213279) (lf 9808654857) (lf 9808654857)) (node (lf 14103629321) (lf 12388866222096) (lf 14103629321) (lf 14103629321)) (node (lf 13219823971486) (lf 8458428896812078) (lf 13219823971486) (lf 13219823971486)) (node (lf 58981) (lf 6624438387743752) (lf 58981) (lf 58981))) (node (node (lf 23526186635) (lf 213321) (lf 23526186635) (lf 23526186635)) (node (lf 14914706959) (lf 7472301445513240) (lf 14914706959) (lf 14914706959)) (node (lf 28104297097) (lf 13769690353728) (lf 28104297097) (lf 28104297097)) (node (lf 32407670473) (lf 6626363338413070) (lf 32407670473) (lf 32407670473))) (node (node (lf 28628560531) (lf 199555) (lf 28628560531) (lf 28628560531)) (node (lf 47539877) (lf 26868748316) (lf 47539877) (lf 47539877)) (node (lf 8389164252630158) (lf 14311926571016) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16455422287022) (lf 16377544466470) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 17055257) (lf 26894712904) (lf 17055257) (lf 17055257)) (node (lf 25684698795) (lf 16513913905182) (lf 25684698795) (lf 25684698795)) (node (lf 111255) (lf 15972892725286) (lf 111255) (lf 111255)) (lf 128747))))) (node (node (node (node (node (lf 5639) (lf 64346845) (lf 5639) (lf 5639)) (node (lf 7614993) (lf 28505325652) (lf 7614993) (lf 7614993)) (node (lf 8809175004832938) (lf 7189591663598632) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114327) (lf 15349720840234) (lf 114327) (lf 114327))) (node (node (lf 22720877191) (lf 199973) (lf 22720877191) (lf 22720877191)) (node (lf 10421727417093156) (lf 7050087903559696) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 8740698673) (lf 14591916025902) (lf 8740698673) (lf 8740698673)) (node (lf 54851) (lf 7328538151626760) (lf 54851) (lf 54851))) (node (node (lf 23529857679) (lf 215373) (lf 23529857679) (lf 23529857679)) (node (lf 23533014671) (lf 14039199553560) (lf 23533014671) (lf 23533014671)) (node (lf 31327621769) (lf 14044574554176) (lf 31327621769) (lf 31327621769)) (node (lf 31332864681) (lf 7331287736023054) (lf 31332864681) (lf 31332864681))) (node (node (lf 28635900549) (lf 213375) (lf 28635900549) (lf 28635900549)) (node (lf 32930883237) (lf 16520084232220) (lf 32930883237) (lf 32930883237)) (node (lf 15187877453) (lf 16247762769928) (lf 15187877453) (lf 15187877453)) (node (lf 15195757105) (lf 7331290957248550) (lf 15195757105) (lf 15195757105)))) (node (node (node (lf 83603) (lf 33342017) (lf 83603) (lf 83603)) (node (lf 85667) (lf 6554757911556112) (lf 85667) (lf 85667)) (node (lf 49641141) (lf 12804396446760) (lf 49641141) (lf 49641141)) (node (lf 56988313) (lf 32002333744) (lf 56988313) (lf 56988313))) (node (node (lf 7048439728771718) (lf 210223) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 10492233332311050) (lf 19360444432) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 11428729413) (lf 13218331787316) (lf 11428729413) (lf 11428729413)) (node (lf 8530729332999330) (lf 6626912288924680) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 4464141) (lf 213335) (lf 4464141) (lf 4464141)) (node (lf 8737021457) (lf 13215362726940) (lf 8737021457) (lf 8737021457)) (node (lf 105037) (lf 14045642004552) (lf 105037) (lf 105037)) (node (lf 62772939) (lf 12939141603348) (lf 62772939) (lf 62772939))) (node (node (lf 41758343) (lf 42778652) (lf 41758343) (lf 41758343)) (node (lf 50163379) (lf 6344753068134430) (lf 50163379) (lf 50163379)) (node (lf 32401366733) (lf 15346760698894) (lf 32401366733) (lf 32401366733)) (node (lf 6633282059200667696) (lf 13494268229680) (lf 6633282059200667696) (lf 6633282059200667696)))) (node (node (node (lf 51712645) (lf 222127) (lf 51712645) (lf 51712645)) (node (lf 60123813) (lf 19360397328) (lf 60123813) (lf 60123813)) (node (lf 17062723119) (lf 22580084776) (lf 17062723119) (lf 17062723119)) (node (lf 114331) (lf 16383604743228) (lf 114331) (lf 114331))) (node (node (lf 53302923) (lf 213303) (lf 53302923) (lf 53302923)) (node (lf 62225061) (lf 10878109891608) (lf 62225061) (lf 62225061)) (node (lf 20746823) (lf 12806275494966) (lf 20746823) (lf 20746823)) (node (lf 64346853) (lf 6624438924614668) (lf 64346853) (lf 64346853))) (node (node (lf 21258769) (lf 201065) (lf 21258769) (lf 21258769)) (node (lf 5516420680164066322) (lf 13217510218780) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31864494733) (lf 16520087920716) (lf 31864494733) (lf 31864494733)) (node (lf 63298253) (lf 6626091413294116) (lf 63298253) (lf 63298253))) (node (node (lf 41760403) (lf 26216558632) (lf 41760403) (lf 41760403)) (node (lf 48059033) (lf 6415946446563358) (lf 48059033) (lf 48059033)) (node (lf 124627) (lf 15348372890644) (lf 124627) (lf 124627)) (node (lf 65922739) (lf 8175856285416508) (lf 65922739) (lf 65922739)))) (node (node (node (lf 43848327) (lf 211225) (lf 43848327) (lf 43848327)) (node (lf 6415535501558918) (lf 6345163505949712) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25954186927) (lf 6768204634420270) (lf 25954186927) (lf 25954186927)) (node (lf 113357) (lf 16798749354088) (lf 113357) (lf 113357))) (node (node (lf 73231) (lf 209815) (lf 73231) (lf 73231)) (node (lf 8468585999) (lf 7471476811786264) (lf 8468585999) (lf 8468585999)) (node (lf 14114132489) (lf 13219137093690) (lf 14114132489) (lf 14114132489)) (node (lf 64872167) (lf 6697968765270028) (lf 64872167) (lf 64872167))) (node (node (lf 47003283) (lf 218023) (lf 47003283) (lf 47003283)) (node (lf 7126927893) (lf 24460684316) (lf 7126927893) (lf 7126927893)) (node (lf 6020685853485730830) (lf 15343269451784) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32409245391) (lf 8175715625236516) (lf 32409245391) (lf 32409245391))) (node (node (lf 25677344399) (lf 26220228662) (lf 25677344399) (lf 25677344399)) (node (lf 8471209515) (lf 13215378997278) (lf 8471209515) (lf 8471209515)) (node (lf 48729) (lf 16385209064484) (lf 48729) (lf 48729)) (node (lf 31780407) (lf 8600955240108094) (lf 31780407) (lf 31780407))))) (node (node (node (node (lf 34315) (lf 33618516156) (lf 34315) (lf 34315)) (node (lf 25442833) (lf 33079331) (lf 25442833) (lf 25442833)) (node (lf 96829) (lf 11979769011240) (lf 96829) (lf 96829)) (node (lf 8670640303869078) (lf 15972893773866) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 20573393541) (lf 208165) (lf 20573393541) (lf 20573393541)) (node (lf 31317118629) (lf 14038125811728) (lf 31317118629) (lf 31317118629)) (node (lf 33343) (lf 16516059815982) (lf 33343) (lf 33343)) (node (lf 124645) (lf 6625950216243208) (lf 124645) (lf 124645))) (node (node (lf 27824823947) (lf 215375) (lf 27824823947) (lf 27824823947)) (node (lf 32123999887) (lf 14588963235864) (lf 32123999887) (lf 32123999887)) (node (lf 8177095005538440) (lf 14182015081536) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16042568028328) (lf 5851895635134484) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14592727393412) (lf 13421542128656) (lf 14592727393412) (lf 14592727393412)) (node (lf 64322229) (lf 16520352668700) (lf 64322229) (lf 64322229)) (node (lf 10892382737) (lf 15344344246284) (lf 10892382737) (lf 10892382737)) (node (lf 29679153) (lf 8597928361883686) (lf 29679153) (lf 29679153)))) (node (node (node (lf 3412485) (lf 29672001) (lf 3412485) (lf 3412485)) (node (lf 13569905189) (lf 10464719286288) (lf 13569905189) (lf 13569905189)) (node (lf 50690741) (lf 13216713310248) (lf 50690741) (lf 50690741)) (node (lf 63059) (lf 15350796683314) (lf 63059) (lf 63059))) (node (node (lf 11278859) (lf 198961) (lf 11278859) (lf 11278859)) (node (lf 61693611) (lf 12389920552984) (lf 61693611) (lf 61693611)) (node (lf 5840189336935760900) (lf 14042957649972) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27576901) (lf 7331286930716680) (lf 27576901) (lf 27576901))) (node (node (lf 6581132809) (lf 210267) (lf 6581132809) (lf 6581132809)) (node (lf 10700453750263824) (lf 16513910193180) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 14649952781) (lf 16519547371592) (lf 14649952781) (lf 14649952781)) (node (lf 8812479994762410) (lf 6697282644239380) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 6564361) (lf 31491612) (lf 6564361) (lf 6564361)) (node (lf 50163367) (lf 11566103679006) (lf 50163367) (lf 50163367)) (node (lf 32401365705) (lf 14525079779342) (lf 32401365705) (lf 32401365705)) (node (lf 32408720081) (lf 16380497262640) (lf 32408720081) (lf 32408720081)))) (node (node (node (lf 43330181) (lf 198925) (lf 43330181) (lf 43330181)) (node (lf 7394316839) (lf 6766276462525456) (lf 7394316839) (lf 7394316839)) (node (lf 17062196791) (lf 22581669928) (lf 17062196791) (lf 17062196791)) (node (lf 128715) (lf 15350799829054) (lf 128715) (lf 128715))) (node (node (lf 10342375949) (lf 220471) (lf 10342375949) (lf 10342375949)) (node (lf 31724754084) (lf 8455814603886616) (lf 31724754084) (lf 31724754084)) (node (lf 52792967) (lf 14043226085430) (lf 52792967) (lf 52792967)) (node (lf 64342693) (lf 6273007517968396) (lf 64342693) (lf 64342693))) (node (node (lf 28089588361) (lf 199021) (lf 28089588361) (lf 28089588361)) (node (lf 25146254995) (lf 23385365532) (lf 25146254995) (lf 25146254995)) (node (lf 8318658068976836) (lf 27681931342) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 121573) (lf 6626366291203108) (lf 121573) (lf 121573))) (node (node (lf 49100427) (lf 23379074083) (lf 49100427) (lf 49100427)) (node (lf 50680473) (lf 6556821374921758) (lf 50680473) (lf 50680473)) (node (lf 15725791765) (lf 15972888006676) (lf 15725791765) (lf 15725791765)) (node (lf 16271067701) (lf 8176268602279996) (lf 16271067701) (lf 16271067701)))) (node (node (node (lf 52240007) (lf 220441) (lf 52240007) (lf 52240007)) (node (lf 8104935922943110) (lf 8456225847008272) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25954180767) (lf 13217518616622) (lf 25954180767) (lf 25954180767)) (node (lf 65119) (lf 5216926054750216) (lf 65119) (lf 65119))) (node (node (lf 6316368399) (lf 202053) (lf 6316368399) (lf 6316368399)) (node (lf 6319525391) (lf 12389939963928) (lf 6319525391) (lf 6319525391)) (node (lf 5912387943877871624) (lf 16517668323386) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 60657319) (lf 8316449893414924) (lf 60657319) (lf 60657319))) (node (node (lf 7121154581) (lf 207221) (lf 7121154581) (lf 7121154581)) (node (lf 15719492133) (lf 24995984412) (lf 15719492133) (lf 15719492133)) (node (lf 32132931271) (lf 15346759126024) (lf 32132931271) (lf 32132931271)) (node (lf 32409231023) (lf 8175853064191012) (lf 32409231023) (lf 32409231023))) (node (node (lf 15281266961550) (lf 26221280314) (lf 15281266961550) (lf 15281266961550)) (node (lf 5660817894048289818) (lf 14589760677918) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 42519) (lf 29974093862) (lf 42519) (lf 42519)) (lf 33215335606)))) (node (node (node (node (lf 75397) (lf 32811104444) (lf 75397) (lf 75397)) (node (lf 25461273) (lf 32263434352) (lf 25461273) (lf 25461273)) (node (lf 8740170269) (lf 8456641385097256) (lf 8740170269) (lf 8740170269)) (node (lf 23374361) (lf 28369254448) (lf 23374361) (lf 23374361))) (node (node (lf 27022135941) (lf 208167) (lf 27022135941) (lf 27022135941)) (node (lf 44386953) (lf 14587881629712) (lf 44386953) (lf 44386953)) (node (lf 33329) (lf 12531137014836) (lf 33329) (lf 33329)) (node (lf 124647) (lf 6626087655197704) (lf 124647) (lf 124647))) (node (node (lf 6132957785691270) (lf 203089) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32128196239) (lf 16513107025944) (lf 32128196239) (lf 32128196239)) (node (lf 104011) (lf 14594331945024) (lf 104011) (lf 104011)) (node (lf 29153899) (lf 6696320571557908) (lf 29153899) (lf 29153899))) (node (node (lf 14430743) (lf 12391423174680) (lf 14430743) (lf 14430743)) (node (lf 32932981413) (lf 28487231516) (lf 32932981413) (lf 32932981413)) (node (lf 15187876425) (lf 15348370793484) (lf 15187876425) (lf 15187876425)) (node (lf 15195230769) (lf 6909079025907754) (lf 15195230769) (lf 15195230769)))) (node (node (node (lf 9705989) (lf 201987) (lf 9705989) (lf 9705989)) (node (lf 10280713976038404) (lf 11976528377872) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740697655) (lf 14041347037224) (lf 8740697655) (lf 8740697655)) (node (lf 6237280849675981850) (lf 15349993995324) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 37558923) (lf 208177) (lf 37558923) (lf 37558923)) (node (lf 8245948290253962) (lf 16513104885784) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 30791801541) (lf 14592713467956) (lf 30791801541) (lf 30791801541)) (node (lf 28625445) (lf 8597924335351816) (lf 28625445) (lf 28625445))) (node (node (lf 4463113) (lf 221531) (lf 4463113) (lf 4463113)) (node (lf 5480322201191731216) (lf 12804386476060) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 5984586550283113484) (lf 8458432923343948) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 25028547102796) (lf 8175713477752852) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 40185481) (lf 13426109218846) (lf 40185481) (lf 40185481)) (node (lf 64843431) (lf 6345165384997918) (lf 64843431) (lf 64843431)) (node (lf 16520780028104) (lf 15352397864974) (lf 16520780028104) (lf 16520780028104)) (node (lf 32408981712) (lf 16386402865200) (lf 32408981712) (lf 32408981712)))) (node (node (node (lf 69127) (lf 206093) (lf 69127) (lf 69127)) (node (lf 5299825683971458054) (lf 10877037722640) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8470158879) (lf 8456642190403630) (lf 8470158879) (lf 8470158879)) (node (lf 113245) (lf 16385215880254) (lf 113245) (lf 113245))) (node (node (lf 38083211) (lf 219451) (lf 38083211) (lf 38083211)) (node (lf 89647) (lf 11977615236120) (lf 89647) (lf 89647)) (node (lf 8106588688450694) (lf 24459132982) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577895) (lf 6626088192068620) (lf 27577895) (lf 27577895))) (node (node (lf 27955371144) (lf 207213) (lf 27955371144) (lf 27955371144)) (node (lf 8527424343074466) (lf 24184383516) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8318657665534092) (lf 28487237716) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 17075330607) (lf 15964957597732) (lf 17075330607) (lf 17075330607))) (node (node (lf 16005653) (lf 23396675630) (lf 16005653) (lf 16005653)) (node (lf 25817600152) (lf 12528184224798) (lf 25817600152) (lf 25817600152)) (node (lf 6128982939130169364) (lf 29973569572) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 64349909) (lf 8317830725410876) (lf 64349909) (lf 64349909)))) (node (node (node (lf 70153) (lf 218397) (lf 70153) (lf 70153)) (node (lf 14103629349) (lf 12388858357776) (lf 14103629349) (lf 14103629349)) (node (lf 25683648159) (lf 14042158635054) (lf 25683648159) (lf 25683648159)) (node (lf 49745) (lf 7327988395808776) (lf 49745) (lf 49745))) (node (node (lf 4865508142411944966) (lf 197959) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14910510607) (lf 12802248963096) (lf 14910510607) (lf 14910510607)) (node (lf 31325523593) (lf 16517672001594) (lf 31325523593) (lf 31325523593)) (node (lf 16267907625) (lf 6695220254615566) (lf 16267907625) (lf 16267907625))) (node (node (lf 4973805503337735172) (lf 214393) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 10844766129644564) (lf 16518473613340) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 8389164252632262) (lf 14525078206472) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8460704723606702) (lf 12941557522470) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 17055261) (lf 26222850112) (lf 17055261) (lf 17055261)) (node (lf 25416263339) (lf 21237907486) (lf 25416263339) (lf 25416263339)) (node (lf 114393) (lf 15349988228134) (lf 114393) (lf 114393)) (lf 33355371)))) (node (node (node (node (lf 75399) (lf 33354337) (lf 75399) (lf 75399)) (node (lf 20003) (lf 5569595485728784) (lf 20003) (lf 20003)) (node (lf 21723557160988) (lf 12529518537768) (lf 21723557160988) (lf 21723557160988)) (node (lf 31765065) (lf 29981968432) (lf 31765065) (lf 31765065))) (node (node (lf 5921439234722948) (lf 203051) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 15965644998792) (lf 19358859280) (lf 15965644998792) (lf 15965644998792)) (node (lf 101059) (lf 12806014923828) (lf 101059) (lf 101059)) (node (lf 120515) (lf 7330049980126216) (lf 120515) (lf 120515))) (node (node (lf 7259959083474566) (lf 217429) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 16380782793870) (lf 11978407427100) (lf 16380782793870) (lf 16380782793870)) (node (lf 53843595) (lf 16518475735104) (lf 53843595) (lf 53843595)) (node (lf 28087851) (lf 6626089265810452) (lf 28087851) (lf 28087851))) (node (node (lf 41759383) (lf 26212367384) (lf 41759383) (lf 41759383)) (node (lf 10911423350197270) (lf 32243769372) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 15192072777) (lf 15972885909516) (lf 15192072777) (lf 15192072777)) (node (lf 29676113) (lf 8386822664648746) (lf 29676113) (lf 29676113)))) (node (node (node (lf 18106885) (lf 207763) (lf 18106885) (lf 18106885)) (node (lf 44386949) (lf 14038120544272) (lf 44386949) (lf 44386949)) (node (lf 8740695599) (lf 8458428091505704) (lf 8740695599) (lf 8740695599)) (node (lf 128733) (lf 15971287879740) (lf 128733) (lf 128733))) (node (node (lf 40705675) (lf 214325) (lf 40705675) (lf 40705675)) (node (lf 49632909) (lf 6344065068055576) (lf 49632909) (lf 49632909)) (node (lf 8036082504795268) (lf 16516865122356) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62247653) (lf 8317823746088968) (lf 62247653) (lf 62247653))) (node (node (lf 10884489741) (lf 202083) (lf 10884489741) (lf 10884489741)) (node (lf 15449483827) (lf 22580056092) (lf 15449483827) (lf 15449483827)) (node (lf 31863445189) (lf 16520084242508) (lf 31863445189) (lf 31863445189)) (node (lf 121579) (lf 8598063384919060) (lf 121579) (lf 121579))) (node (node (lf 14863981684872) (lf 22591356968) (lf 14863981684872) (lf 14863981684872)) (node (lf 48065193) (lf 7259959066123294) (lf 48065193) (lf 48065193)) (node (lf 16520779501712) (lf 15346493835284) (lf 16520779501712) (lf 16520779501712)) (node (lf 64875251) (lf 8597929972496434) (lf 64875251) (lf 64875251)))) (node (node (node (lf 10231303) (lf 198933) (lf 10231303) (lf 10231303)) (node (lf 24606232199) (lf 11564224630800) (lf 24606232199) (lf 24606232199)) (node (lf 5730834862954798110) (lf 6767929756511278) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 24422941) (lf 16247781644368) (lf 24422941) (lf 24422941))) (node (node (lf 27552717445) (lf 203069) (lf 27552717445) (lf 27552717445)) (node (lf 14911036971) (lf 6556683130660888) (lf 14911036971) (lf 14911036971)) (node (lf 14112034313) (lf 7050093540704314) (lf 14112034313) (lf 14112034313)) (node (lf 62771943) (lf 12938067861516) (lf 62771943) (lf 62771943))) (node (node (lf 39660179) (lf 204143) (lf 39660179) (lf 39660179)) (node (lf 92725) (lf 12806265531420) (lf 92725) (lf 92725)) (node (lf 14918915655) (lf 32243769440) (lf 14918915655) (lf 14918915655)) (node (lf 6597710796861000750) (lf 8597240898675748) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 81439) (lf 26219692084) (lf 81439) (lf 81439)) (node (lf 8471737899) (lf 12803062133790) (lf 8471737899) (lf 8471737899)) (node (lf 8600134121530564) (lf 15349987703844) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64334517) (lf 8389848737566780) (lf 64334517) (lf 64334517)))) (node (node (node (lf 4757210232804084740) (lf 215327) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6587435529) (lf 12526297312272) (lf 6587435529) (lf 6587435529)) (node (lf 13219823967390) (lf 14179597589550) (lf 13219823967390) (lf 13219823967390)) (node (lf 51779) (lf 7328125834763272) (lf 51779) (lf 51779))) (node (node (lf 27821153931) (lf 214345) (lf 27821153931) (lf 27821153931)) (node (lf 5442533085787212814) (lf 13214565826584) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 31329718981) (lf 13769696645184) (lf 31329718981) (lf 31329718981)) (node (lf 32407670441) (lf 12938336296974) (lf 32407670441) (lf 32407670441))) (node (node (lf 28635900563) (lf 201607) (lf 28635900563) (lf 28635900563)) (node (lf 47539861) (lf 16519547359260) (lf 47539861) (lf 47539861)) (node (lf 8389164117101710) (lf 14527762571272) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 123505) (lf 6626916315456550) (lf 123505) (lf 123505))) (node (node (lf 25443865) (lf 27431583820) (lf 25443865) (lf 25443865)) (node (lf 25684694683) (lf 21239492638) (lf 25684694683) (lf 25684694683)) (node (lf 108231) (lf 16247770634278) (lf 108231) (lf 108231)) (lf 128699))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7618f8214585321ab9d3275e87361d3a0b5833d80e154882213887b61af9d4611286aa1cd851614c874e74c9d7a82ddd7236b8f2e170a0b6198608f4be9121603c43e74c85161109d3e15e883b06a980e76145531af883a751844a1548d96125858e164857a00b809e7579cee74f9d0e1b886c60ed9d867548f821aca086823a081154c6be20ea0c675d893a1129d7e06a9d86359a0aa6039d3e833849601680960279cee743815e297a04e2ac8551833c83a06a9d866039d3e82a9d7e35986be8319d76751844a3478d8a75e8f2e8339cee1629d5e1b286e27549d0e8009fde4a7a086418913682060cf0578a5e8128551831c44a0298da212560ab06a9d8675f8e3274f980f75f86be751844a15c85767579cee1b286e27549d0e02782c61258d1e3628da27f786b675e9d762a987521d385562979d326039d7106add7e1af9d461128d9e125802e00d805a02580a60279cee75d8aa67438a5e82281aa38a8e2e38c9d8274f857275786c67548f8281786b235387fa155875236f9d7274c9d7a603c4f6170980d822dd7e7518efe3cb9fe275e907f36f8e1906add7e35a8a5e24e8d9e39a92a64ab907241f91de42b895e2e582ea06a815e74f857275786c68119d5120ee0aa20e9d5213886be751851614c9d3275e8dae120847e822857215e85767579d7e1b186ca3558f2e7439d86833a0c6005893a34384aa75d91228089062834ca4e4a78e69833cd0a19f84a6832d122418929e39960c7751853275e9d7e3cb9d5e1459d3236b84e283184a6448906282760c7751853275e9d7e3cb8d56757851674c8dae138873a75ca09e418912249e8d1238a8e2e760a0c212a80be73f60c314c844a060861615b88022ec609f457a09d822c53275e851674c8dae82a883a75484e274fa07e820867e44e906a44984aa005a08a75f8d564a1608b1459d3214c9d7a36b84e282a9d3e820913a41a912612a800e00091364189d4616385927579cee427a08a09e81a5822d1b6457a08a20b819e19760bf3bfa09d82ed01275f60b745984a682cd07244a52878288e324528d12421928582bd01276160ab20e9d5245a851638960a739a9a0b2938a5e8089d7545ac5ae1af9d46112a0a675c851614c9d3217285c67609cfe394818215b87ea200848211f857675786c61b29d0e761857a2ecdcee7579d7a7519afe6c19d7e2ec8f2e24891692ecc8d20ac8f723ba822e34b8dce0358bb23f0516b75f8f724098cce8089a0a2979d75441d16a4b091052eccbb22ee8c1e28789420378aea37489ad829dd46170851674c60a338c854946ec74e75c483b20e9d0e13886be751844a46e9d3e145853281f9d323899d7a1cda08236b9fde44d913a44f8f763e0906241a9072761915e449927e35684aa0058d1238c9d7e1639d5e3d0a09f2488661821dd3e7518e2616d877275c607f74f84e282151bb20e9d0e0b1809e1af844a81f91ba1aa607f15e9d7e15c9d5e0b1809e1389d4611287fa1589d72243a07e350805602b851614c9d3275e85c236b8f2e12aa09b198a09744892fa457607f0b1809e1af844a7f791bb1e3831120ec4e21af9d4681f9d3e15c857a15d9d5e75f9cee0ed86e2761851614c9d3275e8f2e82587fa75c85c22438662458906a46e8839825cf827579d4611286ae1d3878675c890e5b4607f1509d4614585323899d7a81f9d7e38c8d563cb854a824d136418929e800607f751858e1649d5e73b83b681fa08f44d906246da08b2498839821c51614c9d323899d7a36b84a6449906a44ea08381f854a73b8e321649d7d81fc15e151607b449a0774bf913981cc2ba1a1606f0ed815e20c85462ac91b581ac93e0298da225f606724f80a63688981432d07e4324ab34be91352a9cab231e8aa5818d2e2477605f3e086b5816d2a6815d2e2444605335b807611d604f42791d606a82ea257604b39a91364be929d43fc44202f85de12a50f74c290f508fcbea43f92f2494423b08e803a08f60473e0870e3f060437489d5e1b69d0d80fc0b636b84a980ec182391856d80dcdd63908ef9480d2ce4804e2774c9d4616c9d3d388ce263458e21749c4f61399d25804cce6804602f184a02d80cc9fe2788c1d80bce523bb5c3b70f9c3a307602b2409bbd3e1cc1e32a8f863f760270e4805554ad52a07a94dd28ac99a26784dd287ca2a2fc8a1d808c93e2ee8d9a261601f3938e4a32a601b4c09235489da1620b9965299ca32299508b4229225805cffe155885620560132658af9803cffe40a600b28d8a9d801c79e5d94ef7394856d3bccef634a8ef1203c38620a87d9202c80e3298809800ce323995fff0d2838e0f85ffb18a84dd3a6cd823854e7b39e8e9a3535ff739f8e9e3535ff30e583d57fbc67a1d15feb0cb82e60d85fe70df81321e84c5731597ca68d83fe5804c577f997ee0fe96252f3cb822f38c562ea5fe710b840a5635fe37609d7e3c39d4505ec17205e8ca917ac44217a87be1525fdf0b186b17f6c43a11b5fd702481c9) (ReplayFast.packedGroup 6 0x42fc49214c9d7a7519d823c5851674c8bb21ed916a06a857215e85767579d7e8278f6673b90be75487ba75c861673f92d30a9825253c50bf06a849214c9d7a7518f164f08e2e35587b61459d3210f844a42f890e6559d723dd874e1ab50bf124853275e8d56138a04e7514bb32ec9d521be90be4b4857a82752d31248bb275486fa42f853275e9d467608f1606a857a1558f6664d50bf2ec9d521be84921459d3242f94ce4b460a775794eb2438835533dcfe06a9d4615d855673b82a609494e94b4c5765ac50bf1be84921459d3206a9d4611281821878ef615d87fa73b9d72170909f0ac827a5334bb3124853275e851674c8dae138844a83790be2ec9062448a0b615e85765aca09e427a0de42f8492138851674c853275e8dae2ec9062448a0b615ea09e39485765aca0a61ce9d7220092d1827dd46124853275e9d7e3cb851674c81aa7608f6617298ad5acdcee06a9d4673f82a609485c653352d3124853215e8f724b450c343092e246f52d3751849214c9d7a1459d3283790be15e9d7e3cb857215d847e120a0a61ce9d7210f81aa4b4a0c27618f7a1a482b640a8cca0c752d373b9d5e74383b65ac50bf124851674c843e06a87261c89d867438f7a0ae86912ecd2d2124851674ca0a61ce9d721cda0de14c9d7a10f84e206a9d46120847e15c857a15d847a7579d7e73b8f2e35590be743a09e16b916a17185ca20085621599cfe7608bb27618f7a1a48faa0ad8b960c760a7837849214c9d7a1459d3236b843e13881aa751868a81c868633e8d0a3de9d0e0049d8602784ae448857a15d906275f9cee4a78f2e82960df12484e21459d3214c9d7a36b9172418929e4a29d4615e857675f9cee3cb8d5637d89b239c8a4e297a06a75d50bf46d90be0ae83b601a82ee20c835a24287a582dc43e16b84a612a873a02f9d721859cfd4b7ce5632a50df4b892a519be09619b50cb0999cfd41dcb962e79d762a4c93e29fca9a261472f3118bc5154ca9229f8ca9124c72e7578492761855200b805a0259cee0299d76027907674350ab4be917141dcb9e35c83b606a9d461129076210883e24387b675c90aa40b82ba75486fa1d386a942ac44a3dd8f7a75486fa1d386b141dcb9e46f91c241c907643090aa0bc801a82d508f42390dd154c72e1248552407502f3ea82f243292dd154d02e743872e757849276181aa1128d96125857a1be9d3e1549d5211087c23de82ba1a4a08245d92e244f60ab3ea8a4e82a595738b8daa3998d124a792fa49e502f112872283184963628d9675e8a1e3dc902d60bc62675c502f75f9d463cb872206a995660b8dee65f501f4078c7e40b60db1889cfd835cdca38660b709e81a182acb962e7898675d609324f8985822c0e630751e324e895e3ea91e24b092d9821ca4e072604f3998662475d6aa4a8472f1c584927619d468319d7635c872e3628d9675e9d7e3cb858a73b857274f855220ece32110815e29788391cbc492761a0c675d8d7224e844a1258572162858e016809e74f855273b9d7e74384420578e322978b9e153895e44d92fa4754493124872e15c9d5d812c0da135580f42896ab4bf916145ac5ae751844a17285c67609cfe427c1823bd48e313384d200e8d2a15b472f1248576367857a11288e273b9d7e06a80a6122809e75d8aa67438a5e0ed96a9124cd9e11284921cb85a602588e31c984951cbdd3e1249d7e38c8d9e8228552110872e162a0c673b9d760578a5e35a883b812854d124dd3e367844a1639d5e12487b61f09d521c3a05e00b8495124c726124455374f9d4638985ba15480da73f44931649cee1639d5e74f844236781aa751844a12580260279d0e154a06e124890a24398266009d7223887a1154dd3e751844a16b8e2616f84d63759d81124c59273b858e757809e74383b6016815e11081aa751a08281b9136195906242781a106ac44a1af980e15487b645a8492125802e20e9d8606aa05e15e858e7549d3e1f09d5d20ec6be45a844a12484960279d0e0259cee016802e8319d7624e980e15487b635c86d61b89d5275786aa15c858e8219d3e75fa0aa0578a5e1538ab2813449345a980e154844a365883a74f849273b858a75787c28359d51124d16a365883a74f9d463629d7a75f8f2e3679d8682a84923548d161afa0c675d893a603844a01c815e2978e6a4a792a6418907244d91de153895e16b8e262e58b9e1359d0e00f831d45ad80e1549d46112916a74fa0b6754851614c8e2675ea0d6757858a1639cee75f815e38c8d563cba09215360d71ed86be1ef9d721d386ae1aa8f820b19d861b89d0d82dd16a74f980e154867a1f09d5e162858e73b9d7e0578e32682607b26c8981682dd3e138851614c9d323899d7a36b84a681e854d45ac47e138980e1549d4615e857215d9d7e7579cee82d9d521b1916a1b2867a7439d8614585326829d3275e8dae1298d563cb912e833ce72421d0864ac60b7603855220884e21ed86be751844a83382c674386e2)) (q (ReplayFast.packedGroup 6 0x2f9d8273f846e153910e74f92fe394861e060916215b87ee757890e1988efe3ba42b774c9d4611582b61aa86b23e09d860059d2235d87b610e855274f87fa1fb9d72757890e1b7928611a455344d91221528546340800e12a44731ed87fa53a9d710bcc7b60059d2210ea0a274f87fa1fba0a675c42b744d9d461158016748843a00b80520ad82ce0b282c6743807638a93961ab8d1e3dd8f8e3e28f827618d761b9847244491164b892c24a990c64b693c20bc9d5e1609d7e3ea80167488d766bf9b062e58b9e75d8982261a0322939d7a3cb8e690bcc01674886e635d82f275fa0aa39b42f30059d221b980766bf9b061619cee0ed82f22e58b9e75d855226153c30059d2201d843a1b98d7611c91164b092da44d9d4674f854e0579cee4f0859e41d8fa94f0c016748807610e86e635d847244492e24a985964e6dd7e3cda0014e5c7b60059d22743807610e854a74f87fa1fb9d72757a042243846644492e246f83ae20c4e2b0059d220b19d0e01d91364489d32751843a33d8d0212984aa00380be73f8e2a1ed909e74f87fa1fb9d72757a04224384724a1d1124b891be20d509f10e854538accf60059d220b19d0e01d82ca0b38046751845610e9b061ab8d1e34b8f8a3e09d861b9847244492e246f8e2a75f928614f980260991ba74f8e3a760862e75c889a0f5974d38ace2a38c909e4a2c56e74f52870059d221b98e2a6bf9b064a1856e74f8e3a7608f523bb8aea3078e1680c8c4675d8b9e62952870059d2201d843a33d847244492e246f9b0646e9d3e38e9d82151862e75c889a22783d65e651bb185858675c858273b9d5e0ed890e210509f38c8e2e74f861e76050730059d2210e87361d49d3213984a541ac7021d582ca1ac50633bf8e19400cc463074d0f35f8e19156c55a75d483b03984d9156c01674886ce1b49d0e7618493028a02111fc6be11380167489d5e81086c21b79d5276187523e09fdd005c4921458015007c54e0078d110e7d2e24a441ab0e7839a0154017751847e757892211f9d5e12484e21569d3e74c8e2614c9d7a36b81aa42f90624579d4619786623c58f2e7609d7e1649cee42782520059cfe18b9d71163cf42198447f12484e21569d3e74c8e2614c9d7a36b81aa42f90624a7928a751858e1629d7e73b8f2e355883a37d8e6a75d89b2293a06906ac55a74f8e3a7608e3275f8d0e4009d32124853275e8dae3898442138858e1649d5e73b815e427801675c862e73f80be43f912646e906a0ad82c64199071005c49211f90021be9d3214c9d7a36b80161568e2674f844213881aa751844a1ef890e820a07e81b913a1cd9d0e41a82c67f7912635084aa02b8055427dcee40086fa1568e2606a909e751500374c9d5212484e21569d3e1108e2614c9d7a36b900244e906a44984a61ce9d7243f9cfe44d90624579d464e5862e7608f161988666248827a4a15397124847a11f855a3899d3e1109d32138853275e8dae754900244e906a44984aa02b800e00581aa11293c24e69d5e01587c2628839a53350031568e261569d3e110a08240087c20579287757858a73b50bf110912244d84aa003854d428d2fe4285073008806a743401774c849242f855a38981560059d52400913e41c917644e906a4ae912644d90624a2915e4e59d3274f844212484e206a9d4612984aa43f87361ce801273f9d72086853218b9d7a7608f1638e8ebe198890a23e87b61a48cfa4108df149fd30a4b950031569d3e110a08215387c238c9d5e1639d7d005c1561568e2674c9d3e110849213892865a1801675f85a638c816e1539cfe05fd13e82c90fd005d6864a19d5e124847a1209396055804a011802a1568e2674c9d3e11084e21129afe6c191ba12984aa43f87360059cfe1aa86b2061817e1ed90022058f763e08caa151862e761913e760907238e927e3448d7275d8552332898546ec49211e855a74f8442112912641a913a46e568774c90be12452871248156011855a3899d3e110858e75f8e32153913a41a91264a1873668252871639d7e124847a1568e2674c9d3e138844a1aa86b21ed8f763e09d8635990be11084aa00592854e5c156011855a3899d3274f844212481aa112847a4e5853275e8dae5a196b2757858e75f8e32355854e682913e1cd90721ac927e3dd8d115acd686124847a011855a3899d3e110844a5ac91bb82087b61ef91ba1aa56b3124853275e855a38981aa11e84e27519136418915e82f8f4262b5687124847a055855a3899d3e06a9d524f09d5e1f098a20e794cf3ff88194f0c49214c9d7a11e855a3899d3e11084e206a9d46162858e73b9d7e38c8f2e355854e44d9062457929e1998e6a067968545acd3a3ba50bf36b853275e4bb31748661156c4921389d46112851614c9d3275e843e36b8bb21ed916a42f8e5215c85767579cee156856e186861e75c9cfe24380be09484aa44892fa457865d156c5764f084921459d3215681825ac50bf124847a42f53c311e8491) (ReplayFast.packedGroup 6 0x35d84764468e1e49c89b280c91e675d893a2e78959030dd460059d2200784e674c84e21d484561409d7a37284da0369cfe03880e6010803e13485ae10e9afe6c187b603086b21af86fe1c09d0e761807635d81a274f847615a910a4448d4e4be92e235f913646f82f275f41a310e8162151913e4b8911211d40c33478f8a1a88c1e1ea8c4e387401f75184560059d2210e80c21d481a21ed880616b83b674f81f21f18fa61369d5e14986f62e687f675e87ee3508f761a98f8276188f244292fa44d927a427801e0589d8218a9cfd23cc016748843a6bf9b0611a846e1b9805a01f806e743805675d9cee05e8bb60c747ef0059d2216b845610e9fde23c9d0e760807618a846e73f910a05892fa44d85451f1c0167488d2e3758dca7609d7a35888f107cc7b66bf9b06009803e03980e203687c673f8f8a3e086a230781f276143b775180c2068880616b861218287ee7609d7275783b63bf9fe23c59d7a35f852683548071ed8752115801674888061f184ce13785263759d7a7608d623c588f274f87ee1fe9d5e75c85d20ed48f31158016748843a16f8e3a152913e4b8911211a846e1af80767f79d0d1f1c7b61d484560059d2200f80da1ac9cfe1af86f675787c6442910e44492fa4bf92e244d916246f88f274f8e6f16e8e27058909d23cc7fa75c85ce24382f21979d7e094858673b48071ed87521159afe6c18d2e1a98f8a3e086a21379d8600980e603880da3079cfe07c9d3e1fb87fa201847e75c83e217383c25db41f30059d2235d843a16e8162151913e4b8911211a86e674383760c441a3030875275184560059d2210e8e260688e6e418856e74f906a34b8f763e084de1349d8600f80ae036852635d86aa73f9d7a1af86f61e4816211a9d5e442910e4be92fe44d90b649e9162427801e1ef9d8275ca0be23c8eee0ef8ab607c506b115875238986ae1ae86f600f9d5e13384de14987923759d7a7608f160ed88f675c50631158d2a34e84de00f86b939bdd460308752389845646e906a00f80da12d86aa1ae9cfe1bd8d1e75787c644292fa44d907674f860a39b9d7241883b546edd46030875238984560059d2210e8d2e3758dca1ab9d8275e8e6e1af86f63c58d6274f846a75783b64429d724be862244d9cfe41dc16238f506b75180c21d48e261158016748843a6c184da1499d7a3588e6e74f8fa675786f61ab86aa3dd8f820b382ca0b19d8674380761b98466442910e4be92fe44d927a458801e760862618a9d720f89cfe058909e163887621b978d007ce3a36a801d3e9c75211587c644292fa44d8e3e0589cfe7fe86227609d7217ace3a17a4e6f75e9d4603087523898612183860a7609d723c58e6e0ed9d5d39bdd7a7519d823c59cfe115801674886f61ab86aa3e082c67619d0e160857e1b98f664b49ced0edc7c6243910e5aa8661068c75238984560059d2200e804605586aa1ae86fe1bd8d2e7439d5e13780761f1910a44492fa4b891364298e3e74f860e05d9cfe73b83b60684e3f0059d2210e854e4278e3a1ef982e7604e2711585ae389803a01184de34b86b9389c5ae1158e26137803e03686ba73f8d3a16e9289389c5ae34a8dd615b9d8216f9d3d030dd461159d3203085ae1718e2617285c273f9d8275c818239487fa15b40c374c84560059d2210e9afe6c180c24be910a1f19d5e1bd8b9a11b805a000800601f807601b9d767439cee24f82c60c4831e0dd836a2ed8e3e3478f8e3e2817a307805626780de25f8a8232a87f20e886aa1d383dd38fc2c61158016748843a7f786b61cd87b61fb84a274f912681d85452e6c0167488d7676180167488a7f35ba0b9261c2c60c747c70059d2210e881e0ad9d861c08f821f19d7e35b846a11ba04201f9d763668bba3f047c71158f8241a87020059d2210e9afe6c18d8e11c846611ba04235e8d627f79d7675e875a24f80a22eea03226044733638016748805a01f807601b9d767439cee24f8bba29f42b710e8d761b78469030dd3275186761158016748843a448913626182b61af86fe1bd87027439d5e761807611991124b892a611c8e6e74f85521f287be1f191ba0059d2210e807611991164b092da35d9b026be90761538d023428e3e12984aa3e98faa0308fce2e6874631b918e4c0926141dc0167488d7610e800e05784aa73b8d0636b8faa75e8b9e35f9d76026907546ec0167488d764e69d4539bc016748843a01d846644492e24a98d7639b8e52391907139bc016748843a7519d5e01d846644492e246f90a639b9cee0ed81a273f818215b91ba16a4e6f0059d2210e9d4601d846644592c24b691124b892a644392fe4588d7605d856e1619d7e41c861a1879d7273f890e02f865e12a82463408d0639b8faa2938b9e072809a75d507375f9d827f88e2b38b8e65068c15a09481a111cc016748843a7519d0e01d846644492e246f9d321ed855211c9d3d261d13644884560059d2210e873641c874e1288da633c8d0236e9d72000800e))) (q (q (ReplayFast.packedGroup 6 0x4048695163c91a163469722f9d320079d520059d221b49d8607b9d461a58dca1498d8238691e63da46970059d2275f8d6e0079d521b49d861b39d0e11c9d4610e9d7a1408f2e23092e244491764a4846e016800a01f869675d8d0624f8d9a2eea07a37d48c37519d7e75e8f2e0059d22140846275c85ae459891a19848bf0079d521189d721ce801674886c275786d27619d4616b891a82e84e635b8f3627886624b8916507bdd461189d7224581ed201dd460059d22139801e754846275c873a11c85ae10e927a44292fa448917212880121a147cf42a9109117d11611d41ef11c9d461189d7216b801e7548016748843a07b9cfe1179d3218a860e7609d3e38e854a44e92fe458865e19a84e21408efe1f3445f1ce84e619791664b8845e27847cf75e9fe2156cdca343455311d800a1a441ef75185ae0059d2207b865e19a84e213985023bf9d3275e8dca3cd8d0e75f41ef1548472751846275c85ae0059d22459915e4b892fa44490b6472927a13884e61409d3275e844e37283c223088be40c873676084da18480ae74f816207b455311c846275c85ae0079d520059d221b49d860f0855245792fa44d91ca23088be40c873a7609d321848e2674f455375185ae0059d22197866a13884e61408efe3c79d3275e9d82375847f3608e1911cdd461189d7216b801e75487ce1ee9d3e7578472184860e7609cfe11f9cee0a982521569fe2154890a216866a3da915e0f0903253c92fa19e91ca23145531189d720079d521f39d3e11c8612760860e11f9d460059d2273b9cfe094855a75f8e2e35b9fe216b85521a0c66a45892fe4a88e65154c016748846211c9d720079d521f39d3e183847e0a99d4673b9cfe0948552138850275e8dca1569d7e35b815a01b845216b843a21d887a1a084da1e880ae1af81ee11da05642e468375f8dca73b9afe6c1876a1db858275d8aa62979525160cd8680c8e1d156dd720079d521f39d3e1ee858275745531189d720079d521f39d3e11f9cee0059d2201b87ba757843a154846e35b858275f4553751846275c801e75487ce74f84721839cfe11f9cee09486121ee9d5e16b910e4bf916219985827f8447f1189d720079d521f39d3e1ee857e75744731189d720079d521f39d3e1ee9d5e75185ae0059d2210e9d321ce84e611c9cfe1879d8236e84a644892fa442847e15f9ced11fc01674884e60079d5210e806e49e846e1b48d6e82e9d8511cdd460059d2274c84e60079d521189d721ce87ba75787ce74f85ae10e80be128912244992fa4bf910a419927a1a0857e73b806e056846e33f8021117ccfa33c843a44a9176129845e1a2446311c846274f44731548016748860a75184e674c44631548016748843a11892e244f9d461399d32189862241d4463118917644485521388016748843a75184e674c86261889d8273f906a45291ce4ac90720079d520059d2210e847276186d23de8476002806e1a49cee1f0859675744731d78016748843a11c84761af847e24c87a1118d17615484e20079d520059d2210e8cfa35d845e761846274382ba1a386921cd87c275789321c787a1118c0167488d767618d6e75f8d7a75d85521188cf616b843a028a0222938a9a73b815e153914649c90ae0699d46154801674884e6094a0da74c45530079d520059d2210e855274c860a189862274f9d8273f8e3a41a913e45292e247391124ac927a1b486c27619d5e29f801e7548016748927a1b49d861b39d0e10e846e016807e11c9d7675f9fe28088a4e39a455316b801e7548016748843a1569d3e4a29d7e35b8e3220186be1b386d27439d86154867a27892e244f854e001800e11b83b612849e310e911244a846e00084a1154c0167488d6e10e9afe6c1a0a2154913e4be92e2442912a11b805a000807e01b84aa1289d7673b8da636b873624f8d9a2eea0222a59d7a26083222a0831e27f89e20da82c23e1528b4b4928a75752d30079d520059d221b088054a2c01e754801674888061b4a0ad201c55a74f8016748927a418910a73f92fa18b8806760455b0079d521869d8236ea0b644892fa4a7910a760801e7548016748843a49e86d21b09d86757901275f9fe235b8e2e39a846e293807e156527b0059d2210e846611a805a01f807601b8d6e35d9d767439cee75f9d862a6a021479c62a43251c35aa910d46ecdd63ba50bf0628ca9201ce3a20150777609cfe41ace3a17b8162153506302f85de10e906212a8cf2340846a1f188f1418c43a44891264be92fe442913a11a8cf623c4fa708b80d63074f8b4b091c13ddc41e5584eef566841e5554bb710594bd2e6cdbe3ba48f305885de15348071788dba42f47f703984d51fbc93a297895d1f1cab244246a311587023e086b115ad27247943b782391090bcd0323af41f33c08e29068cf0265540c32678055007c4560059d2210e9afe6c19d4600784e2139850274c9d7a1d48dca136803e03880c21aa86ba1af86fe1c08d1e3e29d0e7618076) (ReplayFast.packedGroup 6 0x3368ac9119c43a11951b347491b1461d1d2461525b49d925947cd27647c50ef49d90ed41bd2e241b50974b89095476d2fe476510f4bf910d49bd2fe4a852134b3921144cd2ce44c524f4bc924d49ad2f24bb517f4bc917d494d302494520b4c09209495d30a49551a34c291a1453d30a45351cf47392c5499d1ce4a651eb47391e9420d272420509b49c9099431d2c243149934be8991498d2fa4ad51cb4be91c9344d2823444c6f49b8c6d497d26631b525b49a8c6d495d25e31b52534988c6d2fad2562fa524f4948be947cd25a2fa51ef4938be9264d1ee264508347c8991008d082008506f41b802112bc43e12b47571c08f820b287561ac509f3118cc64275b030cf83d5259ccca25954f331394f141cc45641c506b11090696bfc44e8125afb114a039682cd9e8115957115a05d28ac44e28a5937375a02d3bdc4523bd4497112849525dc93e25d498324f89813e4cb8e3e442d32e482d1136c44e13644df11384dd135c44e13544d311384d1133c44e1334bcb2e18bc92f0cb862f04a4b2518a4925ec93e25e497f24f897d2bccce62bc49af25089ad15bc45215b4af73398af52bbcce62bb4afb3398af92bfcce62bf46b711586b51aec4561ae46b311586b11aac4561aa46af11586ad62bc4567f743df33a83dd0f4ccea0f443d733a83d5629ccea7ff58a30ce837d4e6cb324e643e333a83e160bc99a3075827083839623a83db33a83d95e3c08204f576f03b8361259cb863ed8965477cdc23874e2733a8e25437ce6a43791dd5d3c8be27452234888fe55acc1f608080555aac49e7bb56873fe8ff635351ff4bc91fd43cd1d243c54f30cf81360df51774b89175469ce8e40747f71fd91a553acff2227880d4f0c33e33a820e0ab83d2042811e0e3a02542dccea2658b5642d539b37b80f625389dd448cc4a448539706f80552e9cb822e9507b008927241e51233ef91212f1cb863328bc54c1c1362da82ad4b6c37e0d187a14b5cc160df524349d9241485d30a48552d336f8ee54b2c8b249f52bf2e08c2a0ba8fa232f8ba9427cb8642744732e184714accdee30f80f62638b1e27652ab4b392c94a4ccce3a390192efccce40649672598bbd1cbcb863328fbe1cb455333a85514a2ccea7fc51232e18cca4485287333902549fc49e1d251574b391550c3c30e0bf805549ecfae353524b31f8c82204480733a880548ec71a1ec52372b8823938fcc8231c8e3d488e01a4ba51e7047810a01547db1f6919f46391934c091a5462cb822538ba145ed30a462517349f9189451d30a4928be92f1cc4a2f151434c5913b4b3922144dcfce7fb512b2128935203c67a20351230c28bc505ec17a01550db21290d9444ccea2349ff1440cca640850e74bc9191435d2f243550db3ff9021432d2e24b550bb17b9f5d42dc2122bc50af2e18bc5427c9622ef50772e18bbd41cc2c61aa41532678c1d053c14e0098151419c69a2044f8733a88da38fc3520f54e270e481f60f44d5b474919d341d30a4c14cff3ff8a7f3338e8e40949e30e58cea7fc88120d283521ac48c327788bf48d930247e483b4bc9239201c8e60d49ff11fdd3024c3469749d9101163d30243945530cf9ff111bc07e11b447333189622f044633778dda307445f3948ee90bccd5a3f88df107bc44e3778839007c44e1e8876e3078dde1fd401b11c9d4616b801e7548016748843a07b858e2019d320bc9d7a140927a44292fa44d91721178692006909e1a5445f1639d460059d220bc9d7a140927a44492e24a9910e4bf916244292fa4ad917244d880674c84721189d7216b801e754843a3428d061529d3e1849d823c58ebe198888681c88c274342f31638016748843a22f82f23548d8611d807e75d42f375181ee16388be1189d721179d5e243880674c847216b801e7548016748843a0bc9d0e278855220d91b64be91361528695154c43a33d8d0a15449e375181ee16388be49e865a1179d5e2019d3216b8016748843a45e92c24aa91422308cf611d800601b8e3e73b9d3e18485867608e2e75f48c3163880674c81ee091847275185ae0059d2210e854a74f860e73f825273b809205d81ca1618a4e75f8d6e39a42f375181ee16388be49e865a2019d321498dca11c846275c85ae0079d520059d2210e80760aea05211d9d7e33c8cf633e869245e92c238692be3d482f276048bf163846275c9d461179d5e24384724a1469774f860e432458349d90d9117c01e75486967618f7a0059d2235d858e2019d321498dca11381ee11c9d462308526372801e7548016748843a6bf9b061cd876a1db868a160917a75d92c201f845d1a5c58e2019d321498dca3608e1a163880674c81ee751827a0999cee73f862a1658f69163c1ee75188be74c844e1a587361638dca14988c313680da432458f0079d520059d221b09d5e11c9d461189d7216b843a75e8502358858e459915e4b892fa444913611b800601b909e73b857e74f46970079d520059d221b09d5e1b49d86)) (q (ReplayFast.packedGroup 6 0x55a4697226833683f838a46686960f155eb23483d9578c34a444519f5b1973a81796d543dc78657a97d21e7919e674a0820e083e60fa962a58595e251588b63e88cbe4af82ea84c92220cd9232378884a43d89360f188ce56b81ea5848b5a75cce923dc59d30f9961657895ee356d2be356a0fd5f4c3f246755eb46783f21e7919e579c3e6589519f21895e657a919e10597ed467c78657a95e646789355eac40e54f55f33338ea2409519f21a88d2467841666b519f46784166b1519f0cb919e10599e1579c79e57aa11a81d8786579958e853886a24c88de23495b258d95f23f494ea3fc882a19e91aa4649e4e066d0e64c387421729035008c19a00855eb1e1879e85395ea0b7893221a89be81d890a13897aa23497d23e88cbe4af841648c9246820917a461908e43c92223789d7266399e60cb929a337903a10389b61d280ee677950284899d175cc2de0e1882a0ee9e4e1bc840e01b8f4235892f15f4c416669a14a67657ab1e1879e85395ea5ea84165f757ab1e1879e85395ea0b7886a26f8fa232f92be48c924645e908e105a0825ea97f2488832e75c8cde40e8de210389b61d280ee5fa94a25f4a123126a1072da853e0ac95f71648f7157ad5ea234a12157ae1463e892be0ba95ea49195f6461a105854cfa24af82ea20a867a460529737d81064269295853c86224d508319c8d6e4209165852c32e105a04a6ab6147587903e58561432b88b7584fc17684ec082072613728c8ac953fc40e10594fd57ad5e240f95e984ce12e58cd03e414963184bd62a40e962184ad53a40e9541849c40e105952d848d58a40f9591847ce92409611b846972a0b99571846c2de0ba96194c2c34e4c261172349129844c20e0f6519f3f4867a46760f7330a0f5591c8d224d432b0cb832a591610f3f38fca5b3610b237820e0f7610719e882a1bb49db336898e276522330a92222ea61033a4901d83fc33683f4ba332e894e2e860ff226913583ecbaa460d1821bb50a781590a583dca3249660f33848b6a28760ef3a485a983ad8d240f98d90d5d0264078ff63f042bf0af8355839cd2e3f058bb83998ba22e88a65e758bb5dc88aa62e60e7836889e22d9775836c8ae22588b25ef49bf30da0d926dcb8226d9232491a01a451908e4ba836226f8fe5838ce9216755f757b903e57d52f7028a091085c2160ab4bcf3f495e5298ccba28c939a3c98a6126dcb822f38bae8388362433908e45192f626d60e326e89ca45192e63f960df40e99dd836cc2a3109615835ccba2ea49e728189e630760c33718dc23074c3b5868c3a6aa60bf3678fc1829d62282997e982ee03e5a1574f32e8a6e5d38ba982dd6320ff97f982bd9b240e99a965fd982661904665f603f360a03d82ad7b657b83f65404d5b3569245829c3f654e5983829905240f9981829d97240e997981fccea241607b81fa079828c94e2e9609f3f28fce57a60833f28fce66c607f81f958e101962581fc42a0fd97ed81ed45e52a83fe54f60771e7879206560732d682b1726cffe40985862065c5709986716f4dbd27269bba1b49c556f4dbd271a86de6ec5bd31b286c26f4606f23392431558815460d242460605f2279135814c32e812c67a2278fd2467d4ea4678745811e0764585d7f3ee901d47acab215343233a39d7d0c6ccce3a38a9d065c32200b8319008c19e065895647a8021810c182015603f35f901d80ec22a2bf4e0f2518ca926dc9b63f94e033808e0e353603347a911d80bd0ae41d901a0c1a02b364897d808cfce3f9600b0e4821e0f45fff26b8c1d2e8cba25d38a717feccba299974e2e85ff349592057fbc9962bb5feb39e96864065fe328c92557f7ce8e2d98f71761c09a25e52cb3288aa9088c98e4b2421b086822201551d303691d1760c2120ab5d7f2d3a00975ecda28245d772528ba5230c94e32e88c22e95d730cb8361754c09a25f5d237489315751e01a2ea5d3f3278aad74cc142054c03e0c440d70358151276cbea48089d9749cd4e2908ece2bb5d2344e8ac9743c0460c449df27788bf22f8ba173fe01e2b98a492a8ca3e2a85cef2638ac52b0d1422b04a632538ba6298974f484923d4e6ccba253974e2e9530b0d280554c0c3d20e588f54bfcd9a25f52fb28d8aed4bcdfda47086714bbca322b152e30d282d1420e0567f647cf1f3868d344d08234452cf361897d4b2ca322b052c7021808e2f040d30348c1d478cd7247852c330993994adcfd24b252a333aa0294a6cc2e7fa446f35e846d238c45223841f335581f123cc43e23c47ef35a87ed4a0c4f27495277111a07149cc4fa80f4443110a0a1128c43e12851d31139ff91a3c4461a3468b11186891a4c4461a44687111868512ac43e12a44a710f84a5153c44215345471108545152c442152495724e8955256c93a256495f24e895d2ebcb822eb446b10e846911dc43a11d4ac73368ac52eacb822ea4ba32e08ba10f1cce20f1503733790352b4ccda2b44acf3368acd2b0ccda2b04acb) (ReplayFast.packedGroup 6 0x278ccca3a08fb6406422708981be1e4919d089c9e206f421f089821e01555c302695bf05b81c956ec17607255a72dc957f3dc8ae23d853bb0278bc9493c09e0298bc1487cb5e3a38f71028d07602890ad47fd02637f8e0a5a140a30288311317c5561674acb2da8e122894747305834e2bc8a4601544733118471081cc4628941bf1e499761e795d21d191fe53b8122081995e06f8aca0ac42071e4812e4ee93be1d1879e57491fe53b96ae0f9979608198aa04899761e1992a48782b23178b6a660521f1e487461e795d247f81ba53b4207237820e84283da55f8205317d9520cb8fce3108b025699966336898e28c81ba0a881ce2b1921e4938c5e65e88b22b0557f2fe8c824ccc0920268bc11d1c7921e795d21e1992a65d8fce310933247f94ee55f886a5ab83e65e588d2237993262a997a3fc87460a882aa04e8b026548aca6578ac265995a72d699812b0ceba2638a322b090352b2cb66660474721a832e4ef93ba073820208481f60f383ca65980563ae90364c4931643590e644e874619d82d20b5836203b82b22c08aca2b38a32263995e2d899512b2cb022b28ac63ac898e65c8b6a654557f1e4879e57493be4ee96ae0f9979643dc9ba43d53331e4879e04b9976218933257493be4ee96ae0f9979633281ae6608e9240790263ed8ca65a18dfe3dc82964d7d30a0f4533357494ee47fc40e5ab50f75ac8391423ccca2f0439326e83de0f6834e809420726ea10a083834e0f682a20e4812201541fb07e8206015410f048810e0154ba305b823525ecdf60d5d266447412f1e4879e04b908e57695d20d5905257543571e4879e04b908e55795d20d5841e51243571e4879e04b908e55795d20d595be21296460fc957d0d5c7921e7812e423955e57689be57395d21ed83f255f835657190f64cc95a6570894e4d78b2a47f8122572897a2d69fd23dc8fe23988ba14d7d35e47f95ca2d69d81569cb6a75c535f2c08b0a0ab8212572533306488623a4a0ee3d885a6483852e0a8520f08381f63bd51ff253898e32c9ffa299920e47f8fe227450f71e7812e423879257695d2573878656e89be55783f255f83565718cb281d8de214e8e0a38495c225d8b2a25390f62d695ca4cbc98e4e689d247e92e348283aa29950f70ab9e8208383ae5699f9a22589327f2435704b879e1e4908e4cc932e3338e8e7f78b6614e8e0a0ac82ae0d581b206f820224c89ba015508f04b879243d96ae04b879243d879e65d89be65b8cbe0b8935e0f99796423930e341a01a75d9721423d35e04b879243d996e1e1992a0cb99763f38b821e789be4239722584997a33791464b8898a2378bae08399520f6898e32899663b78afd5c8c2e232f92322ea8ba61038f9653b8bae654894e6578cce3a392922d98c9e2a756131e490f604b98aa4d7996e0b88cbe1e1992a0cb99763f38b821e789be81d917a65e8cde5f488b245199661d1874a262867658488d264c83863fc925640d8a2e3a98aee2d692e1584de5216c85c61729e4677b903679e81823fa8ef62129721423d96e0b88cbe0cb894a2e99232491917a423836210380ee53b9612083821262a996665e97d33ae88b240d87463fa8ff219d993221288d25c8c39620456130ab82a22a18b6a761544f2fe8c16288535f1e490f604b998265d52e310394ed4a6ca9e327929143dc79204b90f6467c4165ad420b269820a2bc50f704b89e31e4903e10596b904bc12e8534993560840651342e7101943904bc12e26490f60b988d227883fe40f9665278c9921e7812e43d91350b9c12e27889921e789be43d87860b9913740f95753adcd3a3f04baf04ea0f10b9c86a40f96ce3e88cb20b98baa48c917a0cb903e44d96e1278c99204b90f640f972d264c99243d9729264c12e43da0761e787921e184e2846957227896ca5b783fe598867a32c8c22335842a26489ba1aa9e5e227974526ec38e0d283d5264c67a0cb935e2e0886a237969e5d18fd23fc8746463919a439a01a16091f24c48ba64a6903602e806626e81063ad8eba2649091278c84a3ff879e55c87865b2935a1e4842a52283fe598839623489e20f68d2e34e974608382125a7972226dcefa22c8eba79e412f43d973643d97261e789be43d87863e896120b9812e5b1965a0ca8fce33883f626d94825be813a5ce88b62eb9232806917a4ba874a808849a40e8de284197312ebc13a8358bae5c2894a2d88a1e40e8e125cc4caf80c895510dcb6a0ac412f43d87865b196120b98fa21e789be43da0761e48fce0cb84365b593524d3839644488d25788ffe21283da0d389e220488165ce8f820608cde79f805626d88b25be969604b820e7449e560a0948110dc7b6584832e0b9879e26f90f681d87921e184e221884363e88cae2ea923245e919d10dd34e4d4867a1ed99d2792843609e82660a09d9e7799d0205b80820318056441c38e4b844370ef890a10d91065f459d31ab8f8e3e090215f4c67a2429e4a19c903a5ce56131e790f6)))) (q (q (q (ReplayFast.packedGroup 6 0x6409bbe59b9b4a058959609198f159bc90a38e85ae3398cea05b86226e98dba59b9596197800e69b59033a985ae3398cea21a85ea18f86362ac816e036915e08c8246197459711085966eb9bbe3a98636245852680945971109baa6eb85961889b4a0588f1e0999e5d165c4426eb8ea616b8ce633a9ba618e8dba05b859621388fa3c78736129a08e457866659bc24608c80c60a09ad9165dbae6ea8cea6ee85961ed87c223e874e6ec45976ea8e3a1528ab24579bba2498f1e19844436ea8cea6409bae1659bce1109bba59b890e6efa0aa4a8444333a884e23f9bbe16f8e3a40c891a11045971659bc3219859d640c90a216966f6ea8ce633a9bae16785966f38e3a16f966e08e9b4a058959663cc26a6f08a8e3d78b7559bc5be38e8ce633a824606b9596197800e05891666d2a0b209080da6e985b736e84a9110cce611082460709596646990263c81622c29b4a0a59bc1165cce63d48ef1110cce633a823a6d285ba81d41eb1239e466c8844216581ea6eb87926ea8cea16d9bbe4a888fe213966d16dc5b624598e5165dc6a110848e7918cea1c29bae1df9bca1658e62167884e23e9bbe24597ce82dda3a0fc96f571ac44233a9c6a1e6976a62484065325c6b1239b22791844282d85ae0d69bc66ea9bae71a87961655c6b0918e323cb8666459915e4258ab21538006003816203f9c6a6d260b71e681e982ad66e23f60773398cea5e2990207894e5110c48e791844282a879682a878281d60ab6f2a0761df870981dcc8e3228cea4a8890262e884e20558bb33a98b96f2c7921c244431239e46110859666fc7921e58709165c48e6c89bca6eb85966ee9e4666f892680959bf6eb9bba16b9baa33a877e1e6892281d8246070865e4578ab266f9b4a05885461ed87be23e9bbd66fdbba6f19baa3238c8a3018bee56f82966b6853e6f08a2618889ce2059bbe1ef99bd81dccea81da0aa09982826d280c66b660ab33a8ce681d82666d2816e08c6077514949e0f99479110dbc66ea8cea398a0766ee885a2139bae3cb844223ea09f1df87821c2444333a9bbe1108886224887a5e7877e5d5444316b8cea198915e2ac844222a889e5d6877e5e86077207859d791c48e6c8858615f8c8a31c902533cccf2340a04d71ac2926b641f3458926e07c5b8f3398e523758ef961dcce63948dbe3be41eb3398cea5da9892620982207a9b4a08e81c20a598762c29bc16cbc7925f3583b0608ef5530c8b660e54bb339987a2c4986d4b4cce652e94be4b48b223a594c159bcc8e322869a206557b3398cea5d281e26045557499912d52dc0c608c52d333994be52e8b0a52d448f11e870a123955611e92d22488796809555770285766ca52d312387166cc8576703448f11e848e1c28796809871624b9c311c2d2d21c29e4659d52d333a92d258e470b0f987094b4ccea5d7841655e470b0fc9599123c5424b487c21238e3a11e966e24885be80995561cc870a71a9b2e3598f0e813555733a86fa6e383ae59d963a0ff87965555e470ff9555123c54212392d21f0966f1be9c294b4c81e11e8c8e322966e1be8819123c47a248a02612382664b4448f248848e19c9e4611e92d2809566f33a984e5d583f259b52d320785423238c8a33a86fa1de879620692d21ef87c271689066d6862e71952d333a92d1791d15e2ac85ba058854e1518e321f086fa6cb448f1239b421648f367345c6305885ba565de46197448f3bf8f363d0848d4b4d84e5d583fe565448f11e848e4b4907e73152d3339859239092d26cf5b2f6cb8592718602733a985e5d683f259c4be70fc96691d0cdd66bf473f3398cea06080da09043671d08be61cf42bf0d982bd7f4c0627f65fcb03980da2bc5e878168e697a0c15e7975e7f01b9fd979ec9fa81a5e5f38e85be1999e47811854d77bc0be77b580f60381a577bcdae779c5c61999a6f82584a9696ccf23408e69694c8de8445a4f2638b162b155bf020829256f4b3f6969a522c59a6d2cdcb362cf5a4b2c38b1a6934b3f2c88b3e6925a5b2c28b2a6965d9f3b589a22bb5d8325b8a9d260ca02361808e26041a335581a175dcb5a3d95d2b312811e0c1837d746c56e05d85a9579c08e3618a0225f55db82d9ac1564d6661059591563d58e5fb95e65cd558f5769662105958d4c8d3224e0841e4d15d173648d9a4075613584850213d850a7455613584850613b9d29584d6127465d7336787263f05d1300b81c9740c08605259d3332812d654c4ee13d9ea55f4cf5234357232a38b75526c612134499382a899210a83fe52646f33e886f1592e03e386518704b87a91bcd2be0ba924646186f151dd47610196495b2c3f210794995acd5020fa97b5584c4fa7a155df5ad96de19e96c9576c3f20ff9571575d976678867a66b47d70e2a0fe22687d5573c0460c755cb536969610395ad571cfa2488555f024831d1f5d18e46487d5474cdd6474519f3708fdd2f3e09e2f34227107955d06fc1be1e4879e08995da40f95dd) (ReplayFast.packedGroup 6 0x19981063c380b26dd416733981662dd45eb0188ce633a81c20a086660418f0e02b80b208c9b75002cce600281c22de81673bf8282199400b3398b721f28b6d001c6be07a84b621f97a6123859e45d8006442911a8238ab2498856a426800a1c48d7a01f81661f1897a27185ea2a387d117acce633a9c1a71e8e3a41a85ea1539b6e728815600385b61a49bf525ed1763398cea2558a4e1f4897a091825e0a29b6e05b823202b80da16d9bf525ec6660418f220039c1a38e854d1f4cce62db8a161f2cefe09186651f1c0ee3398c062fb89b22868a222a38f5e2dd82460a5865e04180b22489b61059c71201f8d7a39897a61f189b225e81651f1d1761f2895629b8f221f18a8e07087d129bc7ca45d8ce6199824628587d22c78b426a58e9669a4a173398a8e2dc47d33398cea1f447cb45d8ce633a8a4e1f186660918b721f287d37069b0638e906a1539b6e05594b51f2cce62ce8b122cc9a551f1d1763398cea3bf8f222db9c1a6c18e3a41a854e6db815605ac29252d41671c489b225689562e08cba29391763398cd21f18e3a41a854a1538156003816a05985b62858f2229b920649587d21f29c6e6d89bea6bc86220a480c608d4a173348c062fb866644f8b0233e8a1544fca6e48192164958ff23b18ebe36d8ac533ecce62ce8b1252e8e126a547c76b89c1e2839c1a3c886662ce853a52e47131c48e3a705400b00186be0268a9a364897e26c87c625e8009001c6be119800611a400b45d8d920268a9a25f800a38e910a2ac854e05581ca091865e1998f2233e89227204cfb57989f66c147c745d86be26c897a0028e3a0188cfa1f18465002dc1e44f800925ecd623c58daa25e846933ec9b245d86be0188466446911e426926633e8d625f6cf16530cdaa37d51773398cea16b85be17285d66f59b52036816e0904cfb33e9c1e44fc9f67068f220a2866533ec9b2026854e055800e041824607247133398cea7059c7616f906a15385ea6da81560039c9e16d9bf21a4c0da1888241002dae22809c1d001cd763588d7a33e8cf635486be0168006002806201d94c216f854e44f91765f69c766e69cba1c49c5e1f086915f6ca9a25f97da1249cce5799b155f6dad62809b9d5e9c43a459915e8158ab211b846611a800601880763548cf63588d7635b927616194c216f854d530dc166e19c262a68bba4bd52776409cc521fc4b607a9b321af927621f846949dd276119887f44391623c7892619885ae21f527735d9b463589b3e35e9b3601880766b398f26c7487f3398cea1988672175824608e9b1920cc75e240454702f85f616d44b712d81ea12386be3398cea6ca9c3270d85461679c0a69b910a447a08e2ac926620c887e713906a6d5816e09080da02b9bde17885b521fcce633a85963908ef280d8efa7118efe3d59bde3698d6237d9c4241889ce6d59ae60a4823920cc832713862618b9bde4189b5520cc5ae38e906a1539b56003862216d9bdd151c4b670d9b2a07a86be1619c4a35b846a442a08e15185ae185860a1869b566f79c4e1eec0be16d469b1df8901151c6be7128d6e11a910a42a9c3633a869a242890223f8736151469b1af9c4a35b846a4458f8a70d9c321a686bb1ed88351a6ccea23f877a81f45db3c18e65151c7b61fe9c2a49d868a6e28f7a1ca9c5112dc1ea1af8c8e3228cea21a84b61ed881620485561a69b2a70c85867128d6e11a91163e285da15198066329772224879262f454770c86be1ae88b6220854664646bb33a978a5d288861e49779176ccea17688b222b887e1ae45db1af8cea17697525eb888e1e497a1176c8ba22299b2151c3f220c44c322698d912dc54607a86be3228c726ca9c321619c4a35b846a442a08e17684b66f784c21ce9c2a1c090291aedb2e5da44c316b84a61288dba02f9c4e1879b5512ddc321af85867128d6e11a910a82385da16b911e42192623398cea184860e7139b5612d84c212c86ba1ee94c25f6889e5e954c333988aa22699a11eec3c233a87ba5eb886e6cb47bb38b8eaa39946bb33a83c25ef979e22187925ec44c333a84c21ae83c25d546bb70c87ba1d49c29130ce2e33a84da5308da63729c463c08ebe22788aa5d444b770c8c8a31c803e13084b653087ba70a86ba3e09029530ccea5d594c261545db05d856e3bd8d2a34e9c4e1769bde1cf9b5617e980a6c8803e12f86ba62e9c2a1ee98d96c8c77e13745db3398cea36e85f212a80ae02f82426d5454707a848e1af8ce66ca9c321679c0a1ef9a6e442911e8238ab249985ea71385963909c4635885463bca0363be8efe6f78da637c85da83a454716b854a1518d02003816212a9b5618a9bdd69bc43a3018c0a3038bee11b84660ad9c3a01d9c522a684926e2580b33a980a60888aa5d2584b61297562249855640db0e6e89cd672d98f32ee898159bc0be12a4443815846907ac48e6c89e4607a84426f39bc2165cdbe3398e423d48ee5110c44216b9baa3398e3a165890a2169bba1679bae)) (q (ReplayFast.packedGroup 6 0x5985ae03b8ce633a846a3949b8e3bc8efa61d8efe369853e19c890a12885da240873617a80b612b45db2499c6d152c9ce37d44a333a888e222976911ac4b6001800a1af81ea0188466442a08e44391621238ab2446909a00485867249cd22488f3619c41670a08165004c06203b843a167859a004846a1a284a2165853e15285da0979b7249c9b4d176ce421658ce619786663bf8ee636985da49c85e9152c59603b8ce63018bee1a4865e1998efe15281c20a58a261a68b3669298791a6c92271e454b4b485491a4cce633a82460a2823a18b854a3bf8f561989ca22439c79152ccea339816e08c80ae3908ee636984aa6fd8a8e85044a33398cea7249c0202d84a212a8736340854a1ed87be72b88fa242865e19882460a28efe1a4468b3398cea1a2816e0368232090824618a86221979c922439cad1a2ccea1a29c926de825e39b865e1ed87c21ef890a7199cae1dc88f91a2cce63908dd63b98efe3d58666097828a6db446b3399c0e708859670792726f5a036189862a7049b52243825e197401303b8ce633a85ae11a816e090823a02b80da09180fe0d6868a16c8012708468b7008013165853e1c2400b00184b607a848e1af8ce633a800a167859a00485ae11a816e05a82426b880da16c9add11ac5ae339844280d846a6d485b26d3446b16e85c66f5444370885ba6de40130049c227249b1205a9b7a058846a091892219795964598cf6110446b05a9b7a4189c020208ce633a868a7328d6211a910a4438ab24588e6e1ed87c21ef9c6672b877223e890a1988efe3d186935c89cc11a2c0ce14a81462839cc209a92d105acce633a8169004cce633a85961a29c1e6c2801205a9b71004c5967208ce64189bfa80d86260049ca645787be2ac8e6d1a2cce6358846a442910e2ac91621a29ae26bc86926b4906239b9ade1efa0361899af51a4cce61a48efe3d18ef20068a8e0a5a1411a4cce633a8662199890e0919af618b82391a2cd6211a910e4588ce633a80121a6868a05ac16e05a468b358846a44391621a4868a198469b3398a8e3d5829e2dd4693358846a44391621f186661a2cf467069b6e4189bf5004ce42339a03618a8dd63b98efe3d586621f18665002c00612d81ea1af800a1619b426b385966cf8d6211a910a82380120adc2b66c986871849b8d0adcce633a8dae12a80ae02f9b1a060861e09040133398cea16ba0366c985c66c681821a4400b00184b607a848e1af8ce616a81760ad910a445911e443a08e42a8f8a4219266458800a16b869a0049b1273487126de85c61739c0272b86867158efe3cb8f3a7329cc2283829e2de468733a890a20c401316b81763398cea3bc9b8e3bf80126b785c66b4823a091892219c401316b8ef61ed8e523398efa3698ef23bf9b8e61d86be1c480126d39bfe1738d6e6fb87fa6f886861a28d0a399468716b8cea1cd89022428835004c7b616b86be17185c26dd9b666dc8d6e1fe8df66d689b21f284ae00486851f2ccea1cd890224287921e58672091814d1c4cce633a86911a6c5ae3398cea7249af26e39bea1719b621a4c0c609042b711a82b635b9c89002c00a091816719786662488165002c6be339800a1988efe05982b6442a08e1a49b127348f2e3ce9cca7308a0e2de46933bf8ce63948ef264d8ee61878da636f85da3cb9b7659b9bfd176dbfa59b9b71059cefe3399c8a7248f2e3948ee636f9c81002c6be3398cea242891600289227229c9271b8d6e3949b8e3be890211a9bea3698736442a08e129400b2458922724861a71b400712d81ea1af8ce633a887e5e98006161817600285da0598712198869208e823218580c66bd890e6bc46931af81ea12d887e5e98006161800a17681661c486621a485561a689161f287d11c4cf0e1c49b0d1f4dbea1829c6d1f2c7d22488266197469b1f2869a0ed82b5059c24605986663c39b0d1f4db766d38f0e18286622439b651a6cea633a849a36e854612986426dd87363c388fa24286611a4c1ea12d887e1af97a6001858600285da1a681661c4869219889221f242b710e846e119846a0ad80763588d6e49d47cb7229b6235b85460ed84691f1c9226d8826a71e4167091829e05986651a4c4b61af81ea21f97a6001858600285da1a4869b33a9ad26bc9b0e3c38662199890a243957a1a69af51a4c1ea12d887e1af97a6001858600285da1c486621a486651c4cce63bf8f0e3c581662de8a0e731469312d80060999b622438691176c1761af85ae17285d617486921769ad26dd80823c38d6e38b867211a824644790868218e69176cce633a823a1cf82926b7400b16186be5e98ce633a800a16b85ca17585d21a485da08e82460a5816619c45db018846644790866dd8d6e38b85d91a4ccea24286926d388326d946931cf85eb2489be9002c5861af97a63398cea00281661988666091825e0a29b6e71e823a243861672841673c88f0e72f400b1af8062119911a426817616197a600289b217a81660918296) (ReplayFast.packedGroup 6 0xff956121fc3e60fc95fd132cd321328055216dbae6b9850671148173238c8a2198166155881a1c084c1204cdca136477303380c618e47171409c81131c8660598c8e322886a490886621f871621a877221981663028c0e13087261c08fba3ec877611384c63539ff6157859d1f3ccea5f1964e1f1c416561477333a93d24fd88aa4db471733a87c61c5865e11ac46a5f347171f18cea5e8999a1a6c8aa662468f37280ce136459738c854d059c166216884e00186be1c5871a1bd871e165868e33a869a2a397811a6c3ee33d468f33a968e63783f25de459733a88fe16587361749bbe72c9b967168d7601d8f7a0ae87ce11d45d333a800a17488ba22997b1174ccea5f388a2673459733a88fe165a0da62e800a66645971389bbe72c9b967168d7601d8f7a0ae847644290aa1a3849e6fb8f1613388e272b80da70485ee6d941670598726130cc8a31c902107accea597956e0ff9731059c1ea0018596059897a130877a1e085d2139869a2488cea28545d300181ea130877a0598d0a25e859670085d2248871363798e640f98e1130c00607a816625e859633a88161399c021c489026fb890e130471307a8006059881613985961dc9c01174c5d616f9b4e1c49bd5130c6be3238c8a6fb85d213087b620488361c086fe46f9c066e0a05635d807611d481700181ea059897a1659bce6e988161dcc7961dc481733a890220592a11dccf1e1cf8f45059c4e205984d21338dca03387726f187bf1429ad91dcc4e214084fe2454167138877a1d78a6e0599bbe14084fe72988b26bd41eb33480063238c8a33a9c3224a890270d87be05988121be859671381ea2fb877233e492b1e08cd270c8ce63228cea31c873e4088ef21ca9c4e6e28f4624a8c560eb903a5bd416733a800a2de816633e4cd33348ce6713873e3bc4f1737584d1334c73e1af8006138877a1e58cd24189b563c59bde3228c723d18f1a710829a6b984ea40887266eb506764999224149919418ccd270c81ce242893681f87b620d91b62ac906a7028f463c48f063c69c467129c42388858628382a13d1ccea5768f463ae991240f991d3d1cce66a5903e6a84cd33398cea08e9b5633485f66f784d21338dca0339c466b98f12096952a5294cd33398cea3344f2f38e85e247a471306087113c8c0da1334f171388f223c59b553c8c4e23c88f2e6dc8dca1de84d13cbc4e21429ad21de89113c8c4e23c5c0da1de84cd205c90e1708cf91efdc363238c8a70288161ef8b7b3c5800b0028b793c5ccea33e97b222e99cd39bcd0a6f79ae613a9bad342cd0a13984f26b64d0b6b784fe6e94cfb33a98e617a8a6e2fb4cf71029695334e0763348eaa535977e10198f5334cce633a94de5e181e263e4c3338b8e692fbcbee5de88865dc4bef22488b662f4b7b33a8b7a63688925dd4b7b33a887621e9789130ccea62e978a13098c92a3c42258f4a6f3238c8a4194a175de98de0ff95a925edbba70c84e66fa492703384d5245c4d21338dca0339b09244c0ce133444345d844122cc0ce222cdca1354597165859e61d9b8e1f44597339859680d87d31f4888a6e985026fe488b13d84e66f147d36eb9c4613b9bdd1dfcdbe135473f3228c72847469333986926088ce61a48eb2620469b6e985ca6f346933ab8eaa604468b339989a6068eba61f400766f80050adccea1a282b65d288b6601468b33a976a60888ae61142b722e88b25d440072198006064869a1f486920ad859a1a285561df468b1a4868a1a68866001819233a859a155873e1d388f91cfc73e1f446931a2886600181921a6859a1a487d21cf887f244891670c469333a87fa23f42b71a487d107ac1ea17482b507ac1ea70d468b1a287d120ccc3267d47d380987d220c96ea0ff879a55848330fc83e61e695fd1f4ccea59397c6105879a561470b108841a52846bb5968432519440310083ee10294811a2c8661a2a09e1c2469333a86921ae468b3238c8a20485da1a2877f1df87c733a87c61f2c892221887a5e747c733a87c666488765eb47c733a886e22097bd1dcd78a22098c91cfc866176c5da70d470b3238c8a33a88fa2408556206469b11ea02633a847a1a686bb58e84225d7469b11e86930fb840a59d468b33a984a33a868a5d688aa61a468b33a887621e9769197c8b622797b117accea633977a22a98e5152d7ca12dc3f268d44a3183873d123c0b616d446b22699cd0adc5ae17e85f26d5873e6f741eb16b85d61729b661cf9bed059c8a222997cd004c41e5f140072198005002ccea223888a21c97bd001c1ea12386be33984b6001800a0188466442911a447910e8238ab24269266458801205985aa6d08e461659b3e35882b616b8ef23be8efe3d58da61529b39059c48e07a84b6001800a1af8062119910a8238ab2446909a443916200491163e28ce633a858605d816616b846a091864e097823a6de9b621ae8ef511ac4b6001800a1af81ea0188466442a08e44391621238ab2446909a0048586))) (q (q (ReplayFast.packedGroup 6 0x123c4f212359372d899351c7d2921c78a7d6b9da220fc96e56b8ce9616a5adf3618e196b6c3ba0648435275c98e2c189d56b5c0da136527f565805522bc33622b927d363cd9236390756b4cb6a2895acf04c82b169bc0c60155a4f2da8a19692cb660ac59f7155859955ec39a55e59bf04295aa0aa59a32d98aa5664cb660aa598b036822d25ac96a4b1933249380a9088cb06088522b3a992290fec40a0fe4bff2ff8ca964dc1c20ac46ef45f86ed640cb6a3dc522b84d90f248a43fb0fe956922dcb0a4bb469b22d869963ec34229c582f3f6982d265c9962d593f563ccdee67e4fbb3ee8fb235358e73968a49030c9420304e1735f8e15633ca3227449e72798e1d62fcb56804487721d99c222499e521dc87622a9a3962ec52e0ac8ae20a858a30259781620c462136566f34c8d423f7966d61fcd2234c8e1544fcd322508d3e251913d2ccc0f62cc8dee230587b3498d36386587734592f5615c0c608b443704d8435612c0a675e5847391856d25ddd1625d581b1c898130278495602ca0e38842172d58215601c6166be57d30b186b55eee0c234357af13384d20388461316c18e15b4a73267900129aca6a3168a714b3c9f64b357a73658495046c99e0468a215e7c0c604f578b3ae81e684d57878318a1d5e0cd9e125577f2d68af55dec59e3fe9d195ddcce62659001252c94a2eb57732a48a1d5d6c0ce05157532bd8afe2658b7d3adcd1a3ad531b4b1837d220c88221d99911f2c7ca4c697bd5c8c02600a822d5b3c6b61dd566f2508b8a307563f4d0840a4d455ab06b81ba015559731282fa62846bb10086b9561c9a62db557b1a794dd54acd1a34a8e1d537c33a0b454bb0d080e952ddd9673784f276654a77d39f622e79e4d526df4e7d48a527d6543f7e49f862949f894b5cbf24b551b726780e9430c13646d90c14c6c8764c653f72898a1a361a0914f4c0c60208145274cb8232e925122fc8be274539b0d081160df538323a928921bc87a21b96cd4dbc35223b83dd4d1cca20f4532b32ea0a14c6c86e21e97ad109c42610b94814b4c4f677b47d719e87d5230cc2623052a3309939921fcc4280846930fb887d132c44e132465f221865d1a2c6921a245eb17485e92cfcb362cf4b232c89a494a0c34a0f44c3b26f8c3949dc84681b45d316b85d149ccdbe5f4524337594990afc0ca0af446f10e846d1fbc0721fb51130cf9111259cc4625950032e19001061ccaa0619cfd481c3960f451eb28c9a4d46dcd323488e1e3d18e1944fceea2bf50c73299025314cc523074bef2fb90aa44f81324318d2234c813638780363508b8a25080421e584961e2837a0db84da1f48fde3075177302935544fcbee1e790aa2fb803634c8d2201090c644f87961258f463878cf61e284d93d1cb6a3d1513f4318bee00d8d323488042386878a1368796445c49633dd61233d92827a584fe74d50c74e083f24d150c324f89423138a2142ad0aa0fc83ea4c950ab4d484064c64bef2fb83fe0fc93290c6cb660c647ff1ff8ca9419d0f20ee5063746859d3e2cffe4094f5f2d3831b24f89460c64f4724f894204d8c4e2864d0b342905a35dd04e50d4d0b4fb903e4fd4cfb3a488664074cf75849d4a7ab84ea7bd4cd30fc9379315c3f24d84c0b3028d4e291904650d4c0b3538a465064bef4cd83e64d44a47414903a50a41ff07f8a462bc4b7b3a98de23d845ef36f8e4a35344431109c0a71385ee6d54a930268d922a44a8f3b68ed23534a6f3399721285c02600a824124ad066248991640e9911248d03e411991d245d43e10795510b9c3f20ff82e5243da463ae9a19115c4561148819238ce5e35348b302f9de5216c43e49c4843033813d1c0c7022164817104842256247cf1d787c737284d11efcd82387468f14a868d130d11a42680fd0bbc10607ad09a446416710196e9001c8660bb893600184c21c981ea1ef8d0a13882ee1de870237284da036803a0098d823868866059860a167859a3a58f5e0ab81c91efc4c21c981ea21980061389ae66eb885a13a8d826f78dca1cf8e191c5c60a24d47031c09b0a13f9bc5130c866130470314087bd07acc8a2198c7207a902111dcdd613641eb0bb877a2198006138872607a9c3225e9bba1a3871507ac0060bb877a1c9872a11d87020eb81e91c0c4e26df84e61409b821a39b9d07ac2ee1e58cea56388661c0873e07a470340e90525ce44771ca87021c982ee1e588660018cea6eb9c2a6e282ba0eb958e1cf847607a8de671147af2838145176c3f25ee44c71f197c50bbc8660bb872a13042ef21984c21c988b220584c6219800613882ee1eb87ce24885da1d789790bbc7021c988661af8cea0d6878223e9c6e6e59bbe71683ae0ae807624882ee430884122ed6ea5bc903e5bd48b320584c6219800633a9c3270d88fa1d7874e6f79c2a13087261ca87d26eb9b8a13a82ba6b984770eb80761af8cea3ef898270f8d7a11d91164318f8a0bb884210b83fa59647cf1f3887e228d6ea) (ReplayFast.packedGroup 6 0x24d44cb07b84da3728a21013c04e3a784c9266c1826d044cb132899a6408c064119746323d052301d73e1a2d03e5d044cb266804e3468d1604d8c4e07e837e1e2879643080320c7803e1368c061a28e9e64088624079b7a33d989e41184c91a2c13607e80324308c4e0df87960138d1a266831e3018d161e2803e1368e9e41499020fc976233d9b7a1a24c070b095e243d83d2301893260182965dc4c070b0804657890f684283d224c980615b82965e1859d266c04e35f8d821a2c862407404f1e58136313837e07e99364bd8496013899a2888dca37e868a301a0c239b8441301cb920c7468b37287960c78b928308cea39b8689013c8620134a270cda049287d896411989d013c78a1e58136313837e07e831e00f84da0b182c22e4804612599364bd804e289859e3a48e1a4748a1d289c79604d9936313837e07e92f60c780462e482c20b1804e1e2803e136849626585862898b6a4c18f6a24d8e522f9c62e3be4a2704d9936313837e07e92f63868cf6287ca1e0a583d2110868b13290520fca005132c3f25d8444359f905259e404f125813664d8c4e07e8996430803210d85aa6d08e1a3918a222928d4e3048c063fd8f924038ca900cc1fa04d99363138d2634d8032013879e82487960ad831e0df42b704d8c4e305944e6938e1907ec2b607e8452112886283842b704d81fa1e782b6112844e34d8d264df8e1a33d42b707e844a1138d3634981361e78e1a33d938a414938507ec1fa1e790c107ac1ea11b41fb04d95962e1993631397ba06e81ae56a80c217a83420c2879e1e2995a2188966332915a12481fa658902a3a485861328be60ad80da11042b733283421e2879e17a830a04d95962e18c4e46d91d20a58a26343927234ba0c21ac8c8e1a282b6726a07e72b4be752e91d22f9974952ed7ae1348d2e37286b21c09bd260044cb06b8c4e04d85ea0c281ba0d0879e65688623329936259915a124902a3a4878a2e194ba132981627d91d21c097ad40ac59e40aa00e3fe856d52ec5ea04d99361e7896645684922188c4e0c281ba656878a2e18e9216184ca0a594ba110d7ae3c58441132c5ea0c2834204d95962e18c4e0ab8a260368d0e4748d2e830982a1ac9bd107ec86204d95aa06e81ae03081fa52e84ca5a190215dad76a59f596333a82025eb94b9656e0c61258d8a288593f060856d64bd9721a599dd5eec1360a884365658c4e2598cca6c181fa44888625658b861e7849616a859a6be818244480560d080da474920e59fa0065dac3f2623520f483989240e9889483d20e40f9769483d03e0fc9681474ce6e5ee8cf5456c1363138a1a2888b6a0a58e1a37294b9454d7a6169508b30a8c3665b4be310794f51f0c08a181cd8a12545ff8539982237886a47481ce1e2911217f8ea6181997a64b98b63f387c24838602456915233b908a4399ef22b8996a2b38be21d2520f12781be60d47c344488de62d81be24c983619194fa3a4920e40785a616781ba6de46073f2903e64c992a62a8ff240d931645587c218185422188e9240785a616781be47ac0966de47c312781be60a45ff66088de21a91d21e291120cf8cea06f893217f903e64a98aa60a849e1f09efa6f68eba6598e924078f623daa03e2d48e1e34ba0c23128fc11f0c64653b82123a499665ab8f6a3ae82967c683b276d45ff66081ce65e992e60d993e62d8c363f3849e3a4901e3d88f6a3e58de23f992e6453917a485836617f864653e82122d98b6a65a996247a995917fdeee1f085fd474c78a66081be4745b832e48b860c751d303691d20cf8cea13684ce372a10a188822a3db8f620f58c9a1188c4e3a38b714c6cc4a0c193196dfcf821ab489b0cf8e260f482ae0e391e50f1c38a0cd889a0f1527b33289e249e9019604c7326044f2b3558dae2738f2a37d58076df85aa60185996dfc09e5e984961698d1a060861615b496b3118969269caee2bd89a608b5b7b1c997816ddc50279f5b732979b6f05681a56dac0be17184a96d9c4627ff5b5b3f487496d5ca8e3d85b530b083112f6cfce22b4abf2f68abe49453d35a999460fc97914e6c05e3558a5e461c9ca255488346187a51f2c8821f2442710484254cac84a33f52833099329396c2924f445eb3139399002c00a17a4c5b0e392812c6ce5a3164a632c68a616d3ccca80b4ac32c18ac11d1c34a1d149df30989dd6d2cea640d5b4728e8e5d6a8da1a4179aa16d0c5a65e9859958dda464119a3d58bc9a22bc52fb58d904658b4bff3398a362d38bfe4be5b3b3819b396cfcbfa1dd5b3b37e8d4d383cb8a3835b373a38b5e2a75b3328d8af56cbcea240a497325c8bc12d2ca362d29fed6cac1fa0a8417b300834205e5b270b88ba92b1c1922b15b2300c804e0c45b1f04e99356c6d0ae2f28c4681a5b17364a0916c4d5aa0a85b0f473912d4bfcbc24bf90ad4aed26e4ae557b0bd95796c2c2a20ac8b560905b07313830625a4ac70a882b20738b022b1488322488816bcce8e2d98f69)) (q (ReplayFast.packedGroup 5 0x34e82b6831a09216699f600a8d7d0b1c13607e80321e5879e430823e0ac8b560a8843602a8846444878a64d8c4e0b198ae3478d2e38692f6288899e0c7802a02799f6090423f06e898640340ab1e790c21e5804e00c81fa02a81ba403836a0c782c20b2997608f979617f83d108fc7960b2804e04d993607e80aa06e878a64a99763f3908a660992a0cd996e2e0813631389966598cda2da93064fd81ce262823e0f142cb313813664d81fa1e7878a00c90c202a900e06e87960c7803e39f836a0b5804e06484ca0b2869684290f624c8ce234999ae67895d65cd8a266454ce3667970a6758ce263a46971e2804e07e813664d86966a0999e5c297d66758d5a69c469702a879607e80321e790c2403813664d804e06484ca1e28f921a597ed3e4c2d60648f925f799a65c999da0e2a0fe330882a0ee90ee4664f9304d993606e82d63e4500f04d8c4e17a837e0ce95a93e4cfa230aa0d648c917a32e8136313831e00f8e7e82092223788de65848f925e999013e4d7ea677a0fe66a4d2731381360b294f20cfa10a0c7a08200f82c239f83d20a58d2632e8fa24888de25e19611349d9a65c999da6418ce319e8a2720a849e7bf469766b99e26b18a265cd44cb1e5879e621986e623967660a984e32e82ea4af882a0e18327419924502ac79e430878a1e5804e00c81360a881ce2188f92349886224d81361e5879e1e282a264d81fa01381ce0ac8b5600c90c22188f920c9980602a43275e59966657996e64c8ce20f18a322e08cba0e290fa4948ff265e42cb1aa90720b2837d02ac86204d82a21e2879e1e58c4e17a80aa13384ca183a0c616640ab04d8c4e0df833a0c992d617a87961e7878a0a8803243088623e482b210d804e07e900e27d869616680aa81046970a881ce116915a47491b61a5992e6af51b766b96c666391b666951d35ce9aae6b199e646dc82a1bc46971a5903a67846971a5a04a5cd515b5fb902b5fa903a5fc500f288a0c633d4f9304d82a253c833e8428f910f1d92a0f19931349d75e349988d3e4c1f660190f6027859a61185a939fc4da61d84c90e8c2c20e84d2760f982a1a5984d013c1fa04b8032430804e0cf833a0d095aa10d8d2639f83f25fd833e41197fd39fd73e4119745349c032430804e0d0833a56a84360cf905240f97420fc97f9013c136313837e01381ba0278d2621885a9349cc4e04d804e009837e06e82a2027802a2188e7e349859a35fc1366c2911215b4d271668616) (ReplayFast.packedGroup 2 0x2118936233823e444879e430878a1e5804e00c81fa04d993631381ba06b900e265831e0ad836a39f82422e482c24c182c653385767268c7233d82cb83096490b1d20e62342b7009803e0c785e908fc0aa211879e430878a1e5803207e813664d8c4e08f82c617a837e0ce86b23478d2e))))) (ReplayFast.packedGroup 1 0xab58d9a3500cc13607e87961e780aa444884624d88ce00c82a201382b66c2404f00a899900cc0aa))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,114357),(2,15350261963839),(4,6766265716193809),(5,14315832778760),(6,14317174956040),(7,1050361397348501205110422),(8,242125811912511557938190854),(12,27028435601),(19,6627054044649611),(40,4403268670215762066),(42,32262647872),(48,7085755747341444),(52,4439367835568378503),(53,4439367835581750919),(67,3500750621911618697),(70,8177644760814215),(75,55673513),(83,13766483845257),(84,12389946035844),(89,13202737608721),(90,29968112265),(94,605513307808863470144264836),(95,10527142423055887),(97,2310156276534588028047),(101,28501422229),(102,1019881218142552860133974575),(104,4018660937335842),(106,6838640511356036),(111,50680372),(122,35585806373),(123,26757124263),(124,40965560937),(127,14321486209675),(129,8177439543233672),(130,14321487258247),(133,14251955397256),(134,3500961729889246852),(135,3735817413582200452),(136,22967089928777),(137,6343645369217041),(142,14179607584911),(173,14595554095751),(175,12528190827145),(178,2217814469500101283990),(180,12252775786643),(185,20438893087),(187,5280754788997532676),(188,12674429190720552),(195,3843905110712587398),(198,32400311953),(200,16590976162500),(201,6146150981033273356),(202,12528158519831),(213,185125),(217,21311373730854),(228,6838846670838916),(231,203625),(232,12803069782666),(237,151333),(244,21381065870),(245,25543128214),(246,25543128206),(247,25543126158),(248,13078081645710),(254,20418149916),(256,37782047),(265,37782041),(269,16588411839116),(272,16515248443420),(277,17205151221402),(279,16524812836011),(280,8142874722520726),(281,20073077033476),(282,3465319681634631223),(283,39209685029),(284,28642218644),(285,16448426692230),(287,16868545252520),(291,10351839844781577),(292,32936921749),(293,15692244011652),(296,29975465615),(297,10351222040580135),(298,10351220965264902),(299,10351222039006726),(301,13210262453789),(304,5279627789579062276),(305,6766277536267293),(307,12530342776454),(308,15829952975015),(309,15828877659782),(310,15829951401606),(311,15829952974470),(337,20218434833935),(338,13215377424413),(339,20492643227146),(340,25550470809),(342,16524545183911),(346,207685),(347,16105367754378),(352,219929),(355,213789),(357,20493045880330),(365,10351839440555526),(372,15350261906991),(374,6555167017432093),(378,27017947271),(379,4530145099213014178),(385,16035841395332),(407,6768202503454263),(411,5318192614606393360),(416,1034984973989260319760),(417,32136582823),(418,16508944171548),(419,31320526473),(420,25809665565),(422,3465321331036290591),(424,32931145362),(426,12806297577106),(427,16655125670067),(428,16654588274322),(429,16655125145234),(430,21244183068),(443,14820600175682580),(444,4263158245247005),(448,15972892217385),(450,10877021731869),(452,25815449646),(453,13288137905831),(455,33617713845),(459,28641159828),(463,63291068),(464,16447352950415),(465,1922197201079376878724),(469,64317079),(476,16378768200327),(479,8425099965320838),(491,4204719950711295108),(494,10351839440555535),(495,16867604926632),(496,16035841395337),(497,16036111405223),(498,12806291751487),(499,16037319364775),(500,15972892756009),(501,2181857343817667615),(502,5606774698519847962),(507,22279762250253),(509,196411),(511,2309849960702910756523),(513,49114783),(514,13081982624938),(515,5660817893913029149),(516,16036109831814),(517,10878095473693),(524,3826102565609973824),(526,215893),(528,5922471102452356),(534,20217631100425),(539,12515685463580),(541,13219129228831),(543,13237654558633497),(544,28501960856),(546,16035036089990),(550,3753831812093518478),(552,13214557421084),(555,10915271640109599),(556,2021204811648344079),(557,11758256690334734),(558,50364444),(559,548755403131451269745732),(560,1876493624525727752),(568,605607921918219961953244322),(572,20492642438671),(579,7261190925090863),(580,12530342776457),(581,5569595503295512),(584,16516061643310),(585,15828877659785),(586,63003694),(594,16588416033349),(597,11406618723912196),(598,11406619797654020),(599,11406619798702596),(601,60140233),(602,15146926024837),(604,7755433908709509),(605,14595962014396),(606,7859056560601129),(607,15695473642116),(608,31328406153),(612,12803068993594),(613,1996074709655453241476),(617,2198916836731160961162),(619,15833181032070),(621,290235049632877593261791534612),(622,49888915),(623,28494066265),(628,7516303142908367898),(629,5911824375046506504),(630,558200063828146558086152),(631,1071787896534284404744),(632,33617726165),(633,1163855351819497866875030),(645,14179607584389),(647,16515254501928),(650,13839371951271),(657,51180145),(658,16108059989642),(664,1043829303344244231188),(665,5984022775561750540),(666,11688643994617868),(667,8460565802721421),(668,8670639898832007),(671,33617713852),(675,4367980327575576226),(676,31865277069),(680,7754883076790411),(681,16245767637132),(684,199467),(687,3848347807923899764250),(688,1173570162493812407343),(689,6021920192591334413),(690,4349083704390656648),(691,11759150178274318),(692,11759150042745870),(699,16383207118022),(700,14321487285390),(701,16383207117966),(702,16383207115918),(703,16383071587470),(710,27295046827),(712,14045646463567),(716,2182738192483231761),(717,7262026296771153),(719,8458432946422353),(722,31998188233),(734,32408395369),(742,16524813914798),(744,7259957204163206),(745,11969020535539732),(746,11970670340647444),(747,16588423123601),(748,5480325433024864808),(749,5920875491897872),(751,33618516173),(752,15147331848340),(753,32805040788),(754,16797136160916),(755,12527379213848),(758,10915477798539807),(760,6343098712221725),(761,8425176210964111),(762,7642263195390348310),(763,51216927),(767,4512095445861636762),(769,32241664540),(770,8530729332982897),(780,12814822948522060),(782,28494049876),(788,2272956191080248324246),(789,26203963935),(790,41756302),(791,16243078553252),(795,7786519121491432474),(803,32244023836),(811,10315903189158404),(820,13421537444381),(828,2021454816328571944),(829,15965241806889),(830,64086709),(831,32400308411),(833,211839),(834,51216481),(835,16524545215656),(836,276136600307456582733022214),(861,26203963969),(867,16317309628629),(896,4367733621030212258),(899,17209723291290),(901,16524545215688),(904,32273436840),(905,21380014731),(906,25028951071332),(911,29712019103),(918,13766481484425),(923,15346766516265),(926,8530935485400226),(934,16868545252552),(941,32945055924),(955,11565283684369),(956,32275012782),(957,16448965138058),(965,16448428265639),(968,12530342776463),(970,6489025786398395913),(971,26746785910282),(977,16588422853265),(983,32400841411),(989,6765857837428753),(993,25952075418),(994,31733151931),(1001,595841864647956746922434186),(1006,8636282440346274),(1024,8670639898856598),(1031,64084156),(1034,16513912586270),(1035,553570147306865314505732),(1037,13449173917031486),(1048,8319617452301476),(1050,40026002959),(1051,7154040715702963204),(1052,12806297577109),(1053,16797136956100),(1054,7298155903778819076),(1055,16524813650088),(1056,1034983492737714888708),(1057,208749),(1059,29046966420),(1061,203529),(1062,207625),(1063,32805067465),(1064,201485),(1065,150285),(1066,51191839),(1067,16797136956052),(1069,14252096437905),(1070,4294045636832810511),(1071,4511425704497862283),(1073,31733151899),(1074,203637),(1077,215833),(1078,32806896315),(1079,11442632167835724),(1081,215863),(1084,221981),(1085,6838846670840452),(1087,10351220562611727),(1088,32806893723),(1089,23932512403),(1091,201509),(1092,25953123993),(1093,2143935940164633823273),(1096,55929497),(1098,50691259),(1100,217897),(1101,10461626251288),(1102,217935),(1103,16520508693646),(1104,196431),(1105,7444104811786046486),(1107,211759),(1108,3393051811661551748),(1109,217903),(1110,32253722654),(1114,16731107871918),(1116,193335),(1117,2236387737540332700700),(1118,211767),(1119,215861),(1120,12005850408576020),(1121,5840366358307803652),(1122,6128983214411520585),(1124,213819),(1127,33215337142),(1128,211771),(1129,32812407484),(1132,222011),(1134,16524813884583),(1136,156453),(1138,199487),(1139,208751),(1141,187185),(1142,201541),(1143,17005043355816),(1144,2111701426682226692),(1145,3500503712831706249),(1146,32927468173),(1147,7498148007314492438),(1148,7732335187937758230),(1151,2227092272033307906722),(1152,217929),(1153,25140472974),(1154,213837),(1156,217933),(1157,211791),(1159,32407395017),(1160,2183901960995908116),(1161,3717733874805537309),(1162,10043980758424078),(1165,8423450695245967),(1166,13219550802069),(1168,16448427479207),(1170,15212555105970),(1171,15147331832453),(1172,7516303143849202714),(1173,7444245549811274778),(1174,7732475925962986522),(1175,7570346339377648666),(1176,199535),(1177,208745),(1178,215929),(1179,201581),(1180,32140284584),(1181,17205822316186),(1182,2310192798877575644322),(1183,1968078747561822850180),(1184,23376050819604),(1185,33616403132),(1186,25550470806),(1188,33618518733),(1189,271296174662301883736263684),(1190,4404008917366053572),(1192,1876493624525753364),(1194,217969),(1196,11548799724179985),(1197,10915890115400214),(1198,188269),(1199,23380884744733),(1200,5912985871642284561),(1201,15147331818117),(1202,8318658068952716),(1203,16039743163012),(1204,3947871805906959),(1205,26749511816),(1206,3897877869583739016),(1207,4241209726855632538),(1208,3847806284220272228885),(1211,11757088459230222),(1212,1034821363151129550852),(1214,16513107018264),(1215,3970782161138690180),(1216,3465497259229916302),(1217,16588411839118),(1218,6836922120737924),(1222,15146913442949),(1224,26216570920),(1226,32400310971),(1227,251891841387050181184489501),(1228,15147331820165),(1233,27287956622),(1239,3500504126221522052),(1243,24607800974),(1248,25144671894),(1253,1894291770786889143430),(1254,11407241090701833),(1262,8600133714397829),(1264,3753832705850946193),(1268,13218340175924),(1277,1996074744839839223940),(1295,2180469704806582484028),(1309,6555170238657564),(1318,4258729891902814256),(1321,4402422312391178288),(1325,2995607078634268684),(1328,6489131755068493864),(1331,12944407090330),(1335,12252776573075),(1338,11056628142729757),(1340,13833995626641),(1343,12526286289433),(1354,31602348200),(1365,185127),(1367,14592727393421),(1374,25146241683),(1375,16593130200719),(1377,8458639104904839),(1379,41496696),(1380,10878111498782),(1385,2227092236094366883983),(1386,6836920374336134),(1390,14041762306692),(1391,27417975433),(1392,14045251968653),(1393,2183901134749723156),(1394,11977627844654),(1395,14592727389828),(1398,16513920728176),(1399,6556824343963164),(1400,25953123987),(1401,31326309001),(1402,13287999485070),(1404,65641148),(1405,16592587016845),(1412,11429480550953),(1419,15902170780814),(1420,16513107280408),(1421,16518475727424),(1423,26213909020),(1425,25953400479),(1426,16524007536808),(1435,15284766076054),(1441,17279518606498),(1450,3392551656112545321),(1452,6555170238395421),(1458,6555170238657565),(1459,1163937640111461455441042),(1480,11978433175173),(1491,548792224456107534854156),(1492,4331843775197945998),(1494,7048441742037636),(1498,22580056095),(1499,9861050570910740),(1501,16933634019990),(1502,8847520472587428),(1503,8495816744968846),(1504,16860475116164),(1506,6021283025603812881),(1507,5921439235773062),(1511,5921439236297348),(1513,16310719302276),(1514,9911735958041),(1515,4006810749039628455),(1524,16655125145237),(1526,6489096157701104168),(1538,16524002021513),(1539,10736458318222340),(1540,16866917567125),(1542,30645766805),(1545,25144671889),(1547,4169151857939541654),(1550,16448965138063),(1554,28507736741),(1557,6132957785691273),(1566,32273420451),(1567,32273436867),(1568,2051487103507484191878),(1576,16860475116173),(1577,25543124622),(1582,8423312587039372),(1583,16383071298190),(1587,7516303142908893722),(1593,14183645927050),(1596,3609643430512197673),(1598,8670639898833543),(1600,16593130197649),(1615,16105367754383),(1620,6625946055496231),(1621,16861283575442),(1622,1995876232958808756356),(1631,32259490356),(1632,32259502644),(1634,6133578140294794),(1636,16588946611340),(1640,8495679036007052),(1647,1921961887378625076361),(1652,58032809),(1666,32939009701),(1682,16588946610312),(1684,13286388872337),(1686,25028950543948),(1691,3500503231390880388),(1704,8458431314838094),(1715,14316374139532),(1716,4349647685546484360),(1717,15829951401615),(1718,687809812522571399695709204),(1719,16524007541416),(1720,16588957894796),(1721,14594320924703),(1724,32408967825),(1726,16311526184591),(1727,15828877659791),(1728,25543128217),(1729,15146926027397),(1731,188199),(1732,3500503231660363910),(1733,16315023723140),(1734,8600133716494996),(1735,27567411857),(1736,24201998485),(1737,6128983214411495961),(1738,1792492404809806188676),(1739,17212676086460),(1740,16383207119502),(1741,8494579525980868),(1742,4367979984651125922),(1743,8670293209736358),(1744,6627054319638660),(1745,8812479994763946),(1746,13456871170567230),(1747,4512199486209101977),(1748,12390349482628),(1749,2236405822445025058466),(1750,10915891057019926),(1753,1163753641891093769170054),(1754,10351221367918095),(1755,9434636551461380),(1756,4831698640894171652),(1757,10281065629633037),(1758,32927468164),(1759,16861284100275),(1760,28367202948),(1816,1911781414854991887),(1851,11757088458445326),(1856,7048439730082438),(1859,12389946037892),(1860,14038541081226),(1861,60132028),(1862,4259644135578359460),(1864,13483184410629134),(1865,1145039672863351646028962),(1866,14657823253125),(1868,3609223354269110916),(1871,8847524772546700),(1873,14679866991487508),(1876,15695473642125),(1884,32946890917),(1885,8495820645179025),(1887,31735511221),(1888,4259470416373979850),(1889,14595962014349),(1895,16592452820682),(1950,14389802781321),(1952,2021521471400058893),(1953,10316732260993100),(2034,14321487269511),(2036,20079519484425),(2037,14038809516682),(2038,20079519484420),(2039,32407394961),(2040,3811453721503374023194),(2041,1995713540420252805265),(2042,2254870369535062803618),(2043,16383207118025),(2044,6003093669052716058),(2045,16661983364258),(2046,1071499419523797518348),(2047,1163827537165161588665478),(2048,25028950542379),(2050,27824827531),(2052,16383207117454),(2053,25550479002),(2054,213845),(2055,8425243860378778),(2056,13237654558650423),(2058,16313948932740),(2060,166693),(2062,8388132652801695),(2063,61196988),(2065,156459),(2066,4472477100292630),(2067,1034984973989260319784),(2068,4472477100292633),(2069,203557),(2070,187173),(2071,5588940276184672790),(2072,203589),(2073,28506688165),(2074,27432946341),(2076,16589215045768),(2078,21246320760),(2079,15350127750318),(2080,24459406944),(2082,4439367835572841607),(2083,199463),(2084,15696548432516),(2085,156455),(2086,10387094950403112),(2089,8455127417544800),(2091,16517133811766),(2092,203559),(2093,25802866719),(2094,8847319953406114),(2095,16868808157349),(2096,8213862748890262),(2097,26488164517),(2098,20287306650724),(2099,27983888042060),(2100,13665638924211300),(2101,11970669802986004),(2103,8457048201412666),(2104,32395842724),(2105,16867335973044),(2107,32395839628),(2109,3959027673405452466714),(2110,1071571583011992658964),(2111,10915478337514015),(2112,64086716),(2114,13286388870289),(2115,24459406876),(2117,50689695),(2119,33617721532),(2121,14587878455833),(2122,16512033538064),(2123,16513107279896),(2125,11759150178277902),(2126,14038137640073),(2127,14041762306697),(2131,99006),(2132,4263158111562269)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31170,get4 s31170 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31170 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33e40bb81498aa1e498160e18c423fc8fd20cb939e4e98cde2e082e232f80ba6d68bea0d890ce4348d06451925640d898a28b8ea62af98ae63d4beb32f82e21e4981613e92223e58cf902eccbe0b88b823108cde463919a439a01a494858247c931254c94ba0d8903635c8f9a03e80ba2af8e3636d8d11275cb062638b8232e894e47b91462fa920a47d913a2754cd70eb83610b4c9220b488de56b4cb340f905264849230b488de248903e56d84165a8492356c84165a742d31e588d223782d263698d640f98d10b4c8da23782d263298c640f98c10b4ccd623793ae62c88de5a782d24ed8cb223799263fc8cde4ec8b820e194ea24891ae1aa925a63f996628c98ed4edc8de64553af23793ae62a93ae237903e62d53af0b488de85496a20b4a15223793a340f9695335c8de4eb42d323688de4e88cd60b493af4ed99864eb4cd7632903e63142d323788d24e882d2636903e63542d3643879e23788da23493a21e5990a2e18cea31297ae0cf966e24c8e263328cd662d982219e882a66a837e42b91e66df82d166ac37241c9d4e7d084f27bf4cd764383864e88cb633a833e23688de1e5990a312966e3358ff240f892262c86aa65994ea81298fe63b91b22f78a3231b590f23793a25a8903e5a7590b643903e64253a323488da237991a63093a24ea98d23378ff25a587960e1991662a94ea812903a46b8bde64499661aa98ea83d98f5663dd1e13c9e8d661d03e4e8596b0ec83ae76859673a38cce24c90262d98e8e3338c9e3fd8a9e3dc8f6a36185ed658d31644e8221657c85233f5937612853d64cc33e0f583d208388f54e0c33e4e041870e58185299c3b67f449d727580ee299592f8229b6522fcc262538b0626388bd460cfa246047f73f48ff253a87f640d58af2d68aed0c8ccce0c8589f2358925622c32e4ad58770219d31614c16e7f551834af882a0ba9181611e05a11b50ff01990fd177deee77f85de7ca58431d78f151f6c7da0d9581f1348f221338d320098391604c0fa0b888c1601c3ea34e580334b8e1d1f9c2ea32f95c51bdc7e61bd86ad269c9a608e52cf2a192cd5f5cd8675457bb307876e620578731290755dcccc64ee40cb032836e04f4df336b8df15dac08e80a502f0ae8f7a1b5902d5d9cb9e01e8f7a1b591e15d8ce92338574b5c584226a155d735e895a574e03211b552f54b92814eec0a64ee55c3218a11d568c40e5745597083936d2b1d30a3074a672638a322b18a652c7c98e2c78acd555d04e410997554dccce3a88ce154cc2e22e9552f48c94d748582214b1c20e43d93324b182a152eccbe6c9549f00e81c9513ccca32a538b66a99b640f99b9266c33e389899a47953877fc8a65292ce4e292537f2298eba3fc90354c0ca8657052f72b88ef1483cd9e604518740e903e62250ff3579185153cdba38e85e215348f38238ab243f8d0223c4df312a955637c51d333189622a751b7086861626e514b036860e133417305c81c944bcdae38c817d43ecb8e1ad50ef7519219430c33e0f4508b096824e73940d30d080d1419dcf609b9d8905ec33a05e50578078ad6292504b2d992cd277c94e2774e833a09d7d403cece7fb4f9304281360db9ffd3a1c526204401f5eb876a0074e7f1728ec1366c33e4814d7f1588055356c8de24d4d3b54c952e40f9535349c39623aa015338cffe215902530cce863534ba34b192fd06dc1b607180552d8c3520f54b47198916682c854505fc17e23c4aa71838dca6bf48e32e28b8e3248c96238490329489c6255470b3c28aba2d146df2fe876a1b740ab02a81fa08f905240e9a391b8ce962a946df07b84da0388c1d1b6d986653905a65e46bb28085fd100c26a2ae94d5059d302240401300484021ae816651e46bb0fa83f254440131ae870a004949d1aec6ba59346cb00e802a05146c71b186ca0ea83ae76b84e676f46c71b19d920ec9e291b1c6c60ec9e4e1399e3d1b1dd9a1399d951b0c6c61b68b621b786c279846cb0ea83ae76946c71b286c67b686d67ad46c71b186e27af46cb7899e2a1b29e392d8c6da79686d279d46db1b986da1b39f7d0b4c38e0b44b573c38c312a8ccee5444a277d39ec61399f09288cf0a30c4a1f287807601f9e65287de2a01e9ec5286c37a284814d07ac06607a8105226d12e452854f12a800e153469757095be28645ff3618e1d045cc4e03080560458a19066d88e06695a2105967d066d88e1a5976a5d9819a17f9865066ca2221881991aac2122d68899066c79660c873659f833e842981e4449852389819a1ab86aa3478d3a00b849615b859e3a48a1d066c67a20a88967d0989e3fc8fd253a91aa4648199288c78a610499f0318ba1266c29a261c38e0f44697531988e107967d17fc42259f44cb0d082020f443c704d8c4e331896211c8b626c18a1a0be80c206c8aa10cdc336515841a57f4337107842251442c73669d5102ac0aa0b1904a4179ac50b1dabe4139ac908fc1fa690903e68c41fb41090564169ac1) (ReplayFast.packedGroup 6 0x16e8162811866526fcc3a26f8c2230b962531fcc9e31f9d814d8d362562537b10593770f997e94dcc25e4b4415300981514dac3e64d8c3f20fa94554d2c40e52848970baa0f91f6c89612787d94d0ce960708aa91bbc6ee46a533f7d08f1e7de533b00a9d0d4cdc3f25f2532310395014c7c3e657b43f70fd9481363cd8e3d890773618d8241d530359084225e5525f0fb925d4add1e60df49af37489ad497c4225fb525b0278605494dd4213e9f5543ecb9243e522f1758665482cf0e38b8a5e39a51f76ed850271f51f33248b8631d984a81989f62aa51ef184892546bd68240f9675462c4f644f51431d786223c8513f36b9b69023c08e6c550d305581a542acd6213b900f36b8df53e1c29e168448f172848d2e3c75e244471b1c68f85200cb8e2e188013e1c0926e04b8b0208b8a2e4816e69b44330988a5210c4f5f36e85466c38ec13bbe06a48390753b2d74a6844d1b3458d1a3ba4e3f3099189200cd823f047ff11b87067e8470b20087fd10cc902271a06248b8709109c33657f951210396e90cdc4260cd956a10c9439306cc1a7db8f267dc4c1b3c18f127da495b27289591b7cc1a1b744031758401013c16e0134a632638a611fcc07e1fc48bf32e88bd1fdc89e1fd4e0f01f95d5240cd6a240495f35e895d352c62661046f71d386f534fc2964c04caf30b94b9290ca424034a1b14e8a191f3c5261f34c5744f8051126c08a126418f06398e5302cf5e014402324e8021298cc262984bef3129b4d2ecc1c26b84acb3339b35224c13a2b2469b2248699257c07e2574b1f4508b1d2a6cdca14a989e1a34a930cf9d2a43d4a470fc9979274c91a2ec49b714c9b791fccd7a32b846d081c09a2a48a9a081a0291d0c62a1d0470735b9fd9058c5ba05885950b3c7061fc82ce65546931a4953a588840e5cc46931a4945a107956d1a4c42a1a449731299441089c22653b8972512422708995a25ab4227089897310a841651c48a33318971217c85e2289eaa13d9ee1228c4ee1399f65217df227bc85027a4481735b9fd11a4d53a1059485131cabe625412b313812a0df44a73bb840e10a967510bc61e60e43fb198a096129431b0c686920fe88a10c6c31a593955210b96590c6c81613140530c680522fb89d24f9431b01483be0fb963d0c5cb6a38740530c68c0a4f58c0a21793364d48d4a302885e4cd93522918c5650382e200d80520c58eca34f8d32234942a20193ca103932660989b64ea4d4b10493e5217ca463529112302885e43493e5352cc0a0c693d51ccd0761cc8bc1334c3122f24c0b3028a45315ccca3834c0b342885e40f831a84593dd291d37a4dc903e21749d30fc840a4d2485f0c693da21793764d8941a10884164fb91124ce485f3159419136c39657a431b3508d4a348831a136942e34f8d3230244db35d8bee35d831a3b2937650d885e4d8878a4f3889e27480ba3ae87f613649d36c08c82274485f0c68d764ce885e4f388da38f8f86274cca6570485f0c68eca35d936250da0524f1885e81493c63f4832e35693b24df931243992b61e4938d136c7964f1431b0c684da34f8d423528d323488c0a40f9431136c31a29194110c6cd763b28cda1368cd24d493360e183e610393724c9831a4ff8a32330942a3fc8fca46b90aa5038b82274925e4c3883a4df92be4ea93be2178d5946bc89e22993ca56593a942ad0aa4518bfa4fea10a2b093a9334c4da334841640f933d451cc4642accca24f80360148bc24519075136d0aa1368cd340f9369136d0aa136903e33444db35d878a1368d760cfa10a33a90aa3d1966e0108d321378036348879e1e5837a387849633d903e4e450ab35d84da3b290c61e2833e84293aa4f288963f38f464fe893e50a8ff22b086e24ff44db42a8d760cf8cea00d8d3234880421e787961e2849659b84da313837a3878cf64c851871078d3945fc12e3874abf4618abd451cfbe0c450cf08390c11b8cb6607086e1423cc4a4234d774338d7641690d3410942935dcd7650650cf34293e5431cbee4dc50ab42a93724c7841e4d050af3299019383cffe3834f9b3128bc1383ccea0e58e0d3b2d406502903e50047c314d87c13b1cc963228c1d049c1260ac4e3738b8d6e399a05a7f44db732090c535cc3f25f34a2f3ff8a2d21cd91a21c99e5344cec63408ec92fae0ba4094abf62690526244a2f4929025248d24e18146eb3329075126c52e6de436775082d30999cf902ec8d2237836663488de23480ba0b4436724888d223688de28b991a645969621a98c22af9906312912233298aa53a867a20aa04a46a8bd645f926a439836612686ea3e590ae24c879e66a98151bac6ea80884ee1e798152afe1521e598a928bc0ba2378abe28b93a25a74abf539841e5a84a2f107903e538492302e88de5728922511841e556492310a841651b42d3534841e5a240bb24888de646892223780ba40e991502ec92223488de63482d223698c221a9912645969681498aa02e99060d8cfbe)) (q (ReplayFast.packedGroup 6 0x6a995b246997dd56cdaaa6ab903a6a9870e60149b7293905e26d95a35689aa926dca4e41796165c9944626da125511d4466aa55af40e9aad568d32a511daae40e9aa50c8cb4e0c89d165114b1f4df8eba0798b1d08ada9208a83dd564d8065f7558b0fa97dd417ce764f149832d981c20ac83722604f67122a0ed39dcf6639d905d3d9cf6622049833a58b661b894f22604f67107953234e498356282b20aa898210b8f6539dce7622051a7218879635691a5562e0661684e7739d9551469ce8e33395c22188ffa3fd91a682f9061560d68629f55675f890465f955332d986e20709fde26082b1417d05e54c555355490524119ab9554dab640f9ab14e5d39655995514a6d61e40f9619461cb664f04e774a6918530cce7630c556740f9a29417d05a4179ab1556c0de0904aff2bf80514e5d04e55441b306c9395555c416559842257e555368b905a6ae5533689905268a48832209a713bbc70e46147333bba06a1cc550364b84623f74eef4938eee5e09b19534d5d225746c31ac86c14d1c096181420b0848b5a5348b5a08480a20829346114844a838534708480a22d6934608294d30ab80820aa54bb06694ba53446db1b69556651903e65253674d6905a41399254d6d91a41099154d1c8621d1c7464d6934e40f93651d1c7464fc842250847471d193e241094151d1d03e41393e9082c21201587464d18209534d866617903e61a54bb416904262454a367399c240f99c91c3ce921c354433ff90da3208819490d82a60c903e60d4be70848905248cc4a0dc8ba11c3c32a218878a24d8796407870e3dc8f622d68052248944231c8c763328eb64908f7e3e48be60a84f7f3df8fdd490c862407832a1e594423328eb624d878a1c38f722d680522488f621e798a249054430ca879621889361e2870e3dc8b5a01489223d8901e1e790263258c8a3fd8ffa3be8fde18b8f920a898a21c38f620ca886224d8f722d690263fe87961e2805224892433be861a8384f930de8f91248cf624078d1634b8d363b68fc23328c4a1599026241833e490470f218901e4a6832a1e7870e1e5a03e4778e1e8398dc63328c4a24890263b1836a4bf8bc2026a0ed4a6c32a1e7870e2d99fde3a3942e4a646e71b99f45500cd1e600529b3338e1e17f8d824a6470f00c832b26d832a2188e9216981ba4078db68388ffe338881a332812e1c349b7218832a8388e924078d9e11285a606e81ae36d944224d9b7a04b89b64ce94023d88a8e028935e241544b3c889120a854132729295500c29657d513f171866e44f529702d8dae4a5524340196863d88dd23738ec5431df3e1759df9028c9460284f8b1239ee938fc51e3729ad52bbca8e18d4a1725089462bb8051275d33a353488369d903e69e45672128f890cac9d621896460ca9402504432b3a489d63388cca218812e1558566591901e114944238f90c62208b5a285a0ee0a78329220d42e3ee88810cac8623a489d65918ce2332812e38f944a4318cde159932a4078f96114944226f9242378958e2208fca3f98fb23ee92ea6ce942e8068b5a0ca52433d8924233d4e3f2758862591903e5634a1715d849a6de8a160a849d72188e9236d901e3e5944252e87aa3a08fb21c98fbe2eca0ee26f81765248f6a3d88b022da8b5a378952a5289a5256389d63378fca3f992ea806903e0cac32a585960e58283ff32e8e3d0cad4d20ca83fd275d4026249aae58a9a865ce981269943ff0ff971a5c289d65be54d332b83e65f754bb21889363a4901e114812e3328fb65708c9e3fe94a2185861a028946e3d854a3418993e15d849a0a854931148a8e3bd542f3da8dbe3dc533b3328ff63eb9021028c94250b8051011d33a011802a33280a23d48c4680a4a8f3b780522a3547333698cd51bcdfe5a1545b51684f613c9cf1516dce21429db1515dce676a84fa77054473279d9e5a15443853893251194421e18e92407849a6de81ba0a8544f1719ee9512d67656683e65d7540b0659b22502544785388d623694423a48862407877a1e1804e1269b7a00981ba81c8241510e14e23288d63a488621cf8db6407859e1de90623ad8b1a3fe943b2e1944d0ffd56659583fe5c953c74f1972d50dcd2e3f696cd50cd03e500d5920fc940150bcb5a2bc531f4c797b5504d62a5fc83e65ce540f6589035502d68649e540700f80260c754030ff95750c9c2ea32f83264af53ff10595814fed6ca5ac53df086839129acb2e2538a69291ca465e653db084977d4f5c18a0f44f533328bc92e6ce423d48b994f3e0c238753cb00a95cd4f1d72a40f97254efcc7232290192afcabe06653b70119d1145acd2e45a53b33339b2d4ebd3b252493ae5d753b34ec83ea0fc94bd4ecd46a10196754ebc4061079639208d3ae20b88225b753af5ad882664e53ab58984125cd53a718780c62b8829a08d470f1c397814e7cd6a01c895508dc18208d539335885067f6538f3398ef1023cea20234aab3338aa930ed02633381c930bc25e) (ReplayFast.packedGroup 6 0x2618fb63eb857e54095b10f1d59656241fb74a927d068cc7e19f878e19f81a205981fa1e08422508942a10695421aa9a9e67983862099892059997a0f19aae2608cbe4af82ea5d2924620b90f26b69a650f1d42250a833e389989233a890a2e18c4a74a8a9200783c5213d4f20be80c119fc1a2106842219f482f30a8dee2538b064cb46c72e18a725618c1d19fc16624299b2679887255088f62098bae6aba15265e879a21995a22669f05068c41a108833e4818806508942a550820207d81a255e884e56a80560c0879a12298923c886c5068c42210695420cf92060849a9e059880666c9426507a082242997a20b80aa24b976254d8e922158cca5d29f5a6ab87a24af88961f9955248c867e06894d6699489732f816630a8fa22254cdb410816531fc166410842258a4c6b0709a49220ccbe330888130cd9be0ab4a9f30c8a9d008c9ca0084c6736e8e7d21ecc9221e4c1325093c1300cd1683944330198431256cd5e256433724283351b7cc021b74bef13e8f29250c9422fb4c0f01893912f4ca5e4e7490301989012d1cd626dd4aff08a96e5228cc4a2284a3f02692cd05ecc0e05e49b71718b4521ecc7a415487321e8871266c44e607496f11491b51d9de6e0ea9dd91cccc123f59d2517dcaba17d8f5d1a7c69e441471f083871e4b14167108841a05944732d78472474430b4418c65059d3aa2bf81666aa953e0c2896e49783463128b86505941a33a8a9274a878e389988e1d783c71d98c1e3328e920f1873253c92fd1ccccca31282fa0dc805603084ca26a8732329927a54a8cf525bd25e4ea81666aa941650689b624288f62a443c72d983c61b881c23a5942e3dc896e6b38e1d0c2c9b6678882654f81666aa93aa2bf830a49748eb3728e6d0c2c3863129416506833e56593c2461820e43399ae2da899a6a09d2a3209ac64bf82a233082d60c281920ee997623a90e126dd25e2018422555925e4ea89b63128c6a2428cea0cf83963898bd259b84ca74a82fa0158422505447328f84722588b5e0be811528aca3228a49b705989b531ad25e10893aa55e941a50581666aa8c4a0c29556319c33e38992b5318ccca2d98e8e4a48c7e50b8ff67fa4bef3488d4256d4aff24280a9251c9422518afd2f4c33e7f94baf50888f650a8a91086c21a4db420b588820a6b04ba70148b5a2854ad32d9934128acb0673b49874799b29228c306228494b1848ef923ad1a253a421b0be8306086488f08390ce4c18ca62ef8bed082d38a65ca05267741ff07f8209208d8ea667849e61b471f113845218c46031e881322248bae3848a29154ccda7f84167108925e1c7997657381666788ff20e182ea505941a337882232f8b962e0890a10693aa54f80aa2609a82154925628c86aa6a6455343892324f5419b2618209059c422497871e65d9ac623a888e20b82ea16b8cbe24280aa10693aa24b8552201953e0cf816666b95920739a9a3ae8c6606683ba064843654d9a6254b9a81066ceba3f490e243a914e4858d0620e860240d849e318819a2b48bd22638ba62529a61319ceba3f48c6631a90364c39316806913a4558ad21808bd2263849e2e99a6225281992ffccce2ff48eb108991649788ea154c5524ea471f108871d2b0cc824404a433988db51c7c71e55548532d48a427678fb91c7d25e1c788266789416506881e24284125898f6602a471f52784225738cde32f890a506941666b8fd2221841a4ea925e54f833e02a885267883863fc93864d988f66c090f60f78ca60c0812a0849a626a6871e2b09a814e1d4165068b824f091860838b022d68b6a2669a820a89a9a6988a32064894e4e1485324b93aa49799ae214938236693661e6819a3c896a9573c4226b155cb2d68e925598f6a50b8ece3ee4f6755e83960cf8e2613295aa3d9805556dca8e251a03a01455b32a3863956bca5e7c255a366c9892127991921ec88e21e98d1564c212366558b10695412d8c8ee2d85567215a101555c41a54f52ef2638b0648592ed554ce12640549f1e093a9511c86657c53d732f83ba4a0819210d9a614a8c98e2c192a142eddfe42e9f294eac4224ea53c70ea9e4d46ccef610b93d53ccca7a2a28ca93bbc03e0ce9ffd3a2c59e62885a528aca2a64d4d3b3cc9f51326cc9a0f44bbf3a88bbd31bce8a3828f712f7daaa4109aad26dc4226aa40eb08080e9203c22a555822a6888412585432b1399ec908ad3c62038eee203832a08a911226d9565265cc4e04d899526dc3f2203c32a08a9112511870e56447db56e859d08ad55208a8eee676422b554870e34e841e0ca949e1e289b62209aae669889e3fc8cde0e1833e330812e1e5988665b882a812867a2038bde1f691b231b80ba6418a3208a549f554870e527555356295526a9558b562903a4119aa9562d5526ab549f34e841e562529b009949d469d7522dd505f31e8c9e408432b4f1832a10592990cadaaa58595ae6a9832a84949b7293905e5688a4e41789b65c99aaa6ab903a))) (q (q (ReplayFast.packedGroup 6 0x3068706000a0ca16d435749785aa0d58a4e2a18d7a7f19ed67e98d6e11ba0ce4474d7b16a83562a28a7a2a18a4e49780ae16781760708d7a6ee9bb67b49d1e7b18e2e35a8e6a4a79086823916e2749ec21c281f277c85d615186627a3890a42f860a3d8924507cc61607c985535ec35616a8a86293925e02b859e4738d6259e91d614891d27858d7a7c551d759e85224749f167e885ca11b969a443861645889d27e451d3038929e4a9a08e815846e1c19f0a0008e5717285b5358ca4e16a8a86473925e3d88b5e42f91d23588e5635b80e2306929e11ba08e1519e09474c53a39651cf7599d5a61180e10d5c0ae16785aa05d835675a910b020829e072435749780ae16a83560a5829e73e9d1e75985d624b8e2e35ba04d0d5d25e02b859e16a8176072805a020809a7479d661ff8e2e35b8355426d1ce45b4f0b17285d677d4dbb36a8dba7c44e577858d7b7e883b715183b611b4d637c29df611b85d6443916224b86611f3c60a1f34cdf2e29aed306ce2e0d5d11e4218e6502bc3563da80ae7d49f5a7d78f0a0f249cf3379dfd0f2ccee5cc40af0d58f6a02b85aa49783ca7ec828a07094850f2d25e0d58f6a02b85aa29381c2521828a7b29fae38b83c90d5c35602b9f5e2939ea67d68e2e3c183cb35b9e86205435702b8a4e16a8a8629e8a8a070835649792b50d5d25e16785aa05d83ca6ee9bb67b49ec638b8d6a39a929e421a08e45b848e39589d27a39df20d59ec10f2d25e16785aa05d80621ff910a447910e8239086458848e39589d235e80e27219c8a7c59f920d5d1c2183870a07cc3ca26140e335b8b5502bc0e2306925e07c83567f19fb27ef9ed635b88160a289ce018911a447910e4bc92964269266458891a7c6810637d86667e580ae36985ae1d784dd0d5d25e0d59ed27b39eca355828a27397da499916e475435749791ee7eb9fba2738d6230383565f651c3183998907cc0e207c8c1b7a99f5a7d78c1a38d426326c89ca0b19f4d07cc0e2497826207c9fc67ef9ed6355912507cd25e07c9ed27859fba39591c230341f349791d27b39df207c8e55474d25e205910e4588e5647452b77f191ee7b5512701892b5098c5aa0a5925e0388f620a09485038c5aa0389126098527f7eb9ed20a2806204189b227197d67e8512716a8f027d49ea67d69f5e3c28e353c0c0b64978f027f19fb27b5828a0188816446856a42689020419fa626c97d53c0c48e1729126823910e45786660a29eca2059fad098c5aa038859e49f9ea67d69eee0189f52205911a15a909a2409f4e5f589b23c09dfe02c8262041527f49785aa0388f6a59e85267a39f167c3806235b828a49f40e34b380e14cbca3e3c352df38b8e7d4b3ca3e4b38f0f4b18f363c392c77f19ed212380620ed87fd3c3d1ee7b19ed635a8e2e832848d038c0e23c392c64b3dea67d69f5e3c18e354b1d25e59e522f1678aa648b9eee3cd9f153c3cf0e1499e8d3c3c0621499eee7c59f1a3c38d6e4adc28249fc92e4bc525f3cd8f1e7f152575a18c39491d4865a6864e5bb40e33bf924648b80e23544d7b7829dfe7869e1635e8b55354deee7a39f167c69df620591c239540e33bf8a3e16780e216b860a3549ea67b49ec67b59ec238b8d6a246a04d354c5ae0188d521ff910e45892560978665495df5a46dce367d74d537829dfe7869e0611b91c227440e30389ea67b59df21759669038cefe16780621f380e23549fd2474911e443908645891b638a40e31f1876e37284d603880e600981763878a062da8ec630e4e2b7d68e2a7d7522f1678aa648b52473bf852648bdeee7a39f1647bc81644391620a091d724b8671474de1a38d9e1546dce560979f9624692f1455cdbe14a91ed453c52a2a9510309492d1357c0c635750f30a394853cecf3a09a85c622c86664759a59337db3233750eb0dc9d0142fc0ce14a87ad415cdd63948ae23be4fd743790fd3d7cab62dc4f2b27da0693c0c5262a94eb31db8c1d27ac0ca05189ea28297b91ebc0820a787ad1fcca521fc489b16c8dae37d92662264eab0a595a62df4e7f1239b0e3194e57097922d364cf025304d5f0a68145350cdca3874d233649d51337caba5c74cdb297947d31fca5a09d947d221da06688894e67e486f31f886e5b888865af4c7f5b496f622796c12cbce5664f4b232c89a562cb9a69225cc7e3ab889531fda9e3ac9919077c1de07896912ebd7162539705266ce462c690be15b498716790622c692dd228d3620f99349225ceaa63d44732288471223c3ea54f482f0709991209c0f27534733155823519fc8623a4812e12fce8a40744132d487325dd41671048165108c4be14f416710881650fbdd427d489c67d3416733683ee05997f1106ccca5d841a304d9ad1059c16641081a10f1dd420e3c24a77f41a310881a231f93820f1890a02a8e920e3886636d90ce562438f24280aa3a499b2679942a508833e33a816665ea1526ab8b86312841a5508e26433820e74a888e1aa838e36d9306) (ReplayFast.packedGroup 6 0xf2925e3da88aa2dc89b227d88c60a088e7522947a4169481231dcea7599d6a7568bd238b8a5e35a90dd22acd8a6068b5281a8e1e34b901e1eec72675c908e1ec470714c80011b7dcea7598a5e756468f73a827e005468b09c9de277792de76b46831a09cea0949cf91a0c25e09c9d8d195c27275a45f733986162b6870a64f45bf6478cb264443cb0f2854f3d8852b497843b5cf868a5cc44335cf905a5cc43cb000809614c83c36de901d0d5c50a13c9f110cecb9e40b42f354e954640f95490b4dc9671c8b9e6e441f374e9d6a74b85b21989166457a0b22ac854d078c48e172a099076de060979d55074c2820b441c737286de1db89e5058dd3a759816273e413f43185be16e9e1902fdf367589fba30b9e11000c5aa00084e202f9f5a7d78f0607481da071813e7bb99527d581e23da9f5252197322d08b265bf8b4a5c741e370b9c322868082032a0c2283a03e38741c707480be7d69f5e3c185aa0a781e104fc1d203381da16a808202f9c2e70c8002138859e05d845204f81463138b4a01480560ce8462249860e18281c5076c0be7d69f5e3c181da078cf6a0f29f51076c1d216785aa05d9109074c0be75080be1679ea600084ea7bb85067d587ce1389c3237286de2a981c777f9f4a0f7893624781f102fd25e00085aa16780be07081c607481da0bc833216785aa000925e02f81c207181d20bc81da3da9b32521971e19186565a696ee19080ba59781e20a39e0d0ccc5aa293925e2a180e27b49ed677c9ec63c28d6a0cc8b55038d25e1399f1a7c59df63c280e20ccd086099892e45b86690bcc4e2033813e0bc8f625218646195969a1c596ed0bcd0be1a38f6a52186561e296ed076c1d216a80be07181c200084e216781760318e5a2d2805208d896e08c41d316a80be0708002138859e02b816a2a981d27b59d1e77c825e1f39ec240c948d074c4e22a98de2293925e10e84fe7599d6a6ba9cfa38b8d6e39a82f217587ce4a792a64ab90862c08a8675591ca498a06245b9d5a40c891a257893a01f8d123af866a25581da07481e236c8c2641e88c60cc89d902fd25e000859e16a817602f84327b483567a399527b395e67b1910a3da852a7b2435702f84327b59ed238b9bb66ee85aa497800213883567b38daa0f09eca56f9df21758aba09a8ec2498915e24b86690d5c59e453835510cd25e000859e16a817614084e610c9f127c595e67c2910a3da9f0e14aca525c3443316a800249795be140808213880ce0d58f627ef9e1247d9c827ee83c27ea8aba5c3971e2948afa2bda0127e78bf231e9d8643a92fd0f0c0ce020829e27a435703385aa0208002138859e05d845257990be3728a163da8926015855618298a65c397425b6965e22a943d02fc00202f9ed613f9d6902fc00202b816a37284e21678aa649780be3da82f27b49eca7479df210c9ade7b142f31388aa613f9cfa75785d609a8aba1f39d5640c891a344909a19a416b05a9d1e1429ecd05ac50213f9d6102fc00202b925e16a859e02f816a7b49d1e77c8e2e142825e1759ece28f87ce7b19ec235a835505ac16a00080ae497859e14084fe75887ce0bc9d5505ac0be00080ae49785aa1678f6228f816a7b49d1e7b19df238b8d6a09785d61f39ec20d5c91a1a0416b16a8f6202f800202b84e2167817611484fe73e87ce7559032246816a0728ba60e4893607cc3c2593416b00980922049d061d496f6753877a1b396b902fc00202b84e216785aa05d829618391c245280da135835234a856e239928902bd98e13f84e674b40030009f5a7d78f067a98d6e38b80ae75085aa02f8f6a7d4816a29381c239a92a6815846e7d38a822a589ce16a9f5a3c19c2e70c859e05d81f27d282f340c974105adf5a7d78f0638b9ea616a95be77f85f67bb816a7d595e614a9f4e294987105adf5a7d78f0635b8daa2709f4e05a928e0bc8d927d889b20b1416b7d69f5e3c18d6e49b8e2902fc5aa02b800275080827d69f5e3c18e2e7a9859e05d829e072807735b8a4e2a18e6a6119f4d000c5aa0d58f6a01d925e0709486000828e7b240030d58f6a497807616a81c252180020a39fb1000c3563da925e01d85aa070948659e80ae02f8a4e05a87ba35b8b564a792a6823a0561c18002395852277d826a7c347bb7eb826a785416b16a81c2521967a293859e05d8452337816a47585222a08a9607c87ba0a39fad1eecd6e2d5929e4a99086823a05645b870627480023959f0507cc70a07c40bf4979d5e07090f101dc3563da925e02b85aa16780767b49ed67b29d1e38ba13e0a49df259e85f61489e8d01dc3563da925e01d83ca7ec40770d58d7a4738f6a49791d2091970e59e813a5bf852214e8f0a36e8666459915e82c926201d9f161ee9e1501dcf0a38b80762c18ec101dcd6e3c29f0e78380be306846e1c19f9a01d95e637c51d316aa13e16751cf56f85a937cdfaa7c39e6a37c84923f89fb535ec0ae49783567578f6a0f249c327087f116dcd6e38b85ca)) (q (ReplayFast.packedGroup 6 0x88ba01e81560778eda3b78ed2014901e1c38fba27384be5e098a2187808a0f19dbd077c15601e80f20008d1240781d61698e520778efa2108dbe7bb9f5613e854d077c00222e807a05581d61698e5203c9dbe4078d9e7d68c063b581de3199f523338a5a23141d747a901d055c07a22e80f2301800216785aa7a981760558eda3b786120148d127bb870e13b84ea7d59d4280f88e5055c59e16a817603c9ea601e88ba0008c26344870e33f81ca0098082750850613a9f561df9eed01ec8ba000867e05588ba3bf80f27d68002364870e273807a76f85a639481d63dc81de3be8da60ae8cfe10b81d90aedf5635584e22dc89b237d928e4768bd27d39e7a27c9d42046838d077c002394901e36788ba03c9f5a3018ed62d48b4e319a06a3329f4e08a8a5e2eb971240f9709075c002394901e367870e03c9f5a3018dbe3d685363199f527508cce31f407b4078d9e1c38efe03c9f5a301800202585760129f2a38c81d67d58f72355807a07781ca4958a4e2a18dd639a9f4e17792a6267a06243f9d41077df2a00e816e77f85de17981de0798dd61379f4a236965101ec096012901e3678efe7d68ed63b38b4e5a18fba353927a01e8f827d041d7025901e3678dbe147925605b85dd055c8ba000859e055812e4078fb636c41570008cda22e407b111984a7d38d6a24e809615d81ca7ca815605b93ca8009dfe79392a6075807a0ae906d36ac6ce7934d7b76f81db0939dfd03cc1da08d80f210e4ba71299469209c5aa0a7853d03cc1da4078c0600088ba1c389ce03c8eda3b78ed20148fba19f8d123a286121878b2615d89fd19fd01e301867e32c40f322e870e2738d9203c864634440f322e901e03c867f3ed812d03ccd9222e870e27381da0008daa16785a619f8d2e3758ed62e985ba4878cfe26788ba1e1879e1e486ae03c95de5c0882655c40f335e80f274e85b274b40f3370903e5be80f255a4dc355d80f25c1467f1c385a616780960128c065a1902611e8cca19f404b0128c0a0724dab22e870e273800233699d240785661268da9319d0261599686012856d076c0023018dbe80f81da3199026332901e11f812e02a4c673928ff645d96852fce03e36f853204b879e16a8cca31191464cc817649541db076870e22ec8ba0c3c30e416904e5d1430f5cd90425ce41db301830e00089ce0768bf23444c0711284521674bf33b780523b4a03e36f901e5608fba3018bf1076c0020c3a03e0768c6636cc45232cca8e246d33a04b41db0c3800222e891a319861a187853a076430f0c3901e0008dbe32c847d193d67e59c905a59d430f193870e0c34dab10b85761a0464f000864e4e3a03e36f901e36d916a3ba845e3938e4a167943a592847a3f0464f19389ce3448646364d69e35ed3a25a84d1346b967d193c64e0008c662738f5a336853615d868d337d03e5204cdb30999d215948e70209255193c8e622e864e4d94cb31178c6714c859d309c59e3949061301cf5a4d187c21a34bf316785aa184817684e80ad2e9c09615d81ca05b85b91a3c9e61a34b570a58f712d0ccc641d4b272c984e613d9ecd2c9de8e1409f111c4d3661c44ac7362853241f4a737c38a527c2434f3cd8f4a7eb42373cd8f427ee411b394861e08d8aba3be834e0468cea3738a726124aaf2ab9f9d2aec61e48d4aaf78292d27c24a9733a8ac50f8d30a0f84a833738ef9285c9da16749ff285825227f4a1777684f676b49ff78484f677d45bb16e9dfa16c9df5226de1277e9e1677d8e32355889927ac62e24d492f1ce892d16ec5ba51349e70a2827277549db1868935274ddf278086ce77a496f1c28935252d18a7b3492f36b83f9210ce523758949153c49a75040d70228841000c0020359f5a7d78f065cc80020359f5a7d78f06301433b2978a5a7d38f2a7d440030008f620ce853214ad01e1c985290cecf623da80d67d680021538f2a7d3833a76f8a5e231d70a5c4903e5c5433b28f833a7d3454f00085323d8433b362981a793807a35a80964d19b7a1be9f620ce9f4114ae0c6333901e40998a274f40d714a80023d880d614c8cce4078a7e6de8c9e02580a62ab40d7035854d041c05e041470777885ca76b468b06091c1035c00203583cb126901d0c3c92e22e40d725b925e00083ca362868a1c1970e4d5967a169844a3888e1a26c8dca37088c6612a0c627d89fe47c80060a98182035830e1cb48c723184f276b95ae7c5496f1a2870e000868a3da8b6a81a87060008d8a3878d2e40787bb48387b910cc4325bb48ab3c29f1a1719e191a2c00236287061a2981a22a984a1cba0c522ac7061a289b222a83ca169925e231828224d87ce25b49cf52289c3520903e523496f25b94691a2c002362870681a83ca3888e1e3da8dca1a2895e25b9cea7599d5a297951e548903e549496f13c9dae7c58cda7c2468b81a925e3d7868a73a9d6675a9d5a74b8e2e35a8c664ae9209257d4c6532903e52f491f7c79f0a2e79e3d22ac0aa1c18002) (ReplayFast.packedGroup 6 0x2579b7a1c980a602592427d39dbe0b68021098df5a355901e16a9ea6303911e421926639c90aa29382610ccc0f23d888e6075c06a13140f301a80f27c59eee3cd84c601a80f274b9eee0758f5a7c3828a0cc428f7bb9f160a39e8d0ccc4fa25741d701a80f274b8a9e7c59eee3cd922e35440f301a80f213180d236f9649034d25e0349f5903cc0f201a84f903cc1d603c833a01a83ca0cc41d707580f10cec0f201a80020599f5a14a83c202980966689dbe0ce870e616452b75080f201a8d8a6069e4e00094ba0ea835e76f89721e5934503cc06a03c84fb1c394b90a1c5aa4cb8f6903cc06a03c83ca0a144a73da8a3e4b143cb0a0895d012e03e01295810a1c06a03c94ba16a859e05d8efe00081667599d1e35b8286072805a4bc9fda443916219885ae17185ca73e9d6a5c8842e44484a50a1c06a03c9d6652e859e29382863d69d5e3ce9cfa4ca842d03cdd4252e870e03c42cb7d68d6e7d78f6a0a59dfe299854503cdea616785aa30180f10a6df421ce9f4903cc0627d681763bf80f202687fe38d9f4e4469f5e15a8f5a2409f510a3c06242042877478f6a3589d69077c5aa0268f0d03cdf5a3bf8c3a01281de46d406b03c82867bb829a0a19f1603c806a388980a2808a727c2828e36287c2126981a1be9f1e78f97667bf428f7c58d6a38889b27bb8f367a3807e13e89550a1c0f20a1828e0a6c3ca2c9428f7d583ca654428703c83ca03c806a00085aa25e82861399ed23cd80aa388980a7b2828e0a4813624d9df233b85c658880ba4dd428f3888a126ed808203282c90a1dea64078e2226c8a027d39f5a35b807e6029f52294895615a92ae360907e2889f5d03cc00203c9eee74b80ae0d58d8a6069e3e0758529054d25213d84f275840d33c19f5d01ac00203482867bb8a1601a8f722c999020a79dae0ea815278f406b28582867bb9f160348efe00081662d0808a36287c21af849a0a3981a1be9f1e76b9e3e7bf829a01a8f7a50b86ba208429b0918efe0a68f5a4129df622a9f0a056866a01c8a5e6034b437c5800205985aa0a7829220b9f0e5798cee29c870e6814a170a19eee0349d2e02b8356362981a78f80023bf9f160a38529208df1e7c2891e29791e10a3cd8a60680964d185760709b7a1af86fa7ba9f1e7bf8e323598f7a39992a64328faa2e5a09224742870a183ca03c428703480f20a184e616a8b260a49df217185aa0a79eca33b8f6a50b9ed200081661ae9ec6294828e2858bb263a428700082867d58f7264099520a79dbe0ea9e4e054c72243a837205442870f2859e16a829e3da8e527d4942e0a19f5a00081661ae9f4e294828e24d861a7468bb223288210a3c1c268142870a78cee7d440f3000838e075828603c838d034c28e0348b420f29d2d2d0c28e7bb80d20d58a9f36283c228dd81a78f8002025852b0ea9dad13ec56a4ab8e710cccd8a73a9d663bf901e14a87263369d5a1b78d6a39c92a68188bd21fb89b22e58c0238740f307580f2000428f03483ca00081d603c828713d84f273a9d62362981a2a740f37509dbe13e9f56362981a4f140e30a19f51034c5aa16781760349eee02b808207280e216a80ae02083322c940e325e85aa0349eee02b80820329be62c98a1a8309f0e16785aa05d80ae02081ca3018cee0a3932628d40d316a859e05d838e02081ca034995225e80f27a99ece0cc85aa167817602081ca034859e3da8e5203840f316a859e05d808207280ca65484e670b9f56286a0c21ae9f4e3578b5e0538e1e0dc8d822d09e4e03c9f61357c59e3da8e5216a817602081ca038c936186932a74640d316a859e05d800205980d27bb9e8e02b8b2602081ca29383927c38b5e3578f5a03840d325e8002059838e03485aa16781760e3808207299527a99ece0e49eca0cccb5e3578f5a0cc439333b828e54440d316a859e05d8082072995230184e670b9f560328a1a83080123648b5e2d38d5e1eb8e1e54a814e01492060e480d23479d1a23b919d364cc0600081667d48cee4f98a350e3c0ae0e39ea5041c0b6041424f0939d8e0969ce9344cc7e10e819e0bc4cdb8318fbe6124c7f6a29a7e40f9a8d319d0326484baf32092c92aaca7e3278aa92b1da12681903e6834aa3545951a40f95112a7c3aa7414a970ea9e3d0a1c2862a84a5b68c81665cc464f1938166618985e411986928dd58229f8cce3479d163278a9d273d35a637499f3fe8e5d24ec166617841e52c46cb28386c9239c8e67ee8f067ef48e73c48f267f148c77c39f321789fb11dfca963e9467f28d9fc9111dd3a1119d69179d06a77c454f80f946d093c24e09b9cf913bdde276b85e276e44eb7b59df217e9ec1111c5e274b43c73968b5226741df3fda03e17b417f02585760729f2a05b8e3205f9dfd03ccb9e08a407b00d8049000c0f27d6800201e81de0f18439077c00203c807a1678446276859e7d6843a077845d111c07a02a43c73c98ac67d5438f13a9d41077cdbe055cf267d5407b03c8c06)))) (q (q (q (ReplayFast.packedGroup 6 0x7d69ea6750806202d89b209783e661f82de1059e4e5fa9b524d74077008853201d409b19c9166457a0b22ac816202d84aa0968d027ce80f2785407700d824601e802204b81c2167834e000816630184e2043893e3619d5226c80620928e524ce8e01018df5a7a99d42018881602d82ed00dc00e01e802200d815610f40370088532003807a3018022138859e04b879e1e1879206f80360268a3e01d8dbe4078bf23a642637a994d27d3407733180d201d80d200081664098ce23fe906216b8662459a05682c81d602d825a4b1409b0d3869100dc59e05d81ca00b809209880362df8cca25a403702684e20d3828600d8249098cd1e36086c100dc59e3948dbe00d8c06275424b3c09d6a75985b6747400f008800e092829e14e8f71092c07a008800e000816602f8f723d8824a14b8021092c0823bf84e216781764e9812e1e787861e481be84e8cc62d78a86050987600f8a1e2f286a214a89d21718662459a05682c87fe25240bf14e802101ddf5a7a99f5e38b8075003c02213880be293824a3dc853e2d98a8602585763bf8002059800e0a282da16c9f3a7cb9f3635580660a09411092c02202f8c063828dfe05fcc0a56040bf3bf80020598022138824a3dc853e15d817e09195520a5a06a02f417f15d8096072816e05f424b008807a14c870e301859e05d812e0728cca00d91fd074c532055418b32a870a0628ef503fc1d20d9407b02a807a16a802214b80220929552091807a16a845a1698efe000816613882ca3dc8f622d98b5a394a06a0cc826201c861e11e8672459a0b281890960f880b601780fe0d687a61cd84ae3698ef90f8c16675986de75687ee68386f2650407309881662ab867201c9166458909642883e204189ca7ee9b7278443e3758910273e42637769dde73a826277442bb1c1866e73a848e778424b01e85aa008852e01e82ca0ae85a63d8800209284be0f88681092c5a63d880027509dbe12f824a77f83e354d842d0e4c41651442bb008807a0b282ba00083920a084bd0e4c0023bf85a63d88f7216a816673a9d624409cfa55f8b722b1811a27c86dd0aec5aa1699dbe750805e7d58dae7d68d563d88f723bf84e20e489b22d482ba4a543933bf8002059a06a2b1819e0cc426f09b9d410b2c07a08dc022028c53216a407b3bf80020598022138807a091955207080a215da06a0b28f723aa829e02fc33a0cc80be08d92d273e42cb0088532028425b33c84a9005dd6674e9d5a0058e3235a8a5239a40a301e80220e4807a070802255482463bf800205984e25f580a20a48296043c28619c9166815a06242581d602d927e2059eca2409ec5028c07a070802216781ae30180a20968132043829e3da8e5237f8e0a353901e153927a3ee8f8206591060c6425b55497d60918efe0008166138825a3d6828619c9166815909607580b649f881677c9eca7b18a523ce41d70759d1d0a1df5a7a99d427d49f4e27187f1096cf6a0b28286759825a74742cb7a982ca75043932098f7101ec022138807a038857614b80963dc8efe0008166003817e05b8d3e0728a4e2d7828a0b685b27cd9f2e0a089ca54342db02d8662459916282c926e21684aa6969fb90a2df5a7ca9f567d38d5638c8fd505fc096003833a08d9f5a77f9f2a7d5817e35588f238ca0d108dc2da02f417f05f9f59077c0be4dc889905fc17e36b9f55038cf623dc8022167853e05d808284e93a62d380521678c0636d823618683e2004407b008853201e400f7509d6674e85b21989166457916282c8ab249b8162165816e00381ca12a8a4e696407b0088dfe01280221388392130807a7d684a60a28f5a7eb407b0e484c201e8f5a00081660a080e101ec0220e4807a16781763bf8c06138854e30e81de46d9ea514adf4236a9ea5130c00212fc1662a84393008800205984e27509d66747825a0e49d5d096cd6e3bf8f5a28f9d6a7568c1a11b41d3074825a77f443310c816668f443f1e786910f2cf76109425f01884c220541d711b9d5903cc25e718406b28680ca830402303c802201a83ca05581d50f2d80a131834f0d38d3a7d6433b16e85dd053c08a5e040f303c8f62008806a52e901e1c38936053849a08dc5aa1678c2602081763ff8c39053d01e3018ede3b48eda18680523ee84bd03cc02203c8dbe01a94ba1c3901e126804b30185aa167808201295b903cc0223da8a0e01a94ba1c386ca05380f21e587c103ce03e3878dc6477870e16a808230e80ca2868ec5008c06a03c8022131815708d81567d6426f09b9dbd0ccdf5a7509f567d3826335589ca0199295008c06a13e901e0cc80f201a800224e802274b82623678a366de42637bb8efe000816616a859e0a38e520979df655f861e64f87324ca9299008c26201a80f20cc8022407895e6de8726009809612f868210b957e1cc4263167800201a833224e80f20088f72098895d0b6e09a216426307489362ae88d210b4023000901e3bf9f5a7509f5635582624839e4e02d843e) (ReplayFast.packedGroup 6 0x9802a13584ce34a875e1d48a2e15b4077003809a1c58037000901e00385a614591e9000c002003859e00d80960344037167809a000800e0258db602f807600d40bf13180a201089361828b8d028cdca592409b00080a9025cdd6184845d01fc13e42e403704b8b863328036261807b322902501dc4ba113860e251812e332901e4098fb65a1404b16f84c60bc864642e404305a9ea675085067d5400301280420038002145859e1498f722d68841012c00e0128516000c00e01080023528935012c00e0108dd600085aa16786121a18c260128f7201d812e1e18b86137929a29e8a8a25b40771848dd6135929a2d38841012cf5a1498612222929a19f8841010c00e3d88f6a372804a1478d8a0c5800e3d880020108f620128d8a003851e3728f6a00085a64d1877a2048e1e2d79299012cf62000800e16780431f3893500edea67509f4e01081e9000c07600e8f72003804a0008b5a210807d000c03a3dc800e012809a2108b522b78b4e025905601d800205980a2146857601e40a3003804a1a1807637585aa309929a5d884de31d8cca1e3876e1da8c51026c00e01f8075025c076012800e184807f145859d01dc00e012874200e8f7237580020598076169861221089262d6807901dc03a3dc800e0128dd601d861221084d62d38b5a4a6407716780960f0859d010df4e2729f5500ec03a149800d00ec04a3d68002059800e1d0803a16991560a9807900ec04a3d6800e375844e00e8612210888a7f2804231e8be900ec00e01287423d68dd601d89260ab800e01d888a010803a0128dd6167809680f844e4954077167934680f800e012844e2a38fb2407404b0038f623da8dca01285aa1478d8a0c5800e16985aa1478aa6000816601d807b0938aa101dc51e283808a5d6404b0038f621498f6280f8f6a0128b6a350800d012c00e3d8852601240632299a39012c06200380020598f623da8aa642f8049018c00e3d88f6a372859e1478d8a0c58f62003859e147809618180061138dca36288e23da80620718e3d018cf620038f6a42f8002059804b03f8aa1008c5fa31940176de80a61ee400f008801616a852e003802201280160289f127c59eee76b8f3600081661389d2e09c812e19c9166818939a7c2901e2ee8a95005c022005852e003807601e901e7c59f1235580160129eee3cd80020598022138859e7a3806205da13a091813a4bc82c601f407b02f801701d804a0039f167bb8f36000816600884e2005853e7c4879e355807a091857619c9eea058916101ecf361a44077012800e008807602080be3dc829e14b84e21679e8e05d812e0728b962938a865349f09012c02201e804a14b85a9012c0aa01e80220128f720a7852e038404b01e80820039f167bb8f36000816600884e214d8e0a3849e8e35b804a09181c24bc897e01fc07e7c2404b008807a14d8dfe012407b0039f167bb8f36000816600884e274b801614f9f1201e9dae02a82723dc8672459a0624e69f0a12f8b66554a06901ec0aa01dc022005853e025800e7c59f123559d2e7bb8f361388f7215d9eea38c8c2e77d816e0a58d3e0729f0a2938fd5005c00e74b9f167bb8f36000816600884e214c82820a3400f00385aa008852e00385a601e802204b801624d8616332902600d8b2d005c00e0a8801501cc64222a85bd005c00e16a8022074801601e843e00840373328565005c01600385a63d8803601c8cfe10b407300385aa008852e0058f7200d8a4e3d8800e16a85a601e80020598c0600884e2093812e1e78b86331809a01c8da229d867245890a2041817e32c8da601d88b21709e05041c61a4da81061719b6273e9d8e1c2805e4348ef5041c0ba525409b0939f5a7509f5676f9dfe355805e05681a683390b100dc00e16980163d88f7216a807a008803655f8b7204b8c460464037005800e16a8002008852e00d407753894da40f94e500dc166138824e00d807281a89b219c91660e79096096810676392d277640377d69d427d59dbe0cc8d56017a06a26c9295005c236003c07a0038036005806305580221e781c21a4401702f801500dc016008852e008807a005853a05595be0008166138859e05d812e84e8b96091813a0a780367459d5100dc03619c8aae459a05611b9ece4b49df100dd49a098401700d80160a58022018853e0558246000816613885760ce809a7d69f567ca912e77f401700d81c2008807a018878604b853e0558036091800e00081661388576120801675489b20928672459839e09681e207780760438935096dd667588d56403424b7d69d427d59f527ca8d562fb928e058d26e800401701e800e0188156008853e15d878604b8036091800205984e20cc867245991620e7926e00581e201d89360ab810f18b8cca15980f32f98ef101ddfbe7ec8bee7f1406300d800e01e802201d893614c80f2034859e05d81be1e4879e0a58a3e09180020598c0613881ba01886723c3916681581d503cc59e36f861a1174063)) (q (ReplayFast.packedGroup 6 0x178ad624d870a06280463bd41032e18cca4e38ea21618e423ba8dce3748ef202f802a2df8ad631189fa40086ea2f090060af8caa0e5899901dc02602a801a04089da166405f03c805e01d410300980aa00d815204b933a1e787921e1814a00680023a8858618c88ce23781560a780f20404157332815603c8b7629b8ade2df8ee231189fa3f78bc20af9001055c15a81e4153052853a00d414b00980360068002052853e164824e0a880bd052ce422e68dbe3b98e1603f821602f40f303c8f4a3cf9f5503cdf523d09fa9023cb362c84037009801a000927202a8abe00d808e365814a15e81520558936126877a1be862e51080f1055c00200692720098abe00d8d9602a8592054808e3a8849a60682aa79e8f5208a94a624784f67e79e6e2e79fc1054c00200692720098abe00d8d96023808a052859202a80be06989fe35e40737b3846e7e7405f01786722ab9166815846e7a39ece44f9df100ac0720558029052c036023808a125407776f9dae01d9dd904fc16a2539396221407305f9d8d00addfe0959f51006c002006857a026890a00a80ae009801a000858606387921e7878604b938a4ce80720529afa845812310e811b563937a50c962101cc002009809a063802a3a8853e046812204ea02a1e1879e1e4803602b801a057807222a892a02e8556040411b0008026026818e00a8ea204b933a02b87864e2879214f801a161890a02f813e060814a6be985624a88d20468d121c1414b00d85ae15586161ab81520529dae773873a77241530a69eed04fc002026802a006858624280ae04f8151063c02a00d80262af417f76f826a775416b2b18eca410904e6a0415f7bb9ea67d79dfe0ed9f4d052c662459a0560528b467a39ec224b9eb5052dfbe7c49f8e7dd8dba1ce83f904fc27a076406f01b9439011d006011407744f9d8d01bcada063402b000801a15e802a14e80023a88002006802a0098586579980a04f8abe31f814a01d8a56289405f7a9805e77f9f4e01b846e4299b6d055c27e0949e0d054ddbe7789dae05289b6763414b76f9dae1399da500ac0020068e46114809a009802a2af812e2e1933a332814a0548ea2055815e058c93617d82a1057c0523808b6d055ccca2e1800239180be2dd824e17d8935054c0b60ac80bd052c0021618019046deee7d785f27d240b702d811a7d489e6757411b09d827e75040b776f89e673a40af05880ad025c42a109408f054815e7bb405f7d38a567d4401b025801a017808a009800236580aa05f80c6164852e126981a4548abe1e5814a1cb808e08a94a6247816213d876610e40af7d78f127d54097017802600685363888a021f0800660280020228d9602a817e069813624d849a6068f5208a82d204683ce563943252980ae588937610e405f0178026006800202a890a02d8246025859205581633c78f427ef415705781ca055415f05481d1025c17e02a9eee7d780967d5815224a8f122af863608388d623387921e78103563843a50c820902dc026000801a02f81de138859205a826e07a8f1e3a881c5017c02600680b60178002006802602a81e21648d96138981a040892a13b864a05883aa10e41031388d966068e2218d88d60ac89f600c87aa1c9872e08a891e13c9d5a7418b9e75b405f000801a00981e21649f2a7d7805e02dc5322af405f76f9d42017815e7bb80b60918d961388e2260689b2793835e0408f2e42441eb1959de1071c0aa24280be2dd8ab6071827207c41e30068532009800200681df16480be05a8abe02f826e1968ea22dd8ab609e81c5074c35674b41cb19c81f2459a0b20729f1a7cf9fbe16c8859072de823e241c77789dae76e9cea38e8e7d069c7965e7416b1a39d4276f82767d4415776f82ba76b410f84b9625034caa205988b902bc156043401b02b809a16680d205a817e1e182921e4879e0a5801a24a809623184460558cee588835e058809210e83124de95e2082401b02b809a16680d205a817e1e487861e7829224d829624284e2233801a055843a33b8209006df527c39fb20068f1e078417f0ce863a24a416b026870e034416378f85ca79c40d3058809a00980ae24a80961e780be194869102fc0d202f4163009809a18d88de23380ae1e1812e1e7879206f933a1aba07a264815a4cf903a414867a66c415b576903e829413f04f81573c68f4a7d7413f7d4810f3c79fb102bc0262af8026166802a02b829e0a480760ce863a0438cee7d78f4a64440af166802a0208036009809a00080ca02b803600a897a61e8d0e602811a37180762e29b5e70b9c8e2be840102bc7721eb80ad046cd0e3888a12830410f3c68cee644410758a840e5ce40e358c92f9034c2f2411905255340bf84a953d02bc63a18d88de1dc816e396823228489ee2d28695026c02602a40977bb9f2a1789f5d01ddf520ca9f0d00dcb267bb99527d5402b0e380ae7bb40273a48001003c0ce0db878a0de9881000c00200385160038036407800201d9b7a) (ReplayFast.packedGroup 6 0x8f8e9236d87b6034878264c423f41481fe08f407310781fe2198242059807202a8e924fb951636d90ce0994073059824207f825a219833e09b8e9233e93ee5459a0e67f8db63e583d201c86aa07392324bb9a1909bc86607f81665459a2a68399fe09081fe10c80020cf83ae0ec8a624a09aa248f821248483d22908a69096d51654c80a9030d4f20be81362da8f460cf9d2a3128e262a48c1221380c2224875e096426704d94f2313833e389879a0c082f61e0825a03040eb1f685a9030c05603080e9092ce924078db63a282160f441ff0909112107824a1e581fe099826b20a88620004267541903e542424b1c38249095c8de00e4187061997d092c2420959112218824a65f426320a8001097c592628901d096ccea3c88c9a5eb42571e58241092c002061c82a061904641499f1085cb2e2c6993e50e8eb507fd4fa40f94f503cc1fe41180f107fc4160858249066cb5a0668c160d281fd066c2123898199094d3126d242431058241093ce920708aa9090c242092c166091d60240f9605090c206090870e03f42431058216107903e51742373c587c63d842171c3820502cc8de84280b2694420710580e107cccba27741ef13e8abd075c29e0f1408f0758a7d01dc08e01d41a331381a107acc8621e406708a8065078c8663a041df2198f65076cc0a31841d73028321074cb923bb41cb5169455071cd8245f41a72129441063c942461418b2198ea25de9445061d9ee40f99e905fc8a601b4163687903e686415f41499c9056c41e03441574c3937d041c10655041533a581c22d98bad052c88e5fb413b66581665b141274c895ed048d66605997cd036c1ba0364103040811b0fc84065234103599841e52b40ff03f841610a948d03fd57603cc41e51840db2da8125035d7c60599659033c3f24ff40cb37a80fa14440b7308883102ccc822fe871d02bc91610a841651940a310b85a100dc0360e49479026c38a5b4402b1f2802901fcfca2c7407368399fe0ff9a2901bcff21f740675f08166595404b0e097b1010c0424229065010c282099827a736402b00a846a666402b1a6802900ec9ba4f7402b19797a1009c20e0a840231d887a5006c80e2bf400724398e1000c0023a4801a008800602a914224d402300685220008e9202a801a008802a1e78526000802602b869100ac0aa001802a0a58246008800205284e200680da24285261e1812e03c84de2e58dde081806645986727a983ee3839f4d00ac0aa0018002008814a1669afa006802a1a283963ff8ea212880be02d806e04b402b02a80060068002052859a06080226be8e46036a116090812e2e18cca05882b1008c09a00680061888935001c01a03f80ce001803a0008102249888a3758e9202b8abe012892a15e8021009ce4246e400700080063a480a9003c76a3ac4007009810201c803a00680022af80be01080ce00185925e380a200391f670b4007006800201c81022af803a02f804203580b200a80ce0008716022863e5d680ca5e988d628280063a8807e62040d7033861211d859a1e280d5040c01a14880ff0008e9200e80fe02f40a37209c321409bb901fcc924694043093859201040730098072000855a0064073149801900ec02601c800200e85860068c56054815500ec0720008586070803a164801a04e863e02880ae04088d623781ee2af843a010829e01f803204641031938a5a010829e33b810101cc0023a4807102cc716166407301c80a901fc1022be807501cc0b201c803a00680022af892a01f857a028802302b8042244875e13a802277f850278440b3006871602c41037d49eca1409fa902cc07200e801a166863e23782a22a6808a02b9b421e5812101cc0023a480aa0068002390893637586263ba4047059830d00ec04601c801a1498f6e2da8b6614885163bf84e209180020408586348807e02c803904fc88604f8143680903e67f40b3459915e8158ab202c846e7e99e0a41a9f2d02cded61799e9d01cc04600680023d5814100ec66677f9d4202c8039019e05681881d601c8c0e7b180662564047000801a0118c560548102161815701f8929008c1567d780227d2415717585ce7e541531138e423758d1a45a8d4d052c516006414314882ad011c0aa04e801a12e8946000801a113804504ec01a189893602a410300685220a840972c48b3a68540772cf9a5e69f8b066a5405f02282b1011c91a7fd40370cd80960f2401b00d8026000801a39080aa011805e4e38b9a3bc8eea2ba8ae634c8d363738076040812e33298ba04b8b86166896e10b4103000803600980aa011805e006938e2e68ef22ba8e423ba8d3234d8dce01d92f602f80b614b859a04b842e0608b863328ea23ff8186615407701d8292164853d01dc16e1e7812e1648b8614f80c60208142311877d017c04600980aa27a8019011c036052852e054814a00980aa2428036138801a00087861e4879e04b8b8633280764e38ef224a833a1618ea2040824604e976a))) (q (q (ReplayFast.packedGroup 6 0x218802e0738e920788cfa3e587263ef8fb283ba0e226f81765248f623788076022810202b842a35697365b196968438fe645c9889040ccde522408b55a903e55c407703f973900cc03201d8862022802e67881fe176408b0988be265d407701d8032218802e0228006000812620a822501dc03221884e200b80763a4873e4078db63a2808a0cf83d23568215022c86200c8102000882a291903e5e583ea022410300b93f901dc07600180eb00080ba038c82a66040bb83799e501dc002061998220aa0de01d408b000882a53b40775ef811a679403313880321ea886201d88da24d407702b80331e28862138802e01d85ae24d886a02e80320738e924078e8a150808a59696c65cd96ae5ce838a83f867a3fc918e46487e1022c20640f810101dc78a21884e200b893681f89060cf824a073403351d96d500bc02e845803200fc70e038403300b870e0548abe00b870e0548032388878a1e58076211912a233803e0979b7a483808a00080ea073403f54d8e22043844e13489121338f223768d1634b8d321c0803e0d08c323f08c4a1b1410f54d8e223ff87d233d8372047810a0de836e59b812a0438fc23328921043c11e3458e9e3f790263a281a231d8c7a0a4829e0438f9104acd463e081aa5378d7e533407701d912a00b870e23480e101dd12a211901e23288ce00b870e054879600c8e2204a8abe01d825e5e9808a00081ca0ec81cd04ac846407944a0908586069407700b870e05480323888ffe2118ac211590da31c901e41788ca4ec8cf60dc810a0de836e59b807606994de15891e501dccf61fe859a0a495aa0a786a621780767fd410f2bc8af6268845d01dd62e01d40eb0ec83ae65a9d9a1429cdd00bc02e1e5912a23480ad038c1ce03783e601c9159037c0e2043402f00b8806077402f3ff884600b88ce805815e2b0402f3ff815221180de4ca8e92570956603a802e1a8924a234884605480de4ca8e9255980ea5c8812a4eb40eb6de80e904acffe03795c2211932a3a4956633281521ea8e8a158814e000823604a836a052825e010826e0ec83ae52d414b08a8f9658481c601c814a82081d9071c23e099a10e40f81d904acffe03795c2211932a3a4956633281521ea8e8a158814e000823608ba0ee06880424839d7204a8d2e07181ca0ec826f270823d08bc25e7f58c3a33d812a30081c5053e13a053a0ed037c15203787aa44493ad037c15203791121ea41a34079b7a16a40df2118152068804e08b95365c88f2261580de08e8ce61ea8276388826e09c427731382b663e995a4ce919e33d427361597223888b7e33d89a66de905d09bcd1a44541a313681a201c80be0fa9159068c1a208f4267040973908bc04e08b424313484ce34b803e1ac423f5cd8207522840659841df1e280ad076cc2a3f992e645e81da1f9979662a88ae64a41db5b1965a2f6969502bc0ae0b9936a0fd956902bc0ae2289659054c15204b8cca5d881cf06897465cd90465cf41a3323973a40e9731063c79e55a415304b8cca3ff95c2063815244a88d2456418f054879e04b8cca3ff95c20f9810d057c8461559276202839a1a8415304b8cca3ff95c21e78205028c1c23a58b661b89af220b9ace83180a104fcece3da407310780520fc800601c40531c3805101cd4aa40f94ad014c3f201480065fe903e5fd40530fc905241197fe001c41e063800601c81fe09081660578152014813d063c41e001807207f82420598152059824207f80060579a4630d818e08f9a2e653951a05892be3e88d9a201923280681ce66692164baa0223789fde68488b628a898a0689a01063c00601c81fe09081660548052059824207f8006057823e4fc81de546415f01c81fe076413f4fc818d02dc07207f8166671807207f81660574007059824207f807240f800610799ca0348d0a4fa8159001c41e40f824201c81fe05981da0018c4e02d8a4e58d80d234293ea2019382099860102dd03e09081fe05996360349a0e34293ea20193820998e8e09b400709081fe01c81da40f8cb605980b629380d20509a2a04f8d9a4e095922ca81ce001816284d952e4b8921902dc27207f816602d824201c81da3ff903e32d8e7603481426838d9a4e095924a4995e07380060588f961b68b1626382ea43b8acd09cd03e07f816658d41db05994a1063d51a056c3960cf8e262019d2a13281fa015813255e87a1054d9ce564951901cc1fe05980724fa903e4fc407307f815a09081fe01c91221ed823e3a486da20a80023428cca3128b860e1833e33a8cb60598e26030819a74a81420588152248816a4bf81fa0b5820213282a23288ca6064857e0ee90e248582223a98f62397a0c249e41533a48cea0548c6a070882e06381da12682161684073107807109bd5521e8407307f87b601c823e3a483860908cb605986da4e580d220a82ea260819a05a81622c2825a05084362da93060648f6a073922a0ee425b54b8b7a4a8423f07f80a901cc41e09081fe2198072) (ReplayFast.packedGroup 6 0x43042736c08011074cede3b68efe433955200a88fa0749bbe6bd9caa70d8d6e08d426f1038aa109acefe02a409705a80d22c48b3a0259a9a4109a9d050c14267e426708686f222e40c73948e4216740570318055098d3962f78219097c02600d42571bf97d1094c0261b6424f43e8c1d092c9624278aca2598fae28e80fd090c02664c415b444815908fcb660934017009801503ac45203a406b14e806908dc4fe449422f5bc9a36082933508acbf66cf4227430801107acf7207a8f61087c2ea086d39668840eb36f80e9085d99600196c1084d5120019479082da3600196f1081cd824f342030098011039c0e607fc1fe79286d279541ff1b386e502cc8661bd89ba02c86b107ec7563e082ce1bd83d507dc5d270d41f300987a5071c1c618f41ef0098319077c8661e841db7e086d27f341cf0119a15072de9a78786d67a241c71d7863903cc0f223e864103cc63a1fa8641037c86603c802607183be03741c70718006072905a05988665ad40df21980dd072c86600996a5071c02621993025e4415f20f816620d410767081665b540a73168105017c02602a882e0178cc61b8a0666c781f6080844a1b880a601581c6831405f08381ca0178e962b486e20708a3a8318866169993e1a782fe54c405f2d9844a080815e07d805e01541cb07d820211281ca3a58b663dc87c231a41cb1218056071c7221be910500ec8ee00e41bf0098a5906ecf5a0ab40eb39480fd01dc0ea01d41b703a830906cc0ea06d41ab03a821d056c0ea056403b03a8039069c0ea10441a303a81f9063c0ea11c418b03a9b11061c0ea086417b03a885105dc0ea572415f03a81b1055c0ea502415303a8a91053c0ea3ee414b03a8179051c0ea6d5411703a811504bc0ea49e412b03a9b39049c0ea17b411f03a90f5046c0ea5a1410703a91e5040c0ea39e40ff03a8d4d015c0ea01540370cd803610940af26e80ad03ec0261d140f71d39105037c0de05993d1037c0de59040f303c802665140f305996ad03ac02635d40e77a89eb21b59e21038da060599709003c0e600340df10296a502cc8061ad407b5f284b65bc40733128b860d19122332878a1e3807202ca0c2118807a2f1837233d94b901ec3462e18c4a3f680b23078dd2830878a01e901203340b34488cca1e380721e2807a34d8d3234b8d2a02d8c4a33a80b240480de0388dbe52e80aa39b9b3a0dc92fe6bc8011038c7d252e40df3758dca033cf6202a40b34488cca1e380721e28bc60dc80b252e407b02f8cca01e80b62e18c4a0d1982e3f68c1e26a80be34d8d3233280ce16a859e05d80560be92fe070878e05192d5033d12233280cb1e3807102fce9202ec02602a40b733283464c640b323a8701022d3ba33440773258c8a830968501ccc4a831924e5e0978500ccdee00bc0f607c402700c870e009879e06f87921e1802e218807201d8006000820a20a99e240e99e501dc076098931d01dc262033405351c8155009c03207b805201c80321c3886200b808a6b199e26af8ff201d87961de99ae3f4958e22780264c490363ab8d5a6454027589832e505941a43590e6622991602c825608a89be009408b014807200c870e218802e02d80ba02280be1dea082000a0ae0378d5a24d832e310892a21a849e1d2919a465917a439858244c92aa4b993120328ff240e937e40d9a963a9821262f9a5e03e8cd5032c49e6b08de6192887e032850e3e59a66116901e417818a39890b66a19a9e2258b0e3d340bf0388001009c1ba0b8976e00940bb1c3886200b879603a40b7014807200c870e02d902a00c870e0f980dd02dc07200c870e218879600080e2022c05200c870e00b80b9014c032014807101dc26265d407300c870e073403300c807601c808a02d80be1e194fd02fc02e613983e1de826a60a40b702d808b01c803202f96761e196c501cc07600b807203c886203f808a06f40ff00c807601c80f210394bd03cc0b601cc0760cb807200c802e02f96765b593524d3812e06f97363f388623a48cca40795c25ce8fb63fa9686227a05e37f80f102fc0be01d40f33d890e609440bf0d680fe10a810101dc03200b886201d80b603c81be1e780bd03cd59a613879604140b707f80b61e780ad02dc1fe00c93ad01dc03201d818e59d407701d879e44d957101dd67e40f968101cc07206f8076218802e0738416022c2624c8407301d803201c840e2ed407301d803201c407700c807602287921e5959e03c9599022c02e00c8076218808a06f879e02d80bf09895ed02dc0b602b408b00c8076218803200b808a02f841e041c26260a40bf61380b60fc9755022d4be02d93ad01dc0761e7957255a905255b4077110967501cc35a2e9403300c8796218802e01d808a3a481e233e8f961c98fbe3eca0ee838822a26f807205d94923d88de204180be32ba01a4ba97aa043cfca3f940bf3788cbe01c87963e5877a2f3962648883ae000408b01d8032022840e02f408b1e580dd01dc0321de8796)) (q (ReplayFast.packedGroup 6 0x2008d8201a8e1d02cc02601b802240485a202080aa56f805602c817208940b30a78f7204c813650b87bd015c06e16880aa21987b214e8f720a78035008c0260158022004405702f806e3e180aa2158f7250b804622e802214e86ba033402321580be01b85a2039886607f80560f680220f4405701b80be16880fa0a4805644180b23e380c9039c0fa0d481fe03483d603d8055034c1fe0f440cf3d4804a08680a209f40cb21991064ed9b7e2ef40c368e8fca0378c4a31399fa0868dee1f940230cf802102dc0de0598006065409f219907202f802603e87a60dd824207f82c206d815201b8866557809e0c74057020816e015407702080fa07e910606c817256f90c1007c03633a806e21980fa037804602f88563d88f7222e820a5288ea6001838668e87f604e878e52e80a20868b863328c4a03280b616880760078cf607583724308f9a2a1817101dced201d40a302f806e037881e1bc83261168192168407706181c501bc85604580a20cf8076045804600980a208288ba0019a3a3f2886601b833e02a829602f857e03e80de37887e61e8821a3328c4a01c90760468e1e069812e09280c2685855e394816a03487120678eba1919dc5028c116011802622e80aa21580be037886605f80ee0dc837a0338de20398f6a2c08a0e08080a205a810a08682ea2308141042ccca2e840e7033802602a885602f857e3d6827a00440cf05f81160db837a219806e00987a202a8296215857202f80ce3dc8e5208081360428b5a26b88421f480e623f8a8209340e701b829615c80ce00980aa02f8f720808b5a21087d2045885605f8866042813626b8e520db837a0dc87a201188ba03e80de186824e3f1875a0398156086827e09c98f21f9417f215857e009817e033842e010417f00980aa045885602f857e21980fa010818210b8f6a085817e10d8b523818dfa08c823a0469406157812d05fc1160858376215802615f804205f886601b87a20d18de222e8046037940254a825664f861603c87763f18fda17f86ea08687e6152421700980aa02f885615f804210b8f6a05f886601b81161e8804652888ba03792da3128a06086952a64f861608a86764608549071c1562f1417f009806e15f8aa6010406f011806d01dc26e033406f0718116009820a0cf885602f854203e80de20780aa22e94a2001838668e817e0a0821601ba04a85487f646a8bd60868ea649a8cca31280ce3638076378901a3e5810d071c116215802615080de207804652881c60359a361f5878e04e41c700981c606e429700994b909bc42e0f7861a46c417f1e3811707b885615c80be00980de05f88ba011800604594a268ea05204e8b6207f801a37880ce10b936d05fc8562c6802607b854220780aa22e80461c480060828116528806268e83863fc8fca05f91924c3937e40d9a163a993da09b40cf02f8026033428f33a88fd087c8ba011821d0a2d03e04842872d585a106dc0fa23d88fa03c81b50a0c86e05980060859a3a227810507fcc8242b41db0769edd072cfae3ed80fd039c0e607f81ca13d828107fc1fe14084e60a1424f0938775027c09e16840a70cf820e38980a60a8406321c98de01899c1019c0660119ae50a1de427c086d67c942837b99e361b59eb909dc11a406401b001810609d80de04580060828c42402901203e8f9602a9a3a3fc8fca04387e64b9801a3418fae27881461c488a64df90366858ea675d803509dc006041838603781160b7820a310900a404886603e881e3e587b202a9a3a14e8dfe3f2810e1f992e64ba801a468858e04b820606485a21508275081c81e0ee80363308c6a05a4117558800657f409b2e18f9a31282fa0c1814a830820611f8b6a045404b0268386012409b026964d09ec27a3da427f22e8046152427b10b82a909dc17e1578711091c24657f41970ba9a21055cfb63eb807203f40f300981ba0598856404872a03e8f960b580aa52881d209c9a3609d80d623b835203c878e12c819626e94363ed8fae055855e2bb40f30b580fa21581ba09c80aa05994a23e581d268d82760359a3a3f2923a48394ba0dc818603c936e688860e32f961248842770599a3a3fc8386404900a037881e03e88760f995fe1e3920e03c854215787de46a883a4af9a2201c812d03cd01203c41d305994a2074827300181c7071903e0fc8121074c166037881e6659a3a53a867a1bb41c700181664cd40f303c85a106ec02622e40430a8804203440f31ca80fa402901206e8f623da80f20718296074827248e41c7071863a14987a109cc0fa07487a207180726149b4604b41d33d88dfe149812e18e9b4661440f340481ba3d88d823da900a1c6872a06593ca501955e30082c20749fd62ff8f322d78cea38782321e3852603c41d343382960718e8603c41bb4059012402871a1ca80fa3b68ede3b4812e06593ca55783720dd82c2215858a07487a22d880120288a4a32a94ba39b870218a81b9074ceda1e38f7e074827223e862e) (ReplayFast.packedGroup 6 0x94801602a80262d6942e3da8ece053402702e80560248e92004800206e882a0948fb2078806a029805e01180763e5802602381462a38de23da8b6a01988be0278079009c1ba0e180ba000806a02980460178026001d03e001804a026402701c807a3f28ff2014401702e8e92004800206e8046021882a0948fb201a80a6017807602c807200380a2009802e0a58032024801601e807e019812a48740333f280123e5802202e808201e817a00c806500bc47a00d402702c80ba00081ba20a825200380a201180720178fca078806a02980763a480123e5802234a801a024840e020802601e817a01983fe48f92024b0879a0a5400f02e8e920048fb2078805e01180760088a8e003855e267400f02e8e92004805e01180760788fb2051800e0a5800201a80a630a81ba32f8f9604a802e0198092005807a4ac91fa80683ae2ea400f3a4847a37f800e05340b310781b900bcde204a802e019408328c8eba4df81e6748407701d903e020400f157800d02bc80608040ab08080aa0599482416805d009c0260914097009809502ac02608440a70098261028c026273409f0098161026c02604840930098169023c0261c4408b0098885021c026528408300993e101ec026685407700993f101cc02668e40630099995012c02682d403f009825203e80020eb882a012810600f9826564806268e9a163ae8026201813a3f49592685805e056903a68887e606f952e3788e92640806500fc026094800220a804a04183ae293803e019805e30f80ba3a495665d88f963329a224a0825a80692264ba8b5a3dc9a3a378810d00fc026094882a00f8105012c0060fc807100fc0ba04d8c4e2da8e925d880da3dc82ae5548cca26593f6181803e0124073009828a017406b009804622e806a528882a0d8825101bc0ba3a4804d008cc7a3278021017c046017406b10680b9019c0460098141018c02663780065a3404b0129559007da0a007405f009822d002c00a0314057002823d013c00a36d404b002804d010c00a33f403f0028c5d00ec00a25d4037002906100ac00a80f40230029025007c00a206401b0028cce046801a3ec9021006c00a04681024a14017002808d004c00a40740030028001003c59e002c0ba02f8012219800a00387c23dc802601188ba007801a00180b60178b6a2d68015004c866002800e1f08f7200980122d68021005c02668599fa038825a688400f0058f623dc800a1628026003802a2b8804100ac01a0098012008c02621588ba0118f623a98f722da9fde05a854a01194a222e802240f8d71008c0d60739a3a21d99fa3fc8fca503401b0098cca011885652888ba3d88ea63dc800a162886603e820a001801e68e805e2da8b5a3fc8fca05aa06a67e9a16088913a4c5937e40d89ce21a8eda3b480a608398a60728089005c016003c026006800d005c02200285323eb80160024023008802a003c02601188ba0038549008c02200ac02a0028d8a21980fa3329b1a406925a37f811900ac00a362886603e97721258dfe0468bbd008c026006c046082800f002845a037881e099400b009804600e8866002802200392da312821a00688ba215804a0288549003c03a006804609a88ba002802201b80de1e380be21588fa00a85a2003807a0749e527429e2e3e78235003c03a002802203e800e00d8cca312900a0df8c4a4cc814900ec31a006c04622e80aa002806e21980fa001820a00e87b21e98352201810602f838616880a20868cca00680d24068bca34f8ff63dc8f6a31b8125006c0aa219803a1ec87a620180be01188ba002802201b80fa07e801a4418de200784220a1818900ec04608288ba001800a00880de0cf837e31280c202d821a52e8fa21e38856074403700280de22e804600382de2f18245003c21e037400b02f80260028012011820a00288ba21594a20e180aa0b580fa00780a20868cca00381de0748dfe3828f9609d400f01188ba21594a20e1820a028821a332806e1688092064800a02a801e0b5802203e881e0d4803a003930e16383ba0818cc20dd878e01c816a41d818e387400f01194a222e800668e8ff20828fca02a8712018937e40d9a163a9a00a3da8b4e7f5400b22e804621594a20e180aa0b5806e20785a206481c205a8cc20ee90e2341800a082809e0019a3a3f2819a5659a164df8711002c85601b80aa16881ae0e881c21c6800a22e804652883860b5802221980fa037831a0da837615280a20198cca068803640686ea3fd97d2003878e55481d200a88fa5f58fe2076400f00880fa07794ba01c800e0468d8633d4037332806e02a85a206b81c2002885622e82d603e8f964028492074943a1e3809a07a400b215826a00893be03c87120a3800a6bd9caa6ef8d6e08d81f5008c0220dc803602f805500dc02203e808600d8932047837200f403700880860dc886600d893202b831100dc0220dc8035008c0b2009806e0089012168808202a886607080560048cea01d801e17a8112))))) (ReplayFast.packedGroup 4 0xba0058042024800201781ba011806a0298c2a00180720eb800a3a4806e5598f96835923280692164ba800e02a820209780ae34990c2018808e808978a378957e01e400f02e8016003804202481ba011803e07b880607c400f02e800201a80a60058042024805e30a81ba0eb95663e5a0d648c800a0ec83a6011800601c8b8222080761ed8efe1af815e4719086003817601e8a327fe85525d389523fb8e65003c0161ed80021af815e46fa05602e806a0298042024805e30a81ba0eb95663e5a0d648c92165d88c7a01b800a011800601c807602a8202097800e430957a023978a01e817a06a806600e808a016848a0c08b321199e31002cb0200081ba0eb805e011800601c8fca02e806a029801601088823a48f720028de25718251002c04e0048b02011805e01d80ba000806a0058ffe0788fb23da942e3dc80fe03a801e0024007011805e00181b9005c0460058b0202e8e92021801a00a8f71006cb0202e8e920088012000805e06e807620a82523ec801a0099d9e04f80fd009c026025401b3a4942e006401701780ba3a4801200081ba011808601d882a))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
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
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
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
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  intro h16 h64 h78 h86 h88 h92 h112 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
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
  have good : Claims4 f s31170 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk109.2.2.1.2.2.1,bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u16 Z785 16),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1507,(zp true [19,22,25] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.1.2.2.1.1,(zp false [18,54] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z163,(zb 14 4 (by decide)),Z163,Z163⟩,⟨Z1002,(R (zp true [7,28,47] [] 0 0 (by decide)) u112 112),Z1002,Z1002⟩,⟨(R Z1623 u127 127),(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,9,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z331,(zb 35 3 (by decide)),Z331,Z331⟩,⟨Z1173,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1173,Z1173⟩,⟨Z1879,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1879,Z1879⟩,⟨Z2664,(zp false [6,24,29] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z499,(m.conC 7 (by decide)),Z499,Z499⟩,⟨(R u92 Z1337 92),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2049,(zp false [3,39] [46] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2841,(zp false [18,24,51] [] 0 0 (by decide)),Z2841,Z2841⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,11,19] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1545 u22 22) u62 62),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨bk43.2.2.1.1.1,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z189,(zb 20 3 (by decide)),Z189,Z189⟩,⟨Z1042,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1042,Z1042⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [25,31,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z352,(zb 41 4 (by decide)),Z352,Z352⟩,⟨(R Z1199 u88 88),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.1,(zp false [9,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1382 u28 28),(R (R (zp true [13,55,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2067,(zp false [5,54] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R u64 Z2858 64),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 0 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u86 Z922 86),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1578,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1578,Z1578⟩,⟨bk109.1.2.2.1.2,(zp false [29,51] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 25 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u86 Z1130 86),(zp true [11,14,28] [] 0 0 (by decide)),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1781,(R (zp true [25,55,62] [] 0 0 (by decide)) u127 127),Z1781,Z1781⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 48 4 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1260,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),Z1260,Z1260⟩,⟨Z1976,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1976,Z1976⟩,⟨(R u126 Z2771 126),(zp false [9,33,39] [] 0 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1442 92),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,18] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.1.2.1,(zp false [24,30,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 9 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z979,(zp true [7,19,55] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1596,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1596,Z1596⟩,⟨bk45.2.1.2.1.1,(zp false [39,54] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨(R u86 Z289 86),(zb 29 3 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1153,(zp true [11,25,35] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1849,(R (zp true [28,31,47] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(m.conC 3 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1312,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨Z2017,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u112 112) u127 127),Z2017,Z2017⟩,⟨Z2810,(zp false [17,29,30] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z732 16),(zp true [25,55] [32] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,(zp true [14,31,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨Z2203,(zp false [17,39] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R Z2996 u124 124),(zp false [29,51,57] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u126 (zu 61 1 [57,53,29] (by decide)) 126),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u16 Z789 16),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1515,(zp true [19,22,38] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z175,(zb 17 2 (by decide)),Z175,Z175⟩,⟨(R Z1014 u28 28),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u16 Z1628 16),(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2505 49),(zp false [3,9,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z335,(zb 37 3 (by decide)),Z335,Z335⟩,⟨Z1187,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z1883,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),Z1883,Z1883⟩,⟨Z2673,(zp false [6,29,51] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R Z506 u78 78),(zb 62 2 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1343,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1343,Z1343⟩,⟨Z2053,(zp false [3,54] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R u64 Z2845 64),(zp false [18,29,51] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u64 (zu 63 0 [59,55,47] (by decide)) 64),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,11,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u126 Z1552 126),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z193,(zb 22 2 (by decide)),Z193,Z193⟩,⟨(R Z1067 u22 22),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1748,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1748,Z1748⟩,⟨Z2522,(zp false [3,24,39] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z356,(zb 42 2 (by decide)),Z356,Z356⟩,⟨Z1211,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1211,Z1211⟩,⟨Z1955,(zp true [35,37,55] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1388 92),(zp true [14,19,26] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2081,(zp false [6,20] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2867,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2867,Z2867⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 3 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u86 Z928 86),(zp true [7,14,19] [] 0 0 (by decide)),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1582,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1582,Z1582⟩,⟨bk109.1.2.1.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z247,(zb 26 2 (by decide)),Z247,Z247⟩,⟨(R u86 Z1140 86),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1807,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1807,Z1807⟩,⟨bk113.1.2.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z380,(zb 51 2 (by decide)),Z380,Z380⟩,⟨Z1279,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z1986,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1986,Z1986⟩,⟨(R u126 (R u86 Z2775 86) 126),(zp false [17,18,39] [] 0 0 (by decide)),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [19,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1450 92),(zp true [14,25,31] [] 0 0 (by decide)),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2942,(zp false [29,30,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 11 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z984,(zp true [7,22,28] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1601,(R (zp true [22,28,47] [] 0 0 (by decide)) u112 112),Z1601,Z1601⟩,⟨Z2382,(zp false [53,54] [46] 0 1 (by decide)),Z2382,Z2382⟩⟩,⟨⟨Z304,(m.conC 11 (by decide)),Z304,Z304⟩,⟨Z1157,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1157,Z1157⟩,⟨Z1858,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨bk113.2.1.1.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z455,(zb 57 0 (by decide)),Z455,Z455⟩,⟨Z1316,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2022,(zp false [3,6] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2817,(zp false [17,29,53] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R Z772 u80 80),(zp true [28,31] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1481,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1481,Z1481⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,57] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [33,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z793 16),(R (R (zp true [47,62] [16] 1 0 (by decide)) u112 112) u127 127),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1520,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1520,Z1520⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z179,(zb 18 0 (by decide)),Z179,Z179⟩,⟨(R u92 Z1023 92),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u16 Z1639 16),(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z343,(zb 38 3 (by decide)),Z343,Z343⟩,⟨Z1191,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1191,Z1191⟩,⟨Z1887,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1887,Z1887⟩,⟨(R Z2679 u124 124),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,19] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1347 92),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2057,(zp false [5,17] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2850,(zp false [18,39,51] [] 0 0 (by decide)),Z2850,Z2850⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z899,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z899,Z899⟩,⟨(R u126 (R u86 Z1560 86) 126),(zp true [19,31,55] [] 0 0 (by decide)),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨bk45.1.2.1.2.2.1,(zp false [24,53] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 23 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u86 Z1076 86),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1768,(R (zp true [25,37,62] [] 0 0 (by decide)) u127 127),Z1768,Z1768⟩,⟨bk49.1.2.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z360,(zb 44 1 (by decide)),Z360,Z360⟩,⟨(R Z1223 u22 22),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1964,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1964,Z1964⟩,⟨Z2734,(zp false [9,24,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1392 92),(zp true [14,19,55] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2088,(zp false [6,29] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨(R (R Z2888 u88 88) u128 128),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 5 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z957,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z957,Z957⟩,⟨Z1586,(zp true [22,25,28] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.1.2.1.1.2,(zp false [30,39] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R Z268 u22 22),(zb 28 0 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1144 86) u88 88),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 53 1 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1287,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u127 127),Z1287,Z1287⟩,⟨Z1991,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z1991,Z1991⟩,⟨(R u126 (R u86 Z2780 86) 126),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R u126 (R u86 Z2780 86) 126),(R u126 (R u86 Z2780 86) 126)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u92 Z1461 92) u124 124),(zp true [14,26,31] [] 0 0 (by decide)),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨Z2176,(zp false [9,53] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2962,(zp false [29,33,53] [] 0 0 (by decide)),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 13 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z989,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z989,Z989⟩,⟨Z1609,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1609,Z1609⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,5,18] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z309,(zb 33 3 (by decide)),Z309,Z309⟩,⟨Z1161,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1161,Z1161⟩,⟨Z1866,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1866,Z1866⟩,⟨Z2628,(zp false [5,29,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z472,(m.conC 2 (by decide)),Z472,Z472⟩,⟨Z1326,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),Z1326,Z1326⟩,⟨Z2032,(zp false [3,20] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2832,(zp false [17,39,51] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z776,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),Z776,Z776⟩,⟨Z1492,(zp true [14,41,55] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,24] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u16 Z797 16),(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1540 u22 22),(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z184,(zb 19 3 (by decide)),Z184,Z184⟩,⟨(R u92 Z1030 92),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u92 Z1652 92),(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z348,(zb 41 0 (by decide)),Z348,Z348⟩,⟨(R Z1195 u88 88),(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨bk45.1.1.2.2.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [11,25] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1353,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1353,Z1353⟩,⟨Z2062,(zp false [5,29] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R u64 Z2854 64),(zp false [20,29,39] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z907,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1574,(zp true [19,37,55] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.1.2.2.2.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 24 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u86 Z1126 86),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1775,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z365,(m.conC 4 (by decide)),Z365,Z365⟩,⟨(R Z1227 u22 22),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z1969,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1969,Z1969⟩,⟨(R (R Z2760 u22 22) u62 62),(zp false [9,29,54] [] 0 0 (by decide)),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1397,(zp true [14,22,26] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R Z2097 u112 112),(zp false [6,51] [46] 0 1 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 5 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z967,(zp true [7,19,31] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1590,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z1590,Z1590⟩,⟨bk45.2.2.1.1.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z277,(zb 28 5 (by decide)),Z277,Z277⟩,⟨Z1149,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨Z1837,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1837,Z1837⟩,⟨bk49.2.1.1.2.1,(zp false [5,18,51] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 53 5 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1304,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z1995,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),Z1995,Z1995⟩,⟨Z2797,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R u92 Z1465 92) u124 124),(zp true [14,28,31] [] 0 0 (by decide)),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨Z2197,(zp false [17,24] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨(R u126 Z2979 126),(zp false [29,39,54] [] 0 0 (by decide)),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨Z159,(zb 13 5 (by decide)),Z159,Z159⟩,⟨Z995,(zp true [7,25,55] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1619,(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),Z1619,Z1619⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,5,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z326,(zb 34 4 (by decide)),Z326,Z326⟩,⟨Z1166,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1166,Z1166⟩,⟨Z1874,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1874,Z1874⟩,⟨Z2650,(zp false [6,17,29] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z484,(m.conC 8 (by decide)),Z484,Z484⟩,⟨(R Z1333 u28 28),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2044,(zp false [3,29] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R Z2837 u127 127),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1498,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1498,Z1498⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,33] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk45.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u126 (zu 61 1 [60,57,53] (by decide)) 126),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u16 Z786 16),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1509,(zp true [19,22,26] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.1.1.2.2,(zp false [18,57] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z164,(zb 15 3 (by decide)),Z164,Z164⟩,⟨Z1005,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨(R Z1624 u127 127),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,9,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z332,(zb 37 0 (by decide)),Z332,Z332⟩,⟨Z1174,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1174,Z1174⟩,⟨Z1880,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1880,Z1880⟩,⟨Z2666,(zp false [6,29,30] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z500,(zb 62 0 (by decide)),Z500,Z500⟩,⟨Z1340,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),Z1340,Z1340⟩,⟨Z2050,(zp false [3,39] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u64 Z2842 64),(zp false [18,29,30] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R u64 (zu 63 0 [62,55,47] (by decide)) 64),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,11,22] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u86 Z1547 86),(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 20 4 (by decide)),Z190,Z190⟩,⟨(R Z1063 u22 22),(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z353,(zb 41 5 (by decide)),Z353,Z353⟩,⟨Z1207,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u124 124) u127 127),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [9,20,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1383 u28 28),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2072,(zp false [5,57] [46] 0 1 (by decide)),Z2072,Z2072⟩,⟨Z2859,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2859,Z2859⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z923,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z923,Z923⟩,⟨Z1579,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1579,Z1579⟩,⟨bk109.2.1.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 25 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u86 Z1131 86),(zp true [11,14,31] [] 0 0 (by decide)),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1782,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z371 16),(zb 48 5 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1275,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z1982,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1982,Z1982⟩,⟨Z2772,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2772,Z2772⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [19,55] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1444 92),(zp true [14,22,55] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.2.1,(zp false [29,30,33] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 9 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z980,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z980,Z980⟩,⟨Z1597,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1597,Z1597⟩,⟨bk109.2.1.2.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R u86 Z292 86),(zb 29 5 (by decide)),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1154,(zp true [11,25,37] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1850,(zp true [28,31,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 54 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1313,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1313,Z1313⟩,⟨Z2018,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124) u127 127),Z2018,Z2018⟩,⟨Z2811,(zp false [17,29,33] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨Z750,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),Z750,Z750⟩,⟨Z1474,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1474,Z1474⟩,⟨Z2204,(zp false [17,51] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2999,(zp false [29,53,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(R u126 (zu 61 1 [57,45,29] (by decide)) 126),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u16 Z790 16),(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1516,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1516,Z1516⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,33] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z176,(zb 17 3 (by decide)),Z176,Z176⟩,⟨(R u92 Z1017 92),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u16 Z1633 16),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z336,(zb 38 0 (by decide)),Z336,Z336⟩,⟨Z1188,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1188,Z1188⟩,⟨Z1884,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1884,Z1884⟩,⟨(R Z2675 u124 124),(zp false [6,29,53] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),(zb 62 3 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1344 92),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u127 127),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2054,(zp false [3,57] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2847,(zp false [18,29,53] [] 0 0 (by decide)),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (zu 63 0 [59,55,31] (by decide)) 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u126 (R u86 Z1554 86) 126),(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨bk45.1.2.2.2.2.2,(zp false [24,29] [46] 0 1 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z194,(zb 22 3 (by decide)),Z194,Z194⟩,⟨(R u86 Z1070 86),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1754,(zp true [25,35,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z357,(zb 42 3 (by decide)),Z357,Z357⟩,⟨Z1218,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z1956,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z559,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),Z559,Z559⟩,⟨(R u92 Z1389 92),(zp true [14,19,28] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2082,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2082,Z2082⟩,⟨Z2869,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2869,Z2869⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 3 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z933,(zp true [7,14,22] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1583,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨bk109.1.2.2.1.1,(zp false [29,57] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z249,(zb 26 3 (by decide)),Z249,Z249⟩,⟨(R u86 Z1141 86),(zp true [11,19,28] [] 0 0 (by decide)),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,9,18] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z383,(zb 51 4 (by decide)),Z383,Z383⟩,⟨Z1280,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1280,Z1280⟩,⟨Z1987,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1987,Z1987⟩,⟨(R u86 Z2776 86),(zp false [17,18,51] [] 0 0 (by decide)),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [22,25] [32] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1451 92),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2155,(zp false [9,30] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2946,(zp false [29,30,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 11 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z985,(zp true [7,22,38] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1603,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1603,Z1603⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [53,57] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z306,(zb 33 0 (by decide)),Z306,Z306⟩,⟨Z1158,(zp true [11,25,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1859,(R (zp true [28,37,47] [] 0 0 (by decide)) u112 112),Z1859,Z1859⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z459,(zb 57 2 (by decide)),Z459,Z459⟩,⟨Z1317,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z1317,Z1317⟩,⟨Z2025,(zp false [3,9] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2819,(zp false [17,29,54] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1487,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1487,Z1487⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u16 Z794 16),(R (R (zp true [47,62] [32] 0 0 (by decide)) u112 112) u127 127),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1522,(zp true [19,25,28] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z180,(zb 18 1 (by decide)),Z180,Z180⟩,⟨(R u92 Z1024 92),(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u64 Z1640 64),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z344,(zb 38 4 (by decide)),Z344,Z344⟩,⟨Z1192,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1192,Z1192⟩,⟨Z1888,(zp true [31,41,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2680 u124 124),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z512,Z512⟩,⟨(R u92 Z1348 92),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2058,(zp false [5,18] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R u64 Z2851 64),(zp false [18,51,57] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z904 u22 22),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u126 (R u86 Z1563 86) 126),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,⟨bk45.1.2.1.2.1,(zp false [24,54] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 23 2 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u86 Z1077 86),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1771,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk49.1.2.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 44 2 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1224 u22 22),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z1965,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1965,Z1965⟩,⟨(R (R Z2756 u22 22) u62 62),(zp false [9,29,33] [] 0 0 (by decide)),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z593,(R (R (zp true [13,62] [16] 1 0 (by decide)) u78 78) u127 127),Z593,Z593⟩,⟨(R u92 Z1393 92),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2091,(zp false [6,30] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨(R Z2889 u88 88),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 5 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z958,(zp true [7,14,55] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1587,(zp true [22,25,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.2.1.2.1.1,(zp false [30,51] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R Z270 u22 22),(zb 28 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u86 Z1145 86) u88 88),(zp true [11,22,25] [] 0 0 (by decide)),(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2575,(zp false [5,17,29] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z402 u88 88),(zb 53 2 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1299,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1299,Z1299⟩,⟨Z1992,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1992,Z1992⟩,⟨Z2787,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z674 16),(R (zp true [22,47] [32] 0 0 (by decide)) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [14,26,38] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2177,(zp false [17,18] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R Z2968 u62 62),(zp false [29,33,54] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 13 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z990,(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),Z990,Z990⟩,⟨Z1610,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z310,(zb 33 4 (by decide)),Z310,Z310⟩,⟨Z1162,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1162,Z1162⟩,⟨Z1869,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1869,Z1869⟩,⟨Z2646,(zp false [6,9,24] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z475,(zb 59 0 (by decide)),Z475,Z475⟩,⟨Z1327,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨Z2038,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2038,Z2038⟩,⟨(R Z2834 u127 127),(zp false [17,51,57] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1493,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1493,Z1493⟩,⟨bk43.2.1.1.2.1.2,(zp false [18,29] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zl 62 0 [60,58,54,46,30] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u16 Z801 16),(R (R (zp true [59,62] [32] 0 1 (by decide)) u124 124) u127 127),(R u16 Z801 16),(R u16 Z801 16)⟩,⟨(R (R Z1541 u22 22) u62 62),(R (zp true [19,25,62] [] 0 0 (by decide)) u127 127),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z185,(zb 20 0 (by decide)),Z185,Z185⟩,⟨Z1031,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z1031,Z1031⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(zp true [25,28,55] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨bk113.1.1.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z349,(zb 41 1 (by decide)),Z349,Z349⟩,⟨(R Z1196 u88 88),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.2.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1360,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112) u124 124),Z1360,Z1360⟩,⟨Z2063,(zp false [5,33] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨(R u64 Z2855 64),(zp false [20,29,51] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z908 u22 22),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1575,(R (zp true [19,37,62] [] 0 0 (by decide)) u127 127),Z1575,Z1575⟩,⟨bk109.1.2.2.2.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 24 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u86 Z1127 86),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1778,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z366,(m.conC 10 (by decide)),Z366,Z366⟩,⟨Z1254,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1254,Z1254⟩,⟨Z1970,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1970,Z1970⟩,⟨Z2763,(zp false [9,29,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1412,(zp true [14,22,28] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R Z2099 u112 112),(zp false [6,53] [46] 0 1 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2893,(zp false [24,29,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 6 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z968,(zp true [7,19,37] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1591,(R (zp true [22,25,62] [] 0 0 (by decide)) u127 127),Z1591,Z1591⟩,⟨bk45.2.1.2.2.2.2,(zp false [33,53] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R u86 Z283 86),(zb 29 0 (by decide)),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1150,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z1150,Z1150⟩,⟨Z1840,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z1840,Z1840⟩,⟨bk49.2.1.1.1.2.2,(zp false [5,18,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z406,(zb 54 0 (by decide)),Z406,Z406⟩,⟨Z1305,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z1305,Z1305⟩,⟨Z1996,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),Z1996,Z1996⟩,⟨Z2805,(zp false [17,24,29] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨Z688,(R (zp true [22,62] [16] 1 0 (by decide)) u127 127),Z688,Z688⟩,⟨Z1466,(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),Z1466,Z1466⟩,⟨Z2199,(zp false [17,29] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨(R u126 Z2989 126),(zp false [29,39,57] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z160,(zb 14 0 (by decide)),Z160,Z160⟩,⟨Z996,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),Z996,Z996⟩,⟨(R Z1620 u127 127),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z328,(zb 35 0 (by decide)),Z328,Z328⟩,⟨Z1167,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z1167,Z1167⟩,⟨Z1875,(zp true [31,35,41] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2651,(zp false [6,18,29] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z488,(zb 59 5 (by decide)),Z488,Z488⟩,⟨(R u92 Z1334 92),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u127 127),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2046,(zp false [3,30] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R Z2838 u127 127),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1499,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1499,Z1499⟩,⟨bk107.2.1.1.1.1,(zp false [18,39] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u126 (zu 61 1 [60,57,29] (by decide)) 126),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u16 Z787 16),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1513,(zp true [19,22,28] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z172,(zb 17 0 (by decide)),Z172,Z172⟩,⟨Z1008,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),Z1008,Z1008⟩,⟨Z1625,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,9,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z333,(zb 37 1 (by decide)),Z333,Z333⟩,⟨Z1185,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨Z1881,(zp true [31,37,55] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2667,(zp false [6,29,33] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z501,(m.conC 6 (by decide)),Z501,Z501⟩,⟨Z1341,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1341,Z1341⟩,⟨Z2051,(zp false [3,51] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2843,(zp false [18,29,33] [] 0 0 (by decide)),Z2843,Z2843⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u64 (zu 63 0 [62,55,31] (by decide)) 64),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,11,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u126 Z1549 126),(zp true [19,28,31] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk107.2.1.2.1.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z191,(zb 20 5 (by decide)),Z191,Z191⟩,⟨(R Z1064 u22 22),(R (zp true [7,55,62] [] 0 0 (by decide)) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1731,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z354,(zb 42 0 (by decide)),Z354,Z354⟩,⟨Z1208,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1208,Z1208⟩,⟨Z1939,(zp true [35,37,38] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1385 u28 28),(zp true [14,19,22] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2076,(zp false [6,17] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨(R u64 Z2860 64),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 10 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u86 Z926 86),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1580,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk109.2.1.1.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 26 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u86 Z1138 86),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1784,(zp true [26,28,31] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z372,(zb 51 0 (by decide)),Z372,Z372⟩,⟨Z1276,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z1984,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),Z1984,Z1984⟩,⟨(R u86 Z2773 86),(zp false [17,18,24] [] 0 0 (by decide)),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1445 92),(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,30,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 9 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z981,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),Z981,Z981⟩,⟨Z1599,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1599,Z1599⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [51,54] [46] 0 1 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨(R Z295 u78 78),(zb 30 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1155,(zp true [11,25,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1853,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1853,Z1853⟩,⟨bk113.2.1.2.1.1,(zp false [5,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 55 3 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1314,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1314,Z1314⟩,⟨Z2020,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z2020,Z2020⟩,⟨Z2812,(zp false [17,29,39] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨Z764,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z764,Z764⟩,⟨Z1475,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1475,Z1475⟩,⟨Z2206,(zp false [17,53] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨bk43.2.2.2.2.1.2,(zp false [30,33,39] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u16 Z791 16),(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1517,(zp true [19,22,55] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,39] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z177,(zb 17 4 (by decide)),Z177,Z177⟩,⟨Z1018,(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),Z1018,Z1018⟩,⟨(R u64 Z1634 64),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z340,(zb 38 1 (by decide)),Z340,Z340⟩,⟨Z1189,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1189,Z1189⟩,⟨Z1885,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1885,Z1885⟩,⟨(R Z2676 u124 124),(zp false [6,29,54] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1345 92),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2055,(zp false [5,6] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨(R u64 Z2848 64),(zp false [18,29,54] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),Z35,Z35⟩,⟨Z883,(zp true [7,11,55] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u86 Z1556 86),(zp true [19,31,37] [] 0 0 (by decide)),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨bk45.1.2.2.2.1,(zp false [24,30] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 22 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u86 Z1071 86),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1755,(R (zp true [25,35,62] [] 0 0 (by decide)) u127 127),Z1755,Z1755⟩,⟨bk49.1.2.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 42 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1220,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1220,Z1220⟩,⟨Z1959,(zp true [35,38,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z565,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),Z565,Z565⟩,⟨(R u92 Z1390 92),(zp true [14,19,31] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2085,(zp false [6,24] [46] 0 1 (by decide)),Z2085,Z2085⟩,⟨Z2872,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z2872,Z2872⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 3 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z936,(zp true [7,14,28] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1584,(R (zp true [19,55,62] [] 0 0 (by decide)) u127 127),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z258,(zb 26 4 (by decide)),Z258,Z258⟩,⟨(R (R u86 Z1142 86) u88 88),(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z386,(zb 51 5 (by decide)),Z386,Z386⟩,⟨Z1281,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨Z1988,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1988,Z1988⟩,⟨(R u126 Z2777 126),(zp false [17,18,57] [] 0 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [22,25] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1453 92),(R (zp true [14,25,62] [] 0 0 (by decide)) u127 127),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨Z2174,(zp false [9,33] [46] 0 1 (by decide)),Z2174,Z2174⟩,⟨Z2949,(zp false [29,33,39] [] 0 0 (by decide)),Z2949,Z2949⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 11 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z986,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z986,Z986⟩,⟨Z1604,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1604,Z1604⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,5,6] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z307,(zb 33 1 (by decide)),Z307,Z307⟩,⟨Z1159,(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),Z1159,Z1159⟩,⟨Z1862,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1862,Z1862⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z465,(zb 57 3 (by decide)),Z465,Z465⟩,⟨Z1324,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2026,(zp false [3,17] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨Z2820,(zp false [17,29,57] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1489,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1489,Z1489⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u16 Z795 16),(R (R (zp true [47,62] [32] 0 1 (by decide)) u112 112) u127 127),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1525,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1525,Z1525⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z182,(zb 18 2 (by decide)),Z182,Z182⟩,⟨Z1025,(zp true [7,38,55] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u64 (R u16 Z1641 16) 64),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z346,(zb 38 5 (by decide)),Z346,Z346⟩,⟨Z1193,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1193,Z1193⟩,⟨Z1889,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨Z2681,(zp false [9,17,29] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1349 92),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2060,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z2060,Z2060⟩,⟨Z2852,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2852,Z2852⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z905 u22 22),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1572,(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),Z1572,Z1572⟩,⟨bk45.2.1.1.2.2.2,(zp false [24,57] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 23 3 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1083,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z1083,Z1083⟩,⟨Z1772,(R (zp true [25,38,62] [] 0 0 (by decide)) u127 127),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z363,(zb 44 4 (by decide)),Z363,Z363⟩,⟨(R Z1225 u22 22),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z1966,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1966,Z1966⟩,⟨(R Z2757 u22 22),(zp false [9,29,39] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1394 92),(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2094,(zp false [6,33] [46] 0 1 (by decide)),Z2094,Z2094⟩,⟨(R (R Z2890 u88 88) u128 128),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨Z87,(zb 5 3 (by decide)),Z87,Z87⟩,⟨Z959,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z959,Z959⟩,⟨Z1588,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(zp false [30,53] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z272 u22 22),(zb 28 2 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u86 Z1147 86) u88 88),(zp true [11,22,31] [] 0 0 (by decide)),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨bk107.1.2.1.1.1,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 53 3 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1301,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z1993,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1993,Z1993⟩,⟨Z2795,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R u92 Z1463 92) u124 124),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨Z2178,(zp false [17,20] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R Z2971 u62 62),(zp false [29,39,51] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z139,(zb 13 2 (by decide)),Z139,Z139⟩,⟨Z992,(zp true [7,25,28] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1612,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1612,Z1612⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,5,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z320,(zb 33 5 (by decide)),Z320,Z320⟩,⟨Z1163,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1163,Z1163⟩,⟨Z1870,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),Z1870,Z1870⟩,⟨Z2647,(zp false [6,9,29] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z478,(zb 59 1 (by decide)),Z478,Z478⟩,⟨(R Z1329 u28 28),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2041,(zp false [3,29] [40] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2835 u127 127),(zp false [18,20,29] [] 0 0 (by decide)),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1494,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1494,Z1494⟩,⟨(R u43 Z2225 43),(zp false [18,29] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (zu 63 0 [62,59,55] (by decide)) 64),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1543 u22 22) u62 62),(zp true [19,26,28] [] 0 0 (by decide)),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z186,(zb 20 1 (by decide)),Z186,Z186⟩,⟨(R u92 Z1035 92),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z350,(zb 41 2 (by decide)),Z350,Z350⟩,⟨(R Z1197 u88 88),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u112 112) u127 127),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1371,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112) u127 127),Z1371,Z1371⟩,⟨Z2064,(zp false [5,39] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2856,(zp false [20,29,53] [] 0 0 (by decide)),Z2856,Z2856⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 0 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u86 Z920 86),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1576,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1576,Z1576⟩,⟨bk109.1.2.2.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 24 3 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u86 Z1128 86),(zp true [11,14,19] [] 0 0 (by decide)),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1779,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1779,Z1779⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u16 Z367 16),(zb 48 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1255,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z1973,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),Z1973,Z1973⟩,⟨(R u126 Z2768 126),(zp false [9,30,54] [] 0 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1440 92),(zp true [14,22,31] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2100 u112 112),(zp false [6,54] [46] 0 1 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨bk49.2.2.2.1.1,(zp false [24,29,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 6 2 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z969,(zp true [7,19,38] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1592,(zp true [22,26,28] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.2.1.2.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R u86 Z285 86),(zb 29 1 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1151,(zp true [11,25,26] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1841,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),Z1841,Z1841⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 54 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1306,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u127 127),Z1306,Z1306⟩,⟨Z2006,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z2006,Z2006⟩,⟨Z2807,(zp false [17,24,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z696,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),Z696,Z696⟩,⟨Z1467,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1467,Z1467⟩,⟨Z2201,(zp false [17,29] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R u126 Z2990 126),(zp false [29,51,53] [] 0 0 (by decide)),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨Z161,(zb 14 1 (by decide)),Z161,Z161⟩,⟨Z999,(R (zp true [7,25,62] [] 0 0 (by decide)) u127 127),Z999,Z999⟩,⟨(R Z1621 u127 127),(zp true [22,38,55] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z329,(zb 35 1 (by decide)),Z329,Z329⟩,⟨Z1168,(zp true [11,31,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1876,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1876,Z1876⟩,⟨Z2660,(zp false [6,20,29] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z489,(m.conC 0 (by decide)),Z489,Z489⟩,⟨(R u92 Z1335 92),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2047,(zp false [3,39] [40] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R Z2839 u127 127),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1503,(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),Z1503,Z1503⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u126 (zu 61 1 [57,53,45] (by decide)) 126),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u16 Z788 16),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1514,(zp true [19,22,37] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk107.2.1.1.1.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z173,(zb 17 1 (by decide)),Z173,Z173⟩,⟨(R Z1011 u28 28),(zp true [7,31,35] [] 0 0 (by decide)),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1627,(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),Z1627,Z1627⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z334,(zb 37 2 (by decide)),Z334,Z334⟩,⟨Z1186,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1186,Z1186⟩,⟨Z1882,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨Z2670,(zp false [6,29,39] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z505,(zb 62 1 (by decide)),Z505,Z505⟩,⟨Z1342,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨Z2052,(zp false [3,53] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨Z2844,(zp false [18,29,39] [] 0 0 (by decide)),Z2844,Z2844⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u86 Z1550 86),(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z192,(zb 22 0 (by decide)),Z192,Z192⟩,⟨(R Z1065 u22 22),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1742,(R (zp true [25,31,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(zp false [3,24,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z355 16),(zb 42 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1209,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨Z1943,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1387 92),(zp true [14,19,25] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2078,(zp false [6,18] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2863,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2863,Z2863⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 11 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u86 Z927 86),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1581,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1581,Z1581⟩,⟨bk109.2.1.1.1.2,(zp false [29,54] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 26 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u86 Z1139 86),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 51 1 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1278,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z1985,(R (zp true [37,55,62] [] 0 0 (by decide)) u127 127),Z1985,Z1985⟩,⟨(R u126 Z2774 126),(zp false [17,18,29] [] 0 0 (by decide)),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1447 92),(zp true [14,25,26] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,24] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [29,30,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 11 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z983,(zp true [7,22,25] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1600,(zp true [22,28,31] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp false [51,57] [46] 0 1 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩⟩,⟨⟨Z300,(m.conC 5 (by decide)),Z300,Z300⟩,⟨Z1156,(zp true [11,25,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1856,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 9 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1315,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z1315,Z1315⟩,⟨Z2021,(zp false [3,5] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2816,(zp false [17,29,51] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z767,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z767,Z767⟩,⟨Z1477,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1477,Z1477⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [30,51,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u16 Z792 16),(R (R (zp true [47,62] [16] 0 0 (by decide)) u112 112) u127 127),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1519,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1519,Z1519⟩,⟨(R u107 Z2241 107),(zp false [20,51] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z178,(zb 17 5 (by decide)),Z178,Z178⟩,⟨Z1019,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z1019,Z1019⟩,⟨(R u64 (R u16 Z1635 16) 64),(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z341,(zb 38 2 (by decide)),Z341,Z341⟩,⟨Z1190,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1190,Z1190⟩,⟨Z1886,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z1886,Z1886⟩,⟨(R Z2678 u124 124),(zp false [9,17,18] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,14] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1346 92),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2056,(zp false [5,9] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨(R u64 Z2849 64),(zp false [18,29,57] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z898,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z898,Z898⟩,⟨(R u126 Z1558 126),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨bk45.1.2.2.1.2.1,(zp false [24,33] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 23 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u86 Z1072 86),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1756,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z359,(zb 44 0 (by decide)),Z359,Z359⟩,⟨(R Z1222 u22 22),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1962,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨Z2731,(zp false [9,24,30] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [13,59] [32] 0 0 (by decide)) u78 78) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1391 92),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2087,(zp false [6,29] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2878,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z2878,Z2878⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 5 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z941,(zp true [7,14,31] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1585,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1585,Z1585⟩,⟨bk109.1.2.1.2.1,(zp false [30,33] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z262,(zb 26 5 (by decide)),Z262,Z262⟩,⟨(R (R u86 Z1143 86) u88 88),(zp true [11,19,55] [] 0 0 (by decide)),(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,9,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z392,(zb 53 0 (by decide)),Z392,Z392⟩,⟨Z1286,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1286,Z1286⟩,⟨Z1990,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1990,Z1990⟩,⟨(R u126 (R u86 Z2778 86) 126),(zp false [17,20,29] [] 0 0 (by decide)),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [22,47] [16] 0 0 (by decide)) u112 112),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1456 92),(zp true [14,26,28] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨Z2175,(zp false [9,51] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2961,(zp false [29,33,51] [] 0 0 (by decide)),Z2961,Z2961⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z988,(zp true [7,22,55] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1606,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,9] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z308,(zb 33 2 (by decide)),Z308,Z308⟩,⟨Z1160,(R (zp true [11,25,62] [] 0 0 (by decide)) u127 127),Z1160,Z1160⟩,⟨Z1863,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z471,(zb 57 4 (by decide)),Z471,Z471⟩,⟨Z1325,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1325,Z1325⟩,⟨Z2028,(zp false [3,18] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨Z2823,(zp false [17,30,51] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1490,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨bk43.1.2.2.1.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u16 Z796 16),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1531,(zp true [19,25,55] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk43.2.1.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z183,(zb 18 5 (by decide)),Z183,Z183⟩,⟨(R u92 Z1029 92),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (zp true [25,26,62] [] 0 0 (by decide)) u127 127),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨bk113.1.1.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z347,(zb 39 2 (by decide)),Z347,Z347⟩,⟨Z1194,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1194,Z1194⟩,⟨Z1890,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1890,Z1890⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,25] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1351,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z1351,Z1351⟩,⟨Z2061,(zp false [5,24] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2853,(zp false [20,29,33] [] 0 0 (by decide)),Z2853,Z2853⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 0 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z906 u22 22),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1573,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(zp false [29,30] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 23 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1094,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1774,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 44 5 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1226,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1226,Z1226⟩,⟨Z1967,(zp true [37,38,55] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R (R Z2759 u22 22) u62 62),(zp false [9,29,51] [] 0 0 (by decide)),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u92 Z599 92),(zp true [14,31] [32] 0 1 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1395 92),(zp true [14,22,25] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2096 u112 112),(zp false [6,39] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨Z88,(zb 5 4 (by decide)),Z88,Z88⟩,⟨Z960,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z960,Z960⟩,⟨Z1589,(zp true [22,25,55] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨Z2329,(zp false [30,54] [46] 0 1 (by decide)),Z2329,Z2329⟩⟩,⟨⟨(R u86 Z276 86),(zb 28 4 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1148,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1148,Z1148⟩,⟨Z1833,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1833,Z1833⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 53 4 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1302,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1302,Z1302⟩,⟨Z1994,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1994,Z1994⟩,⟨Z2796,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2179,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2179,Z2179⟩,⟨(R u126 Z2978 126),(zp false [29,39,53] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z141,(zb 13 4 (by decide)),Z141,Z141⟩,⟨Z993,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z993,Z993⟩,⟨Z1615,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z1615,Z1615⟩,⟨(R u64 (R u16 Z2455 16) 64),(zp false [3,5,39] [] 0 0 (by decide)),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨Z321,(zb 34 0 (by decide)),Z321,Z321⟩,⟨Z1164,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),Z1164,Z1164⟩,⟨Z1873,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),Z1873,Z1873⟩,⟨Z2648,(zp false [6,9,30] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z480,(zb 59 2 (by decide)),Z480,Z480⟩,⟨(R Z1330 u28 28),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2043,(zp false [3,29] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2836,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z780 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1497,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1497,Z1497⟩,⟨bk107.1.2.2.2.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,11,14] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1544 u22 22) u62 62),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z188,(zb 20 2 (by decide)),Z188,Z188⟩,⟨(R Z1038 u88 88),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [25,28,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z351,(zb 41 3 (by decide)),Z351,Z351⟩,⟨(R Z1198 u88 88),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1381 u28 28),(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2066,(zp false [5,51] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨(R u64 Z2857 64),(zp false [20,29,54] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u86 Z921 86),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1577,(zp true [19,38,55] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.1.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 25 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u86 Z1129 86),(zp true [11,14,25] [] 0 0 (by decide)),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1780,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨bk113.1.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z369,(zb 48 2 (by decide)),Z369,Z369⟩,⟨Z1258,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z1258,Z1258⟩,⟨Z1975,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1975,Z1975⟩,⟨(R u126 (R u86 Z2769 86) 126),(zp false [9,30,57] [] 0 0 (by decide)),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1441 92),(zp true [14,22,38] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R Z2101 u112 112),(zp false [9,17] [46] 0 1 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk113.2.2.2.1.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 9 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z970,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z970,Z970⟩,⟨Z1593,(zp true [22,26,31] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk45.2.1.2.1.2.2,(zp false [39,53] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z286,(zb 29 2 (by decide)),Z286,Z286⟩,⟨Z1152,(zp true [11,25,28] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1847,(zp true [28,31,35] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 54 3 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1307,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2008,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),Z2008,Z2008⟩,⟨Z2809,(zp false [17,24,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z724,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z724,Z724⟩,⟨Z1468,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨Z2202,(zp false [17,30] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R u126 Z2991 126),(zp false [29,51,54] [] 0 0 (by decide)),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z162,(zb 14 2 (by decide)),Z162,Z162⟩,⟨Z1001,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1001,Z1001⟩,⟨(R Z1622 u127 127),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z330,(zb 35 2 (by decide)),Z330,Z330⟩,⟨Z1169,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z1169,Z1169⟩,⟨Z1877,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1877,Z1877⟩,⟨Z2661,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z495,(m.conC 1 (by decide)),Z495,Z495⟩,⟨(R u92 Z1336 92),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2048,(zp false [3,39] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2840,(zp false [18,24,29] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1506,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1506,Z1506⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,53] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
