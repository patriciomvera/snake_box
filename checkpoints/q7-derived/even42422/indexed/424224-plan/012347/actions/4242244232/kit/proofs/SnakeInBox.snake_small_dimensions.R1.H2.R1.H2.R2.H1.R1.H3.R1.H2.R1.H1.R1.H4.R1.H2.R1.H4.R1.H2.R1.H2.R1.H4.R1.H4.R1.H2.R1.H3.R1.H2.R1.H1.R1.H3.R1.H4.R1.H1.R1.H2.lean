import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s32274 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220433) (lf 7330050785432590) (lf 3589)) (node (lf 30241275545) (lf 33328790648) (lf 30241275545) (lf 30241275545)) (node (lf 25684698779) (lf 13216721174568) (lf 25684698779) (lf 25684698779)) (node (lf 17209720673434) (lf 16247770109988) (lf 17209720673434) (lf 17209720673434))) (node (node (lf 4757210232804084740) (lf 198981) (lf 16790411339818) (lf 4757210232804084740)) (node (lf 14103628297) (lf 14587889494032) (lf 14103628297) (lf 14103628297)) (node (lf 50691232) (lf 25802866734) (lf 50691232) (lf 50691232)) (node (lf 60132005) (lf 32002333752) (lf 60132005) (lf 60132005))) (node (node (lf 10877042234502) (lf 201607) (lf 6697148158074922) (lf 10877042234502)) (node (lf 31855040141) (lf 11840967949340) (lf 31855040141) (lf 31855040141)) (node (lf 54892173) (lf 17072528093280) (lf 54892173) (lf 54892173)) (node (lf 62772430) (lf 8314800089090056) (lf 62772430) (lf 62772430))) (node (node (lf 14430743) (lf 13217267744812) (lf 16799526607932) (lf 14430743)) (node (lf 10774259678340642) (lf 11840968480798) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 16796599297220) (lf 29967806478) (lf 16796599297220) (lf 16796599297220)) (node (lf 31773241) (lf 6203738284902412) (lf 31773241) (lf 31773241)))) (node (node (node (lf 83595) (lf 210207) (lf 16236883769358) (lf 83595)) (node (lf 26147) (lf 15412515321872) (lf 26147) (lf 26147)) (node (lf 21723960603676) (lf 15416273427500) (lf 21723960603676) (lf 21723960603676)) (node (lf 30257295520) (lf 16385209588774) (lf 30257295520) (lf 30257295520))) (node (node (lf 7048439726935172) (lf 216399) (lf 16381584137284) (lf 7048439726935172)) (node (lf 31319216777) (lf 7258858749180952) (lf 31319216777) (lf 31319216777)) (node (lf 60140229) (lf 12806283359286) (lf 60140229) (lf 60140229)) (node (lf 31773257) (lf 16385215880254) (lf 31773257) (lf 31773257))) (node (node (lf 10884489737) (lf 13216054804496) (lf 16378081343530) (lf 10884489737)) (node (lf 14911036967) (lf 17065010286620) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853485732878) (lf 28355620872) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 55889) (lf 6697143594672136) (lf 55889) (lf 55889))) (node (node (lf 9857674860046344) (lf 26221245486) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 64054436) (lf 6556821374921758) (lf 64054436) (lf 64054436)) (node (lf 108231) (lf 28358766612) (lf 108231) (lf 108231)) (node (lf 65923821) (lf 7330050516997132) (lf 65923821) (lf 65923821)))) (node (node (node (lf 37032581) (lf 207143) (lf 16376749153300) (lf 37032581)) (node (lf 8033879178167428) (lf 6415394811697168) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471207455) (lf 7261197895761964) (lf 8471207455) (lf 8471207455)) (node (lf 117443) (lf 16383600024618) (lf 117443) (lf 117443))) (node (node (lf 44906123) (lf 213345) (lf 8385584908751908) (lf 44906123)) (node (lf 25144153739) (lf 7259820821862424) (lf 25144153739) (lf 25144153739)) (node (lf 10890807817) (lf 7895892866672698) (lf 10890807817) (lf 10890807817)) (node (lf 17073762832552) (lf 5850244757067784) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 21647137417) (lf 13770107686936) (lf 16378886649904) (lf 21647137417)) (node (lf 90673) (lf 33053724) (lf 90673) (lf 90673)) (node (lf 13040393745) (lf 14519710525452) (lf 13040393745) (lf 13040393745)) (node (lf 16271067733) (lf 16373517940744) (lf 16271067733) (lf 16271067733))) (node (node (lf 8141339) (lf 14593536337978) (lf 8141339) (lf 8141339)) (node (lf 25683644055) (lf 8740314044999710) (lf 25683644055) (lf 25683644055)) (node (lf 31769177) (lf 29976772656) (lf 31769177) (lf 31769177)) (node (lf 31769153) (lf 13075507345420) (lf 31769153) (lf 31769153)))) (node (node (node (lf 37556871) (lf 214327) (lf 15964972306468) (lf 37556871)) (node (lf 86569) (lf 8738250581634064) (lf 86569) (lf 86569)) (node (lf 25684438174) (lf 8741140557774892) (lf 25684438174) (lf 25684438174)) (node (lf 27576869) (lf 28366633010) (lf 27576869) (lf 27576869))) (node (node (lf 45423237) (lf 207213) (lf 8177090014781476) (lf 45423237)) (node (lf 14641550861) (lf 8738526533284888) (lf 14641550861) (lf 14641550861)) (node (lf 31329723081) (lf 14183088823368) (lf 31329723081) (lf 31329723081)) (node (lf 121579) (lf 8384069322156040) (lf 121579) (lf 121579))) (node (node (lf 47000211) (lf 51182620) (lf 15968447265852) (lf 47000211)) (node (lf 12866065) (lf 17070110579740) (lf 12866065) (lf 12866065)) (node (lf 15421268398224) (lf 16246153205772) (lf 15421268398224) (lf 15421268398224)) (node (lf 31780407) (lf 5991532539160588) (lf 31780407) (lf 31780407))) (node (node (lf 10069194215795726) (lf 14596220692558) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 16255308313) (lf 13766462823464) (lf 16255308313) (lf 16255308313)) (node (lf 47691) (lf 14522132745252) (lf 47691) (lf 47691)) (node (lf 200969) (lf 6202639041701902) (lf 200969) (lf 200969))))) (node (node (node (node (lf 9735) (lf 205077) (lf 8596688190067726) (lf 9735)) (node (lf 25946305169) (lf 7047339124469776) (lf 25946305169) (lf 25946305169)) (node (lf 25145726619) (lf 8739903070313512) (lf 25145726619) (lf 25145726619)) (node (lf 49759) (lf 15347303863334) (lf 49759) (lf 49759))) (node (node (lf 20573393543) (lf 206149) (lf 41973816) (lf 20573393543)) (node (lf 14107824649) (lf 11565283686424) (lf 14107824649) (lf 14107824649)) (node (lf 38467) (lf 15420836846638) (lf 38467) (lf 38467)) (node (lf 27037223) (lf 28371355708) (lf 27037223) (lf 27037223))) (node (node (lf 14177456430726) (lf 213375) (lf 8315629286219818) (lf 14177456430726)) (node (lf 31855037069) (lf 13765120637980) (lf 31855037069) (lf 31855037069)) (node (lf 54889101) (lf 14519709476872) (lf 54889101) (lf 54889101)) (node (lf 56941) (lf 7329775102217224) (lf 56941) (lf 56941))) (node (node (lf 40185479) (lf 14179340426284) (lf 40185479) (lf 40185479)) (node (lf 48064147) (lf 7048715393062942) (lf 48064147) (lf 48064147)) (node (lf 48729) (lf 15349981936654) (lf 48729) (lf 48729)) (node (lf 33484826856) (lf 7329638200133644) (lf 33484826856) (lf 33484826856)))) (node (node (node (lf 6836920372497540) (lf 218399) (lf 8316587600804878) (lf 6836920372497540)) (node (lf 91811) (lf 6062589015505936) (lf 91811) (lf 91811)) (node (lf 8740697647) (lf 6767929488075820) (lf 8740697647) (lf 8740697647)) (node (lf 54885) (lf 28364533802) (lf 54885) (lf 54885))) (node (node (lf 3938827) (lf 214357) (lf 6203878945082404) (lf 3938827)) (node (lf 15965644998792) (lf 11565285265432) (lf 15965644998792) (lf 15965644998792)) (node (lf 5876288089845695494) (lf 14180672904246) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 6489412817325690920) (lf 16246171031632) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 9575653213215752) (lf 14590444349456) (lf 8598066337709098) (lf 9575653213215752)) (node (lf 6319525391) (lf 12804923349020) (lf 6319525391) (lf 6319525391)) (node (lf 32132931215) (lf 14525346642952) (lf 32132931215) (lf 32132931215)) (node (lf 53809) (lf 7330599735944200) (lf 53809) (lf 53809))) (node (node (lf 9857679021582344) (lf 30115938350) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 93751) (lf 6768202486936606) (lf 93751) (lf 93751)) (node (lf 126687) (lf 14527765717012) (lf 126687) (lf 126687)) (node (lf 65661164) (lf 8596687921632268) (lf 65661164) (lf 65661164)))) (node (node (node (lf 39131781) (lf 199979) (lf 6696732888421396) (lf 39131781)) (node (lf 5299825684777029154) (lf 7470925982226448) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062194735) (lf 13217258045484) (lf 17062194735) (lf 17062194735)) (node (lf 118467) (lf 28366106672) (lf 118467) (lf 118467))) (node (node (lf 3896777227) (lf 202083) (lf 8174890991509540) (lf 3896777227)) (node (lf 8245948021818506) (lf 11840184145944) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5911824443228325896) (lf 15418160365626) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62773995) (lf 9638995040264) (lf 62773995) (lf 62773995))) (node (node (lf 28093784717) (lf 21917400088) (lf 8600953361059888) (lf 28093784717)) (node (lf 8737021481) (lf 24460684316) (lf 8737021481) (lf 8737021481)) (node (lf 21271057) (lf 14521858017292) (lf 21271057) (lf 21271057)) (node (lf 65399539) (lf 8317823746088968) (lf 65399539) (lf 65399539))) (node (node (lf 41760395) (lf 25007291450) (lf 41760395) (lf 41760395)) (node (lf 16930540709014) (lf 17063669723166) (lf 16930540709014) (lf 16930540709014)) (node (lf 31765017) (lf 55394364) (lf 31765017) (lf 31765017)) (node (lf 199939) (lf 16236615333900) (lf 199939) (lf 199939)))) (node (node (node (lf 39657095) (lf 207161) (lf 22322114598) (lf 39657095)) (node (lf 14103629349) (lf 12801183085584) (lf 14103629349) (lf 14103629349)) (node (lf 17071677) (lf 13218583964718) (lf 17071677) (lf 17071677)) (node (lf 30722629) (lf 15971285258290) (lf 30722629) (lf 30722629))) (node (node (lf 10611335695) (lf 199029) (lf 11704606938150) (lf 10611335695)) (node (lf 8200149517) (lf 13214573690904) (lf 8200149517) (lf 8200149517)) (node (lf 8177095005538440) (lf 8741144315871304) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62245549) (lf 12253577372680) (lf 62245549) (lf 62245549))) (node (node (lf 11416121877) (lf 13423424854046) (lf 15969252575292) (lf 11416121877)) (node (lf 23801975441) (lf 28487231516) (lf 23801975441) (lf 23801975441)) (node (lf 108227) (lf 28361956366) (lf 108227) (lf 108227)) (node (lf 65400563) (lf 6695219986180108) (lf 65400563) (lf 65400563))) (node (node (lf 5155429569463331854) (lf 27700034638) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5624718865320136728) (lf 22581632040) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 38427) (lf 14523474927652) (lf 38427) (lf 38427)) (node (lf 198925) (lf 16376747580430) (lf 198925) (lf 198925))))) (node (node (node (node (lf 75397) (lf 214297) (lf 8597100506931214) (lf 75397)) (node (lf 13215790084240) (lf 10877012555792) (lf 13215790084240) (lf 13215790084240)) (node (lf 17205419660442) (lf 15415744446504) (lf 17205419660442) (lf 17205419660442)) (node (lf 115423) (lf 28363485222) (lf 115423) (lf 115423))) (node (node (lf 20573393541) (lf 213321) (lf 31717382200) (lf 20573393541)) (node (lf 22726658697) (lf 14588952197144) (lf 22726658697) (lf 22726658697)) (node (lf 100933) (lf 17070915889198) (lf 100933) (lf 100933)) (node (lf 61197991) (lf 31197024316) (lf 61197991) (lf 61197991))) (node (node (lf 6581132813) (lf 221567) (lf 13079533875242) (lf 6581132813)) (node (lf 16241060825228) (lf 11842310131740) (lf 16241060825228) (lf 16241060825228)) (node (lf 27970341004) (lf 15346490689544) (lf 27970341004) (lf 27970341004)) (node (lf 29151825) (lf 11700579357704) (lf 29151825) (lf 29151825))) (node (node (lf 41758343) (lf 15416273426467) (lf 41758343) (lf 41758343)) (node (lf 63792787) (lf 11840989452318) (lf 63792787) (lf 63792787)) (node (lf 36375) (lf 16385203297294) (lf 36375) (lf 36375)) (node (lf 33484296408) (lf 11426238319628) (lf 33484296408) (lf 33484296408)))) (node (node (node (lf 9703941) (lf 202021) (lf 8390117441460238) (lf 9703941)) (node (lf 5263725831013024772) (lf 8736601314180112) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740695583) (lf 7893829403307052) (lf 8740695583) (lf 8740695583)) (node (lf 58983) (lf 14525355555882) (lf 58983) (lf 58983))) (node (node (lf 19682827) (lf 214359) (lf 8314941286140964) (lf 19682827)) (node (lf 7931189803) (lf 7048439709847576) (lf 7931189803) (lf 7931189803)) (node (lf 60661447) (lf 17066890948662) (lf 60661447) (lf 60661447)) (node (lf 33481411241) (lf 16386429344872) (lf 33481411241) (lf 33481411241))) (node (node (lf 23794622093) (lf 17068640497680) (lf 23638077488) (lf 23794622093)) (node (lf 14910510607) (lf 17065547159580) (lf 14910510607) (lf 14910510607)) (node (lf 8389164252632206) (lf 15352396292104) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 124531) (lf 15961199505416) (lf 124531) (lf 124531))) (node (node (lf 29167530645) (lf 51182638) (lf 29167530645) (lf 29167530645)) (node (lf 8470160935) (lf 8738939655454750) (lf 8470160935) (lf 8470160935)) (node (lf 126615) (lf 16795911120916) (lf 126615) (lf 126615)) (node (lf 6885977045520137278) (lf 6908250365648908) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 51718789) (lf 216367) (lf 16237689075732) (lf 51718789)) (node (lf 24606232199) (lf 12526286298128) (lf 24606232199) (lf 24606232199)) (node (lf 25954186911) (lf 8739491290320940) (lf 25954186911) (lf 25954186911)) (node (lf 120483) (lf 15349990849584) (lf 120483) (lf 120483))) (node (node (lf 9432437527680004) (lf 201065) (lf 16239836557348) (lf 9432437527680004)) (node (lf 8200149547) (lf 17062862806040) (lf 8200149547) (lf 8200149547)) (node (lf 31327621831) (lf 8739906291539008) (lf 31327621831) (lf 31327621831)) (node (lf 62772939) (lf 11014210853896) (lf 62772939) (lf 62772939))) (node (node (lf 28097979017) (lf 23128201244) (lf 25517652024) (lf 28097979017)) (node (lf 17064495) (lf 17067426214940) (lf 17064495) (lf 17064495)) (node (lf 54894225) (lf 15348102357004) (lf 54894225) (lf 54894225)) (node (lf 127733) (lf 11014211902476) (lf 127733) (lf 127733))) (node (node (lf 12803069781130) (lf 14594751899712) (lf 12803069781130) (lf 12803069781130)) (node (lf 8739122713) (lf 6767241756432424) (lf 8739122713) (lf 8739122713)) (node (lf 56994457) (lf 28371402820) (lf 56994457) (lf 56994457)) (node (lf 205711) (lf 8175849842965516) (lf 205711) (lf 205711)))) (node (node (node (lf 52252295) (lf 203069) (lf 12254925841450) (lf 52252295)) (node (lf 7661178377) (lf 8738937776406544) (lf 7661178377) (lf 7661178377)) (node (lf 8740172337) (lf 13219120837678) (lf 8740172337) (lf 8740172337)) (node (lf 64344805) (lf 28369779768) (lf 64344805) (lf 64344805))) (node (node (lf 4866634042318787590) (lf 207221) (lf 22295900198) (lf 4866634042318787590)) (node (lf 14645746213) (lf 13764329508888) (lf 14645746213) (lf 14645746213)) (node (lf 104011) (lf 8740320487450702) (lf 104011) (lf 104011)) (node (lf 33349223) (lf 15964429144072) (lf 33349223) (lf 33349223))) (node (node (lf 55913107) (lf 14590448019486) (lf 16245742149692) (lf 55913107)) (node (lf 23801712784) (lf 6063278089326622) (lf 23801712784) (lf 23801712784)) (node (lf 15727897109) (lf 14522126978062) (lf 15727897109) (lf 15727897109)) (node (lf 64868023) (lf 21511565324) (lf 64868023) (lf 64868023))) (node (node (lf 25677344399) (lf 28496952404) (lf 25677344399) (lf 25677344399)) (node (lf 8471737899) (lf 12529526402088) (lf 8471737899) (lf 8471737899)) (node (lf 128735) (lf 28362962980) (lf 128735) (lf 128735)) (node (lf 206093) (lf 8174063404992526) (lf 206093) (lf 206093))))) (node (node (node (node (lf 75399) (lf 212253) (lf 13075775780878) (lf 75399)) (node (lf 15418974875792) (lf 12526286288912) (lf 15418974875792) (lf 15418974875792)) (node (lf 8202770973) (lf 13217241783340) (lf 8202770973) (lf 8202770973)) (node (lf 12391577405141072) (lf 15349988228134) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27022144137) (lf 203083) (lf 31180509244) (lf 27022144137)) (node (lf 31317118601) (lf 5921852599843864) (lf 31317118601) (lf 31317118601)) (node (lf 11406619796866052) (lf 33319088174) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 64868007) (lf 32002333756) (lf 64868007) (lf 64868007))) (node (node (lf 10884489743) (lf 11841665259536) (lf 13491852310570) (lf 10884489743)) (node (lf 6589011471) (lf 13216704909340) (lf 6589011471) (lf 6589011471)) (node (lf 106063) (lf 15347295998984) (lf 106063) (lf 106063)) (node (lf 29139505) (lf 8174474916549640) (lf 29139505) (lf 29139505))) (node (node (lf 78361) (lf 17068647837740) (lf 78361) (lf 78361)) (node (lf 64317093) (lf 14177439079454) (lf 64317093) (lf 64317093)) (node (lf 114393) (lf 14522128550932) (lf 114393) (lf 114393)) (node (lf 128747) (lf 11701116228620) (lf 128747) (lf 128747)))) (node (node (node (lf 18094597) (lf 197927) (lf 21513664532) (lf 18094597)) (node (lf 44386949) (lf 7892863572529168) (lf 44386949) (lf 44386949)) (node (lf 17062723103) (lf 7894104281216044) (lf 17062723103) (lf 17062723103)) (node (lf 6381115388755739682) (lf 15971283161130) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 53287563) (lf 212315) (lf 6696735035905060) (lf 53287563)) (node (lf 5372024291182269986) (lf 11840163174424) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 102985) (lf 7472855764734010) (lf 102985) (lf 102985)) (node (lf 17073763371176) (lf 16386969361516) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 28089589385) (lf 26212326424) (lf 13492657616944) (lf 28089589385)) (node (lf 14914706959) (lf 25786604572) (lf 14914706959) (lf 14914706959)) (node (lf 13040393801) (lf 16383591111688) (lf 13040393801) (lf 13040393801)) (node (lf 65922739) (lf 13487288907784) (lf 65922739) (lf 65922739))) (node (node (lf 14863981684872) (lf 26220231734) (lf 14863981684872) (lf 14863981684872)) (node (lf 25683650215) (lf 13765134815262) (lf 25683650215) (lf 25683650215)) (node (lf 23374409) (lf 29974151206) (lf 23374409) (lf 23374409)) (node (lf 65089) (lf 12250873095180) (lf 65089) (lf 65089)))) (node (node (node (lf 10228231) (lf 197939) (lf 12116681580580) (lf 10228231)) (node (lf 15829951401634) (lf 15412515331088) (lf 15829951401634) (lf 15829951401634)) (node (lf 25819968694) (lf 14179330726956) (lf 25819968694) (lf 25819968694)) (node (lf 117349) (lf 16246162642992) (lf 117349) (lf 117349))) (node (node (lf 45423243) (lf 199021) (lf 15964957603876) (lf 45423243)) (node (lf 6051088909) (lf 12527378918424) (lf 6051088909) (lf 6051088909)) (node (lf 28104297097) (lf 8741143242129472) (lf 28104297097) (lf 28104297097)) (node (lf 8812479994762410) (lf 8172550771186696) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 75283) (lf 26222821404) (lf 31972685880) (lf 75283)) (node (lf 8737020433) (lf 25802866716) (lf 8737020433) (lf 8737020433)) (node (lf 59089609) (lf 14525347691532) (lf 59089609) (lf 59089609)) (node (lf 125669) (lf 9776971914252) (lf 125669) (lf 125669))) (node (node (lf 9998691925767188) (lf 26222853184) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 16255315481) (lf 11842331629608) (lf 16255315481) (lf 16255315481)) (node (lf 65385161) (lf 31730778220) (lf 65385161) (lf 65385161)) (node (lf 213919) (lf 8600948529221644) (lf 213919) (lf 213919)))) (node (node (node (lf 5509489161) (lf 211265) (lf 14316510158890) (lf 5509489161)) (node (lf 6587435529) (lf 8739899849088016) (lf 6587435529) (lf 6587435529)) (node (lf 11263474171670576) (lf 24997557294) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 62245573) (lf 31193878584) (lf 62245573) (lf 62245573))) (node (node (lf 27821153927) (lf 215971) (lf 15965226039334) (lf 27821153927)) (node (lf 23801976461) (lf 14588963235864) (lf 23801976461) (lf 23801976461)) (node (lf 104075) (lf 17070112174158) (lf 104075) (lf 104075)) (node (lf 17074789935) (lf 11288262494216) (lf 17074789935) (lf 17074789935))) (node (node (lf 14588969297028) (lf 21918972958) (lf 16386402865212) (lf 14588969297028)) (node (lf 91699) (lf 7048440515153950) (lf 91699) (lf 91699)) (node (lf 6128983214411523092) (lf 14523469160462) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271600185) (lf 16239308101644) (lf 16271600185) (lf 16271600185))) (node (node (lf 7824008820894862) (lf 17072526508099) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8471209515) (lf 12804404311080) (lf 8471209515) (lf 8471209515)) (node (lf 108187) (lf 15352403632164) (lf 108187) (lf 108187)) (node (lf 211217) (lf 6696457205206030) (lf 211217) (lf 211217)))))) (node (node (node (node (node (lf 5637) (lf 212243) (lf 8174475721856014) (lf 5637)) (node (lf 25946308241) (lf 33337179256) (lf 25946308241) (lf 25946308241)) (node (lf 33738815155) (lf 8739490753450024) (lf 33738815155) (lf 33738815155)) (node (lf 25475669) (lf 16383598451748) (lf 25475669) (lf 25475669))) (node (node (lf 4758336132710927364) (lf 200005) (lf 23664291888) (lf 4758336132710927364)) (node (lf 7663276553) (lf 8741136799678480) (lf 7663276553) (lf 7663276553)) (node (lf 50684064) (lf 15420031537198) (lf 50684064) (lf 50684064)) (node (lf 118375) (lf 32804497464) (lf 118375) (lf 118375))) (node (node (lf 7258857692533894) (lf 213919) (lf 6908254392180778) (lf 7258857692533894)) (node (lf 23801973389) (lf 21218475036) (lf 23801973389) (lf 23801973389)) (node (lf 62232261) (lf 14518635730952) (lf 62232261) (lf 62232261)) (node (lf 62770382) (lf 6203875186985992) (lf 62770382) (lf 62770382))) (node (node (lf 14433815) (lf 13426112888876) (lf 8319480261300286) (lf 14433815)) (node (lf 10774259140674578) (lf 6415396690745374) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 14872050501780) (lf 28357195790) (lf 14872050501780) (lf 14872050501780)) (node (lf 6777679273082794040) (lf 11288799365132) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 99979) (lf 213279) (lf 16374323247118) (lf 99979)) (node (lf 84643) (lf 17061789054992) (lf 84643) (lf 84643)) (node (lf 21723960596508) (lf 17065547160620) (lf 21723960596508) (lf 21723960596508)) (node (lf 30257291424) (lf 14523476500522) (lf 30257291424) (lf 30257291424))) (node (node (lf 7048439728771718) (lf 221519) (lf 15970877886544) (lf 7048439728771718)) (node (lf 12117354301576) (lf 7892177451498520) (lf 12117354301576) (lf 12117354301576)) (node (lf 8036632260609156) (lf 8738942876680246) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31773225) (lf 15971289976900) (lf 31773225) (lf 31773225))) (node (node (lf 9573450028423176) (lf 13426105548816) (lf 16790399776810) (lf 9573450028423176)) (node (lf 8468585999) (lf 22581628956) (lf 8468585999) (lf 8468585999)) (node (lf 6020685853485730830) (lf 29966233608) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 55857) (lf 7330462296989704) (lf 55857) (lf 55857))) (node (node (lf 9857679021583380) (lf 26222821422) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 64054420) (lf 6767927609027614) (lf 64054420) (lf 64054420)) (node (lf 126675) (lf 28358768660) (lf 126675) (lf 126675)) (node (lf 65661164) (lf 8174475453420556) (lf 65661164) (lf 65661164)))) (node (node (node (lf 39129733) (lf 208167) (lf 6203876797598740) (lf 39129733)) (node (lf 85543) (lf 6767238535206928) (lf 85543) (lf 85543)) (node (lf 17062196783) (lf 7472304129867820) (lf 17062196783) (lf 17062196783)) (node (lf 117411) (lf 16385210637354) (lf 117411) (lf 117411))) (node (node (lf 53302923) (lf 215393) (lf 12116654317604) (lf 53302923)) (node (lf 12804953031818) (lf 7470927055968280) (lf 12804953031818) (lf 12804953031818)) (node (lf 14112033289) (lf 8740317803096122) (lf 14112033289) (lf 14112033289)) (node (lf 120427) (lf 5990982246471688) (lf 120427) (lf 120427))) (node (node (lf 23794621065) (lf 14182424550424) (lf 16791205083184) (lf 23794621065)) (node (lf 6589012521) (lf 12806265531420) (lf 6589012521) (lf 6589012521)) (node (lf 21274129) (lf 15344344246284) (lf 21274129) (lf 21274129)) (node (lf 25579782202468) (lf 7331424369671176) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 15481371) (lf 14594750326842) (lf 15481371) (lf 15481371)) (node (lf 33201942183) (lf 14589768542238) (lf 33201942183) (lf 33201942183)) (node (lf 25473561) (lf 28366684210) (lf 25473561) (lf 25473561)) (node (lf 49729) (lf 13487825778700) (lf 49729) (lf 49729)))) (node (node (node (lf 39654023) (lf 198969) (lf 16239850215460) (lf 39654023)) (node (lf 6587436581) (lf 12526305176592) (lf 6587436581) (lf 6587436581)) (node (lf 98881) (lf 15416281317420) (lf 98881) (lf 98881)) (node (lf 30726757) (lf 14525357653042) (lf 30726757) (lf 30726757))) (node (node (lf 11839114384516) (lf 205711) (lf 8319476771639332) (lf 11839114384516)) (node (lf 8200149541) (lf 12802256827416) (lf 8200149541) (lf 8200149541)) (node (lf 31327621769) (lf 7895894745720904) (lf 31327621769) (lf 31327621769)) (node (lf 62248621) (lf 11291504691208) (lf 62248621) (lf 62248621))) (node (node (lf 47003283) (lf 11840967951902) (lf 16243326221372) (lf 47003283)) (node (lf 17064465) (lf 27681922076) (lf 17064465) (lf 17064465)) (node (lf 43603) (lf 16247763818508) (lf 43603) (lf 43603)) (node (lf 33353331) (lf 6202638773266444) (lf 33353331) (lf 33353331))) (node (node (lf 10069198377858070) (lf 14596229081166) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 10981929802813464) (lf 14178781256744) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 47643) (lf 15346766466084) (lf 47643) (lf 47643)) (node (lf 201993) (lf 10189557213198) (lf 201993) (lf 201993))))) (node (node (node (node (lf 4650039322884967428) (lf 206101) (lf 12113702576142) (lf 4650039322884967428)) (node (lf 30241272465) (lf 7258445358575632) (lf 30241272465) (lf 30241272465)) (node (lf 13081846043802) (lf 14178793856040) (lf 13081846043802) (lf 13081846043802)) (node (lf 48719) (lf 14523475451942) (lf 48719) (lf 48719))) (node (node (lf 22720877191) (lf 209221) (lf 26348652600) (lf 22720877191)) (node (lf 5335924988247821320) (lf 11840162641944) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 101059) (lf 17070110579758) (lf 101059) (lf 101059)) (node (lf 62771943) (lf 28374507580) (lf 62771943) (lf 62771943))) (node (node (lf 14177456166022) (lf 215423) (lf 8385998030921770) (lf 14177456166022)) (node (lf 12117892221068) (lf 14177439071260) (lf 12117892221068) (lf 12117892221068)) (node (lf 62235277) (lf 28361953288) (lf 62235277) (lf 62235277)) (node (lf 29153873) (lf 8174200038640648) (lf 29153873) (lf 29153873))) (node (node (lf 48050839) (lf 14182429793324) (lf 48050839) (lf 48050839)) (node (lf 63794867) (lf 7470927861274654) (lf 63794867) (lf 63794867)) (node (lf 61017) (lf 15971275821070) (lf 61017) (lf 61017)) (node (lf 33484826840) (lf 8174063136557068) (lf 33484826840) (lf 33484826840)))) (node (node (node (lf 68101) (lf 220447) (lf 8386956345506830) (lf 68101)) (node (lf 84517) (lf 10877016751120) (lf 84517) (lf 84517)) (node (lf 8740697631) (lf 7049404466883628) (lf 8740697631) (lf 8740697631)) (node (lf 58981) (lf 29975146538) (lf 58981) (lf 58981))) (node (node (lf 11278859) (lf 217429) (lf 11429459545124) (lf 11278859)) (node (lf 15966585310344) (lf 6415121007530008) (lf 15966585310344) (lf 15966585310344)) (node (lf 54366919) (lf 14592989767734) (lf 54366919) (lf 54366919)) (node (lf 33481412297) (lf 16383609986128) (lf 33481412297) (lf 33481412297))) (node (node (lf 9575653213214728) (lf 14594739316752) (lf 8319477576945706) (lf 9575653213214728)) (node (lf 14910510631) (lf 13217241782300) (lf 14910510631) (lf 14910510631)) (node (lf 32132402831) (lf 14311926571016) (lf 32132402831) (lf 32132402831)) (node (lf 27566641) (lf 18269368328) (lf 27566641) (lf 27566641))) (node (node (lf 21649239701) (lf 33328787502) (lf 21649239701) (lf 21649239701)) (node (lf 8470687283) (lf 7894102402167838) (lf 8470687283) (lf 8470687283)) (node (lf 114327) (lf 15971277393940) (lf 114327) (lf 114327)) (node (lf 125164) (lf 12113433092108) (lf 125164) (lf 125164)))) (node (node (node (lf 43326085) (lf 203051) (lf 12114507882516) (lf 43326085)) (node (lf 5299825134215644166) (lf 7893138450438160) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062194719) (lf 7261747651579948) (lf 17062194719) (lf 17062194719)) (node (lf 118435) (lf 29976719408) (lf 118435) (lf 118435))) (node (node (lf 3896777221) (lf 207203) (lf 8315628480913444) (lf 3896777221)) (node (lf 16105366963338) (lf 13764315339800) (lf 16105366963338) (lf 16105366963338)) (node (lf 5912387943877872648) (lf 17067427819578) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65919723) (lf 9638996088840) (lf 65919723) (lf 65919723))) (node (node (lf 28097979021) (lf 26212367384) (lf 8390122004863024) (lf 28097979021)) (node (lf 6589010449) (lf 13768878748700) (lf 6589010449) (lf 6589010449)) (node (lf 25469457) (lf 15346491738124) (lf 25469457) (lf 25469457)) (node (lf 125683) (lf 8388192490790920) (lf 125683) (lf 125683))) (node (node (lf 49102491) (lf 26221280314) (lf 49102491) (lf 49102491)) (node (lf 16929599868054) (lf 11842310658088) (lf 16929599868054) (lf 16929599868054)) (node (lf 59093717) (lf 58540092) (lf 59093717) (lf 59093717)) (node (lf 201607) (lf 16374054811660) (lf 201607) (lf 201607)))) (node (node (node (lf 43851399) (lf 212283) (lf 22322116646) (lf 43851399)) (node (lf 7663276583) (lf 7050087903559696) (lf 7663276583) (lf 7663276583)) (node (lf 8740696625) (lf 15417615608878) (lf 8740696625) (lf 8740696625)) (node (lf 30722597) (lf 16383602121778) (lf 30722597) (lf 30722597))) (node (node (lf 10615529999) (lf 200053) (lf 12116922753062) (lf 10615529999)) (node (lf 14645748269) (lf 7261744967225368) (lf 14645748269) (lf 14645748269)) (node (lf 8177644761352328) (lf 15420039413832) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 121517) (lf 21510516744) (lf 121517) (lf 121517))) (node (node (lf 9712814068605956) (lf 13426109218846) (lf 16244131530812) (lf 9712814068605956)) (node (lf 25950509713) (lf 17072526508060) (lf 25950509713) (lf 25950509713)) (node (lf 124627) (lf 29972569102) (lf 124627) (lf 124627)) (node (lf 65400551) (lf 11291505739788) (lf 65400551) (lf 65400551))) (node (node (lf 21650814607) (lf 15421659725908) (lf 21650814607) (lf 21650814607)) (node (lf 10985779033821208) (lf 6556822717099048) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 63003) (lf 15348108648484) (lf 63003) (lf 63003)) (node (lf 199949) (lf 5992632319232014) (lf 199949) (lf 199949))))) (node (node (node (node (lf 83589) (lf 217369) (lf 6697281838933006) (lf 83589)) (node (lf 15414813339792) (lf 11564209944592) (lf 15414813339792) (lf 15414813339792)) (node (lf 17205014647962) (lf 17065011900456) (lf 17205014647962) (lf 17205014647962)) (node (lf 114383) (lf 29974097958) (lf 114383) (lf 114383))) (node (node (lf 22722978441) (lf 214345) (lf 32791128120) (lf 22722978441)) (node (lf 31317118629) (lf 15413589063704) (lf 31317118629) (lf 31317118629)) (node (lf 13578310213) (lf 28487231534) (lf 13578310213) (lf 13578310213)) (node (lf 64872167) (lf 31730751548) (lf 64872167) (lf 64872167))) (node (node (lf 10876100109) (lf 13420736819216) (lf 15965762908202) (lf 10876100109)) (node (lf 16241464264844) (lf 22560657436) (lf 16241464264844) (lf 16241464264844)) (node (lf 31730013324) (lf 14522125405192) (lf 31730013324) (lf 31730013324)) (node (lf 29151793) (lf 11700580406280) (lf 29151793) (lf 29151793))) (node (node (lf 48053911) (lf 15416291016748) (lf 48053911) (lf 48053911)) (node (lf 32664022707) (lf 12528165346334) (lf 32664022707) (lf 32664022707)) (node (lf 60951) (lf 28361959444) (lf 60951) (lf 60951)) (node (lf 128635) (lf 11426239368204) (lf 128635) (lf 128635)))) (node (node (node (lf 18092549) (lf 204069) (lf 11428946791444) (lf 18092549)) (node (lf 10280713976038404) (lf 10877037722640) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17062723127) (lf 8738254339730476) (lf 17062723127) (lf 17062723127)) (node (lf 58987) (lf 15349989276714) (lf 58987) (lf 58987))) (node (node (lf 37558923) (lf 217431) (lf 6204153822991396) (lf 37558923)) (node (lf 7931188747) (lf 7470652178059288) (lf 7931188747) (lf 7931188747)) (node (lf 54365831) (lf 7894518477127738) (lf 54365831) (lf 54365831)) (node (lf 31332864681) (lf 16386432490600) (lf 31332864681) (lf 31332864681))) (node (node (lf 28089589389) (lf 21915302928) (lf 15966568214576) (lf 28089589389)) (node (lf 8468057615) (lf 23118501916) (lf 8468057615) (lf 8468057615)) (node (lf 8389164252630158) (lf 15971274248200) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 30729779) (lf 16373517938696) (lf 30729779) (lf 30729779))) (node (node (lf 29167530633) (lf 13426115510326) (lf 29167530633) (lf 29167530633)) (node (lf 5588619561984091158) (lf 13215378997278) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8670640303869078) (lf 28363014180) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65145) (lf 7330462833860620) (lf 65145) (lf 65145)))) (node (node (node (lf 51726981) (lf 198961) (lf 16375128553492) (lf 51726981)) (node (lf 31052354215) (lf 12801165253648) (lf 31052354215) (lf 31052354215)) (node (lf 25954184863) (lf 13767013863468) (lf 25954184863) (lf 25954184863)) (node (lf 124611) (lf 14527773057072) (lf 124611) (lf 124611))) (node (node (lf 9432439138292740) (lf 204137) (lf 13078728570916) (lf 9432439138292740)) (node (lf 6588487181) (lf 20434148376) (lf 6588487181) (lf 6588487181)) (node (lf 31325523593) (lf 14182015081536) (lf 31325523593) (lf 31325523593)) (node (lf 62772907) (lf 9776433994760) (lf 62772907) (lf 62772907))) (node (node (lf 28097987217) (lf 26217568284) (lf 27938289720) (lf 28097987217)) (node (lf 12869137) (lf 24997557276) (lf 12869137) (lf 12869137)) (node (lf 30253883081) (lf 29967282188) (lf 30253883081) (lf 30253883081)) (node (lf 33484557013) (lf 5780013988191244) (lf 33484557013) (lf 33484557013))) (node (node (lf 8194894349) (lf 15419385626688) (lf 8194894349) (lf 8194894349)) (node (lf 16257413687) (lf 7259822969346088) (lf 16257413687) (lf 16257413687)) (node (lf 59093705) (lf 27959273040) (lf 59093705) (lf 59093705)) (node (lf 206083) (lf 8386956077071372) (lf 206083) (lf 206083)))) (node (node (node (lf 6977933276680327) (lf 205117) (lf 22858985514) (lf 6977933276680327)) (node (lf 14107824679) (lf 13213499949072) (lf 14107824679) (lf 14107824679)) (node (lf 17070649) (lf 14181197181998) (lf 17070649) (lf 17070649)) (node (lf 61196997) (lf 29980392504) (lf 61196997) (lf 61196997))) (node (node (lf 4866635141830415366) (lf 203659) (lf 15965226037286) (lf 4866635141830415366)) (node (lf 14641547789) (lf 7473263518194712) (lf 14641547789) (lf 14641547789)) (node (lf 11618137542525962) (lf 14596210993230) (lf 11618137542525962) (lf 11618137542525962)) (node (lf 33349199) (lf 16239307053064) (lf 33349199) (lf 33349199))) (node (node (lf 40184453) (lf 14594742986782) (lf 16383181627452) (lf 40184453)) (node (lf 25816291472) (lf 11566090571806) (lf 25816291472) (lf 25816291472)) (node (lf 15725791765) (lf 15346760698894) (lf 15725791765) (lf 15725791765)) (node (lf 17075645566134) (lf 21511567372) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 7821947101064334) (lf 28505341012) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8202774059) (lf 6768203829113896) (lf 8202774059) (lf 8202774059)) (node (lf 114331) (lf 29973575716) (lf 114331) (lf 114331)) (node (lf 208141) (lf 8314800894396430) (lf 208141) (lf 208141))))) (node (node (node (node (lf 83591) (lf 215325) (lf 13488094214158) (lf 83591)) (node (lf 18979) (lf 12801165244432) (lf 18979) (lf 18979)) (node (lf 8740166173) (lf 13766999694380) (lf 8740166173) (lf 8740166173)) (node (lf 30255981217) (lf 15971282112550) (lf 30255981217) (lf 30255981217))) (node (node (lf 5921439234722948) (lf 206155) (lf 31717382204) (lf 5921439234722948)) (node (lf 23800924809) (lf 6062590089247768) (lf 23800924809) (lf 23800924809)) (node (lf 55939781) (lf 6768205708162102) (lf 55939781) (lf 55939781)) (node (lf 60657319) (lf 32804497468) (lf 60657319) (lf 60657319))) (node (node (lf 6581131785) (lf 13423421184016) (lf 14316489177130) (lf 6581131785)) (node (lf 14911036971) (lf 13766462820380) (lf 14911036971) (lf 14911036971)) (node (lf 14919441935) (lf 14523467587592) (lf 14919441935) (lf 14919441935)) (node (lf 55913) (lf 8315212405953544) (lf 55913) (lf 55913))) (node (node (lf 7656975881) (lf 23128243244) (lf 7656975881) (lf 7656975881)) (node (lf 64317077) (lf 15414394379294) (lf 64317077) (lf 64317077)) (node (lf 111303) (lf 14522665423892) (lf 111303) (lf 111303)) (node (lf 128699) (lf 11701117277196) (lf 128699) (lf 128699)))) (node (node (node (lf 9710085) (lf 200999) (lf 14315164835860) (lf 9710085)) (node (lf 60117669) (lf 8737288508952592) (lf 60117669) (lf 60117669)) (node (lf 8471211567) (lf 8738529217639468) (lf 8471211567) (lf 8471211567)) (node (lf 118501) (lf 15972893773866) (lf 118501) (lf 118501))) (node (node (lf 40705675) (lf 221531) (lf 7330053738222628) (lf 40705675)) (node (lf 5372023466279846922) (lf 6415395885439000) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14112034373) (lf 8739493169369146) (lf 14112034373) (lf 14112034373)) (node (lf 16042568028328) (lf 5216926054750216) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 23798817423) (lf 13424765463576) (lf 14317294483504) (lf 23798817423)) (node (lf 5444222897855681574) (lf 27669322780) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 21274185) (lf 16385201724424) (lf 21274185) (lf 21274185)) (node (lf 8813030826419378) (lf 14311925774344) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14864921996424) (lf 13426116558906) (lf 14864921996424) (lf 14864921996424)) (node (lf 25683650199) (lf 8739901728136222) (lf 25683650199) (lf 25683650199)) (node (lf 31765077) (lf 28364587050) (lf 31765077) (lf 31765077)) (node (lf 33342017) (lf 18806239244) (lf 33342017) (lf 33342017)))) (node (node (node (lf 18616839) (lf 199987) (lf 22053679140) (lf 18616839)) (node (lf 15828072088710) (lf 17061789064208) (lf 15828072088710) (lf 15828072088710)) (node (lf 13219823971486) (lf 7895890987624492) (lf 13219823971486) (lf 13219823971486)) (node (lf 28627557) (lf 16247773255728) (lf 28627557) (lf 28627557))) (node (node (lf 23257750149) (lf 200045) (lf 16239836559396) (lf 23257750149)) (node (lf 14641550885) (lf 6768201681630232) (lf 14641550885) (lf 14641550885)) (node (lf 31329718981) (lf 15418965672000) (lf 31329718981) (lf 31329718981)) (node (lf 121453) (lf 11015016163336) (lf 121453) (lf 121453))) (node (node (lf 13380115) (lf 27700010012) (lf 32779565112) (lf 13380115)) (node (lf 17064493) (lf 14595394670620) (lf 17064493) (lf 17064493)) (node (lf 54891153) (lf 15349981412364) (lf 54891153) (lf 54891153)) (node (lf 125653) (lf 6694807669316620) (lf 125653) (lf 125653))) (node (node (lf 9998691925767180) (lf 14183106911304) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8739115545) (lf 12529507523624) (lf 8739115545) (lf 8739115545)) (node (lf 56988313) (lf 31733923948) (lf 56988313) (lf 56988313)) (node (lf 222127) (lf 8390117173024780) (lf 222127) (lf 222127)))) (node (node (node (lf 9804456457) (lf 213313) (lf 15965777612842) (lf 9804456457)) (node (lf 14105727525) (lf 14175572630544) (lf 14105727525) (lf 14105727525)) (node (lf 25954181793) (lf 14182002491438) (lf 25954181793) (lf 25954181793)) (node (lf 62245541) (lf 31197024312) (lf 62245541) (lf 62245541))) (node (node (lf 27824824975) (lf 217465) (lf 16240104994854) (lf 27824824975)) (node (lf 31856089771) (lf 8741137873420312) (lf 31856089771) (lf 31856089771)) (node (lf 61710027) (lf 8741145926484052) (lf 61710027) (lf 61710027)) (node (lf 32139496654) (lf 11288263542792) (lf 32139496654) (lf 32139496654))) (node (node (lf 77335) (lf 26213940254) (lf 16798721298492) (lf 77335)) (node (lf 7933290003) (lf 7892865451577374) (lf 7933290003) (lf 7933290003)) (node (lf 6128982939130169364) (lf 15348102881294) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 31779433) (lf 16789063919628) (lf 31779433) (lf 31779433))) (node (node (lf 7824008685366414) (lf 17072546181216) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5660817894048289818) (lf 7261197358891048) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128715) (lf 15971281588260) (lf 128715) (lf 128715)) (node (lf 213265) (lf 6204150870201358) (lf 213265) (lf 213265)))))) (node (node (node (node (node (lf 9733) (lf 198933) (lf 8315213211259918) (lf 9733)) (node (lf 30241275537) (lf 5921439209238544) (lf 30241275537) (lf 30241275537)) (node (lf 25684694683) (lf 13766476992552) (lf 25684694683) (lf 25684694683)) (node (lf 25475613) (lf 16385209064484) (lf 25475613) (lf 25475613))) (node (node (lf 4758337232222555140) (lf 202053) (lf 23664293936) (lf 4758337232222555140)) (node (lf 14107828777) (lf 15412523221008) (lf 14107828777) (lf 14107828777)) (node (lf 35395) (lf 17069305270318) (lf 35395) (lf 35395)) (node (lf 27577895) (lf 28369779772) (lf 27577895) (lf 27577895))) (node (node (lf 14175577117830) (lf 210303) (lf 7330466860392490) (lf 14175577117830)) (node (lf 31856089765) (lf 12528165338140) (lf 31856089765) (lf 31856089765)) (node (lf 62232205) (lf 15343269451784) (lf 62232205) (lf 62232205)) (node (lf 32139496654) (lf 11425701448712) (lf 32139496654) (lf 32139496654))) (node (node (lf 40185491) (lf 13767023562796) (lf 40185491) (lf 40185491)) (node (lf 10774259677545490) (lf 6556134180149278) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 16796599297172) (lf 29967808526) (lf 16796599297172) (lf 16796599297172)) (node (lf 33485089513) (lf 11288800413708) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 83603) (lf 215327) (lf 16786641680398) (lf 83603)) (node (lf 85667) (lf 19360397328) (lf 85667) (lf 85667)) (node (lf 97855) (lf 23118502956) (lf 97855) (lf 97855)) (node (lf 15491735330976) (lf 15348110221354) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 7048439728771716) (lf 211285) (lf 16386415975528) (lf 7048439728771716)) (node (lf 15966585310372) (lf 8736602387921944) (lf 15966585310372) (lf 15966585310372)) (node (lf 101959) (lf 13218600222774) (lf 101959) (lf 101959)) (node (lf 27562537) (lf 16246167885892) (lf 27562537) (lf 27562537))) (node (node (lf 9575649051678728) (lf 13770105589776) (lf 8175853869497386) (lf 9575649051678728)) (node (lf 14911036943) (lf 23097530396) (lf 14911036943) (lf 14911036943)) (node (lf 6020685853350202382) (lf 28355622920) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 28615217) (lf 8174887233413128) (lf 28615217) (lf 28615217))) (node (node (lf 5047131659050690568) (lf 26894700590) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 32795871380) (lf 7893827524258846) (lf 32795871380) (lf 32795871380)) (node (lf 108183) (lf 14525349788692) (lf 108183) (lf 108183)) (node (lf 128244) (lf 8315212942824460) (lf 128244) (lf 128244)))) (node (node (node (lf 43324037) (lf 216361) (lf 6204151675507732) (lf 43324037)) (node (lf 7394316839) (lf 7048713514014736) (lf 7394316839) (lf 7394316839)) (node (lf 17062196767) (lf 7894516598079532) (lf 17062196767) (lf 17062196767)) (node (lf 120551) (lf 16795916888106) (lf 120551) (lf 120551))) (node (node (lf 7118946179815563) (lf 220075) (lf 12116655366180) (lf 7118946179815563)) (node (lf 16105367230114) (lf 7893139524179992) (lf 16105367230114) (lf 16105367230114)) (node (lf 14114132489) (lf 14593526638650) (lf 14114132489) (lf 14114132489)) (node (lf 28628523) (lf 6202088480577544) (lf 28628523) (lf 28628523))) (node (node (lf 28089588361) (lf 15419375140888) (lf 8319478382252080) (lf 28089588361)) (node (lf 6589012497) (lf 14592978742300) (lf 6589012497) (lf 6589012497)) (node (lf 25469513) (lf 28361955340) (lf 25469513) (lf 25469513)) (node (lf 13096848487663700) (lf 7331836686534664) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 15482395) (lf 15419384053818) (lf 15482395) (lf 15482395)) (node (lf 13081309170838) (lf 8741138678726686) (lf 13081309170838) (lf 13081309170838)) (node (lf 31765065) (lf 55394360) (lf 31765065) (lf 31765065)) (node (lf 197891) (lf 14312462645260) (lf 197891) (lf 197891)))) (node (node (node (lf 43848327) (lf 201017) (lf 16377289169956) (lf 43848327)) (node (lf 7661178405) (lf 7894100523119632) (lf 7661178405) (lf 7661178405)) (node (lf 8740698681) (lf 17065548771372) (lf 8740698681) (lf 8740698681)) (node (lf 28625477) (lf 14526162962482) (lf 28625477) (lf 28625477))) (node (node (lf 73231) (lf 216433) (lf 8389845516341284) (lf 73231)) (node (lf 6588484109) (lf 7472301445513240) (lf 6588484109) (lf 6588484109)) (node (lf 8177645701663940) (lf 8740319682144328) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248621) (lf 11428943645704) (lf 62248621) (lf 62248621))) (node (node (lf 7400970914441363) (lf 11841668929566) (lf 16380765699132) (lf 7400970914441363)) (node (lf 5478632320136138768) (lf 15421642156060) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 42515) (lf 16385202773004) (lf 42515) (lf 42515)) (node (lf 33353319) (lf 6273007517968396) (lf 33353319) (lf 33353319))) (node (node (lf 10069198377858062) (lf 15420862808142) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 10985779033828392) (lf 15415736556584) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 42571) (lf 14522669618212) (lf 42571) (lf 42571)) (node (lf 206089) (lf 21512089614) (lf 206089) (lf 206089))))) (node (node (node (node (lf 69253) (lf 211225) (lf 6908250634084366) (lf 69253)) (node (lf 30249665177) (lf 8736188997316624) (lf 30249665177) (lf 30249665177)) (node (lf 17205419664554) (lf 8740315387177000) (lf 17205419664554) (lf 17205419664554)) (node (lf 65119) (lf 15348109172774) (lf 65119) (lf 65119))) (node (node (lf 27017941639) (lf 202055) (lf 27959271480) (lf 27017941639)) (node (lf 5335924988247820296) (lf 12527360030744) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 102083) (lf 27681922094) (lf 102083) (lf 102083)) (node (lf 64869095) (lf 29985120316) (lf 64869095) (lf 64869095))) (node (node (lf 74257) (lf 217471) (lf 8597104265027626) (lf 74257)) (node (lf 16241464267940) (lf 17063668104220) (lf 16241464267940) (lf 16241464267940)) (node (lf 62229133) (lf 29972566024) (lf 62229133) (lf 62229133)) (node (lf 29153841) (lf 6204150064894984) (lf 29153841) (lf 29153841))) (node (node (lf 41758355) (lf 14591657289772) (lf 41758355) (lf 41758355)) (node (lf 49112723) (lf 7893140329486366) (lf 49112723) (lf 49112723)) (node (lf 45591) (lf 15972886433806) (lf 45591) (lf 45591)) (node (lf 17144231350488) (lf 8314800625960972) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 3412485) (lf 198949) (lf 8388193296097294) (lf 3412485)) (node (lf 10276865685341188) (lf 6414432739015696) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17062723131) (lf 7260510700989484) (lf 17062723131) (lf 17062723131)) (node (lf 51747) (lf 28364535850) (lf 51747) (lf 51747))) (node (node (lf 19667467) (lf 221525) (lf 11429460593700) (lf 19667467)) (node (lf 15966585309320) (lf 6555858496933912) (lf 15966585309320) (lf 15966585309320)) (node (lf 60658375) (lf 8741141899952182) (lf 60658375) (lf 60658375)) (node (lf 33481412265) (lf 16795926849616) (lf 33481412265) (lf 33481412265))) (node (node (lf 19499129481) (lf 15415078076432) (lf 8389846321647658) (lf 19499129481)) (node (lf 8468059663) (lf 14179318126620) (lf 8468059663) (lf 8468059663)) (node (lf 8389164252632262) (lf 14527762571272) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 41521) (lf 13074970472456) (lf 41521) (lf 41521))) (node (node (lf 21649239689) (lf 33337176110) (lf 21649239689) (lf 21649239689)) (node (lf 7664854567) (lf 8738527338591262) (lf 7664854567) (lf 7664854567)) (node (lf 126663) (lf 16246155302932) (lf 126663) (lf 126663)) (node (lf 33353279) (lf 12113434140684) (lf 33353279) (lf 33353279)))) (node (node (node (lf 51714693) (lf 207147) (lf 13076581085204) (lf 51714693)) (node (lf 5299825683971458054) (lf 8737563386861584) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062190623) (lf 7472853885685804) (lf 17062190623) (lf 17062190623)) (node (lf 124651) (lf 28366108720) (lf 124651) (lf 124651))) (node (node (lf 6047408653) (lf 209251) (lf 22027464740) (lf 6047408653)) (node (lf 88621) (lf 14176633773080) (lf 88621) (lf 88621)) (node (lf 5912387943877871624) (lf 8739493974675520) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248619) (lf 6694669693491208) (lf 62248619) (lf 62248619))) (node (node (lf 23798817417) (lf 26213891100) (lf 15966836652082) (lf 23798817417)) (node (lf 12869161) (lf 14181197181980) (lf 12869161) (lf 12869161)) (node (lf 54894281) (lf 14522663326732) (lf 54894281) (lf 54894281)) (node (lf 65399525) (lf 8599298724896776) (lf 65399525) (lf 65399525))) (node (node (lf 49100435) (lf 13770118172736) (lf 49100435) (lf 49100435)) (node (lf 16930540702870) (lf 6415398032922664) (lf 16930540702870) (lf 16930540702870)) (node (lf 56994505) (lf 28369829950) (lf 56994505) (lf 56994505)) (node (lf 201987) (lf 16786373244940) (lf 201987) (lf 201987)))) (node (node (node (lf 52240007) (lf 198973) (lf 15965240741926) (lf 52240007)) (node (lf 6587436553) (lf 7261194137665552) (lf 6587436553) (lf 6587436553)) (node (lf 17071673) (lf 17066889341998) (lf 17071673) (lf 17071673)) (node (lf 26511909) (lf 55343160) (lf 26511909) (lf 26511909))) (node (node (lf 10615537167) (lf 202101) (lf 12116923801638) (lf 10615537167)) (node (lf 14642600461) (lf 7472851201331224) (lf 14642600461) (lf 14642600461)) (node (lf 8177645701663880) (lf 17069306867784) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 122479) (lf 21510518792) (lf 122479) (lf 122479))) (node (node (lf 9716662359303172) (lf 13770109259806) (lf 16381571008572) (lf 9716662359303172)) (node (lf 25950507665) (lf 30097850396) (lf 25950507665) (lf 25950507665)) (node (lf 108179) (lf 14521858541582) (lf 108179) (lf 108179)) (node (lf 65400503) (lf 11428944694284) (lf 65400503) (lf 65400503))) (node (node (lf 25677872795) (lf 15421668114516) (lf 25677872795) (lf 25677872795)) (node (lf 95803) (lf 6767928951204904) (lf 95803) (lf 95803)) (node (lf 6237280849675981850) (lf 28362960932) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 203021) (lf 11289068849166) (lf 203021) (lf 203021))))) (node (node (node (node (lf 99973) (lf 220441) (lf 19074674702) (lf 99973)) (node (lf 15418974878872) (lf 11839088900112) (lf 15418974878872) (lf 15418974878872)) (node (lf 8740173357) (lf 12530044394540) (lf 8740173357) (lf 8740173357)) (node (lf 114335) (lf 28363487270) (lf 114335) (lf 114335))) (node (node (lf 27017945737) (lf 216393) (lf 26348652604) (lf 27017945737)) (node (lf 23800925833) (lf 17062862796824) (lf 23800925833) (lf 23800925833)) (node (lf 11406618186253316) (lf 17072526508078) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 62770887) (lf 31733897276) (lf 62770887) (lf 62770887))) (node (node (lf 6581132809) (lf 21915252752) (lf 16240641863722) (lf 6581132809)) (node (lf 6589011495) (lf 12529507520540) (lf 6589011495) (lf 6589011495)) (node (lf 31728437388) (lf 15346759126024) (lf 31728437388) (lf 31728437388)) (node (lf 56913) (lf 6696731277808648) (lf 56913) (lf 56913))) (node (node (lf 48049799) (lf 15416273438252) (lf 48049799) (lf 48049799)) (node (lf 8527424342803602) (lf 12803044301854) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6165082517612825622) (lf 14521860114452) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33355323) (lf 6696456936770572) (lf 33355323) (lf 33355323)))) (node (node (node (lf 5511685) (lf 207141) (lf 11703824700436) (lf 5511685)) (node (lf 10280714512909316) (lf 11564211523600) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740691487) (lf 12530063273004) (lf 8740691487) (lf 8740691487)) (node (lf 58947) (lf 14526160865322) (lf 58947) (lf 58947))) (node (node (lf 40704651) (lf 221527) (lf 11704337454116) (lf 40704651)) (node (lf 14376787499) (lf 8737289582694424) (lf 14376787499) (lf 14376787499)) (node (lf 60657287) (lf 8738943413551162) (lf 60657287) (lf 60657287)) (node (lf 33481396905) (lf 16798746208360) (lf 33481396905) (lf 33481396905))) (node (node (lf 21647138441) (lf 26210270224) (lf 16791205081136) (lf 21647138441)) (node (lf 14914706983) (lf 24441805852) (lf 14914706983) (lf 14914706983)) (node (lf 8389164117101710) (lf 15972884860936) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64349875) (lf 16785836371976) (lf 64349875) (lf 64349875))) (node (node (lf 11015690987656) (lf 14182432414774) (lf 11015690987656) (lf 11015690987656)) (node (lf 5588619561984085014) (lf 7472852006637598) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111193) (lf 29973626916) (lf 111193) (lf 111193)) (node (lf 33354337) (lf 8315625259687948) (lf 33354337) (lf 33354337)))) (node (node (node (lf 69127) (lf 201009) (lf 11429486808100) (lf 69127)) (node (lf 31052353159) (lf 13213483686928) (lf 31052353159) (lf 31052353159)) (node (lf 25684700831) (lf 7895478670761004) (lf 25684700831) (lf 25684700831)) (node (lf 100003) (lf 15971284734000) (lf 100003) (lf 100003))) (node (node (lf 23257750155) (lf 207209) (lf 13491047004196) (lf 23257750155)) (node (lf 14642600491) (lf 6767926803721240) (lf 14642600491) (lf 14642600491)) (node (lf 29180138181) (lf 8740318608402496) (lf 29180138181) (lf 29180138181)) (node (lf 65918635) (lf 9776435043336) (lf 65918635) (lf 65918635))) (node (node (lf 7329364009621640) (lf 24445217820) (lf 31165806648) (lf 7329364009621640)) (node (lf 8737020457) (lf 15418957791260) (lf 8737020457) (lf 8737020457)) (node (lf 28105872017) (lf 28356671500) (lf 28105872017) (lf 28105872017)) (node (lf 65399525) (lf 5991120222297100) (lf 65399525) (lf 65399525))) (node (node (lf 9996488740972556) (lf 17068653080640) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 7664849433) (lf 7893141671663656) (lf 7664849433) (lf 7664849433)) (node (lf 65389273) (lf 31193907304) (lf 65389273) (lf 65389273)) (node (lf 207763) (lf 8319473550413836) (lf 207763) (lf 207763)))) (node (node (node (lf 70153) (lf 207165) (lf 22858987562) (lf 70153)) (node (lf 14103629321) (lf 8739487532224528) (lf 14103629321) (lf 14103629321)) (node (lf 17070641) (lf 15418152481838) (lf 17070641) (lf 17070641)) (node (lf 61196965) (lf 28371355704) (lf 61196965) (lf 61196965))) (node (node (lf 4866635143709463558) (lf 211321) (lf 13078997006374) (lf 4866635143709463558)) (node (lf 14645746189) (lf 7895888303269912) (lf 14645746189) (lf 14645746189)) (node (lf 106187) (lf 8741145121177678) (lf 106187) (lf 106187)) (node (lf 33349167) (lf 16376746007560) (lf 33349167) (lf 33349167))) (node (node (lf 55915157) (lf 15419376713758) (lf 16795500060732) (lf 55915157)) (node (lf 25816289424) (lf 6415121812836382) (lf 25816289424) (lf 25816289424)) (node (lf 6128983214411523140) (lf 14522663851022) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 127609) (lf 13490529011724) (lf 127609) (lf 127609))) (node (node (lf 7824008820896918) (lf 17072526508067) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8202769947) (lf 7049678807921704) (lf 8202769947) (lf 8202769947)) (node (lf 108235) (lf 14525353983012) (lf 108235) (lf 108235)) (node (lf 197903) (lf 8385169639098382) (lf 197903) (lf 197903))))) (node (node (node (node (lf 99975) (lf 217373) (lf 14312731080718) (lf 99975)) (node (lf 20003) (lf 13763241588752) (lf 20003) (lf 20003)) (node (lf 11122667829090332) (lf 14179318127660) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 30257295568) (lf 16246160021542) (lf 30257295568) (lf 30257295568))) (node (node (lf 7047339141565572) (lf 210255) (lf 31985818684) (lf 7047339141565572)) (node (lf 31319216805) (lf 10878090492952) (lf 31319216805) (lf 31319216805)) (node (lf 60134085) (lf 7894105623393334) (lf 60134085) (lf 60134085)) (node (lf 8671741968485542) (lf 16247776925758) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10876099081) (lf 26210229264) (lf 15965762910250) (lf 10876099081)) (node (lf 8468586023) (lf 14591099686940) (lf 8468586023) (lf 8468586023)) (node (lf 10622897679) (lf 15348101308424) (lf 10622897679) (lf 10622897679)) (node (lf 28627537) (lf 12112896221192) (lf 28627537) (lf 28627537))) (node (node (lf 7656974857) (lf 26217610284) (lf 7656974857) (lf 7656974857)) (node (lf 64309909) (lf 17063668112414) (lf 64309909) (lf 64309909)) (node (lf 126681) (lf 14523470733332) (lf 126681) (lf 126681)) (node (lf 65922747) (lf 6696731814679564) (lf 65922747) (lf 65922747)))) (node (node (node (lf 18098693) (lf 202023) (lf 15964432289812) (lf 18098693)) (node (lf 45435525) (lf 11564232495120) (lf 45435525) (lf 45435525)) (node (lf 8471211551) (lf 12804941181996) (lf 8471211551) (lf 8471211551)) (node (lf 120549) (lf 16246161070122) (lf 120549) (lf 120549))) (node (node (lf 44899979) (lf 207763) (lf 8174478674646052) (lf 44899979)) (node (lf 5372024290913567754) (lf 6767239608948760) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 9816541705) (lf 13768892911674) (lf 9816541705) (lf 9816541705)) (node (lf 8741766846058664) (lf 11013942417416) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 28093784719) (lf 13425302336536) (lf 15966568216624) (lf 28093784719)) (node (lf 5444222897855681550) (lf 30089960476) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 10892382737) (lf 14518905216012) (lf 10892382737) (lf 10892382737)) (node (lf 125557) (lf 15961199507464) (lf 125557) (lf 125557))) (node (node (lf 14864921995400) (lf 13770116599866) (lf 14864921995400) (lf 14864921995400)) (node (lf 33201942195) (lf 14177451678750) (lf 33201942195) (lf 33201942195)) (node (lf 23374361) (lf 29975199786) (lf 23374361) (lf 23374361)) (node (lf 62049) (lf 15961736376332) (lf 62049) (lf 62049)))) (node (node (node (lf 10231303) (lf 202035) (lf 22053681188) (lf 10231303)) (node (lf 8104935117636742) (lf 19360406544) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25819968670) (lf 8740315924047916) (lf 25819968670) (lf 25819968670)) (node (lf 30724709) (lf 16383601597488) (lf 30724709) (lf 30724709))) (node (node (lf 38083205) (lf 203117) (lf 16377276037156) (lf 38083205)) (node (lf 8199099917) (lf 7049676660438040) (lf 8199099917) (lf 8199099917)) (node (lf 29178038921) (lf 17068233125952) (lf 29178038921) (lf 29178038921)) (node (lf 28625453) (lf 5991532002289672) (lf 28625453) (lf 28625453))) (node (node (lf 4938833749578622995) (lf 30115938332) (lf 15968447265848) (lf 4938833749578622995)) (node (lf 12868113) (lf 17069305270300) (lf 12868113) (lf 12868113)) (node (lf 59089553) (lf 15971275296780) (lf 59089553) (lf 59089553)) (node (lf 126583) (lf 11015017211916) (lf 126583) (lf 126583))) (node (node (lf 9998691925764108) (lf 17069324955720) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 16257413673) (lf 12804386479144) (lf 16257413673) (lf 16257413673)) (node (lf 65385113) (lf 32002359406) (lf 65385113) (lf 65385113)) (node (lf 211867) (lf 11015017736206) (lf 211867) (lf 211867)))) (node (node (node (lf 9808650761) (lf 215361) (lf 16240655521834) (lf 9808650761)) (node (lf 7661177353) (lf 7895887229528080) (lf 7661177353) (lf 7661177353)) (node (lf 25953919136) (lf 15418957791278) (lf 25953919136) (lf 25953919136)) (node (lf 64342725) (lf 31730751544) (lf 64342725) (lf 64342725))) (node (node (lf 27824823947) (lf 221561) (lf 16377544472614) (lf 27824823947)) (node (lf 23264578189) (lf 15413596962840) (lf 23264578189) (lf 23264578189)) (node (lf 54367883) (lf 15421650026580) (lf 54367883) (lf 54367883)) (node (lf 62772454) (lf 7329637663262728) (lf 62772454) (lf 62772454))) (node (node (lf 6565395) (lf 15415754145832) (lf 16386939738172) (lf 6565395)) (node (lf 15450533427) (lf 8737290388000798) (lf 15450533427) (lf 15450533427)) (node (lf 32940337861) (lf 14523737596942) (lf 32940337861) (lf 32940337861)) (node (lf 31779385) (lf 5851894561392652) (lf 31779385) (lf 31779385))) (node (node (lf 21650813585) (lf 30107565152) (lf 21650813585) (lf 21650813585)) (node (lf 5660817893911712794) (lf 7894516061208616) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 104091) (lf 15972892200996) (lf 104091) (lf 104091)) (node (lf 215313) (lf 11701385712654) (lf 215313) (lf 215313)))))) (node (node (node (node (node (lf 5639) (lf 199957) (lf 8385581955961870) (lf 5639)) (node (lf 30249665183) (lf 10464699887632) (lf 30249665183) (lf 30249665183)) (node (lf 33738815147) (lf 7895478133890088) (lf 33738815147) (lf 33738815147)) (node (lf 24422941) (lf 14522670142502) (lf 24422941) (lf 24422941))) (node (node (lf 4758337233296296964) (lf 204101) (lf 23932727346) (lf 4758337233296296964)) (node (lf 14105727497) (lf 17061790674960) (lf 14105727497) (lf 14105727497)) (node (lf 36419) (lf 26876612654) (lf 36419) (lf 36419)) (node (lf 29150759) (lf 29980392508) (lf 29150759) (lf 29150759))) (node (node (lf 14177456430730) (lf 211867) (lf 8174891796815914) (lf 14177456430730)) (node (lf 31856089741) (lf 12803044293660) (lf 31856089741) (lf 31856089741)) (node (lf 62235333) (lf 15343537888264) (lf 62235333) (lf 62235333)) (node (lf 29153897) (lf 11425702497288) (lf 29153897) (lf 29153897))) (node (node (lf 41759383) (lf 13770112929836) (lf 41759383) (lf 41759383)) (node (lf 49114803) (lf 6767240414255134) (lf 49114803) (lf 49114803)) (node (lf 16796195850388) (lf 14525348215822) (lf 16796195850388) (lf 16796195850388)) (node (lf 33484559065) (lf 6696319497816076) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 99987) (lf 217375) (lf 8175850111400974) (lf 99987)) (node (lf 87715) (lf 5921851526102032) (lf 87715) (lf 87715)) (node (lf 8740697655) (lf 6556823253969964) (lf 8740697655) (lf 8740697655)) (node (lf 52837) (lf 14523744937002) (lf 52837) (lf 52837))) (node (node (lf 71179) (lf 212309) (lf 5992772710976548) (lf 71179)) (node (lf 8174891678910600) (lf 10878111464472) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 20746823) (lf 13768356040758) (lf 20746823) (lf 20746823)) (node (lf 16267907625) (lf 15971293122640) (lf 16267907625) (lf 16267907625))) (node (node (lf 9575653213215756) (lf 14182422453264) (lf 8316591358901290) (lf 9575653213215756)) (node (lf 8468059687) (lf 12530044393500) (lf 8468059687) (lf 8468059687)) (node (lf 32132931271) (lf 29966235656) (lf 32132931271) (lf 32132931271)) (node (lf 53841) (lf 12250336224264) (lf 53841) (lf 53841))) (node (node (lf 9857679021583368) (lf 30107549742) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 64047252) (lf 12528184224798) (lf 64047252) (lf 64047252)) (node (lf 114375) (lf 14526155098132) (lf 114375) (lf 114375)) (node (lf 128236) (lf 8385581687526412) (lf 128236) (lf 128236)))) (node (node (node (lf 51712645) (lf 197931) (lf 11702191019028) (lf 51712645)) (node (lf 5298136284355380230) (lf 7259819748120592) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8470158879) (lf 8738941534502956) (lf 8470158879) (lf 8470158879)) (node (lf 124647) (lf 14523746509872) (lf 124647) (lf 124647))) (node (node (lf 72205) (lf 221537) (lf 7330466055086116) (lf 72205)) (node (lf 16103487915146) (lf 8737564460603416) (lf 16103487915146) (lf 16103487915146)) (node (lf 5912387943877872708) (lf 8741142436823098) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29152811) (lf 6272457225279496) (lf 29152811) (lf 29152811))) (node (node (lf 23798817421) (lf 17068642594840) (lf 8389847126954032) (lf 23798817421)) (node (lf 12869165) (lf 17066889341980) (lf 12869165) (lf 12869165)) (node (lf 13040390673) (lf 29972568076) (lf 13040390673) (lf 13040390673)) (node (lf 25579782195284) (lf 8177086256685064) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 41760403) (lf 17068651507770) (lf 41760403) (lf 41760403)) (node (lf 16930540709030) (lf 15414402269214) (lf 16930540709030) (lf 16930540709030)) (node (lf 23368217) (lf 58540088) (lf 23368217) (lf 23368217)) (node (lf 199555) (lf 15961736378380) (lf 199555) (lf 199555)))) (node (node (node (lf 52236935) (lf 205113) (lf 11704633152550) (lf 52236935)) (node (lf 5513169417) (lf 8738525459543056) (lf 5513169417) (lf 5513169417)) (node (lf 8740698673) (lf 12806265531438) (lf 8740698673) (lf 8740698673)) (node (lf 28625445) (lf 14527773581362) (lf 28625445) (lf 28625445))) (node (node (lf 6316368399) (lf 218023) (lf 8390120394250276) (lf 6316368399)) (node (lf 14642600485) (lf 8738938850148376) (lf 14642600485) (lf 14642600485)) (node (lf 7614145052117128) (lf 14595405686856) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 121573) (lf 11703821554696) (lf 121573) (lf 121573))) (node (node (lf 76309) (lf 11840973985822) (lf 14319978842172) (lf 76309)) (node (lf 25950509737) (lf 17070915889180) (lf 25950509737) (lf 25950509737)) (node (lf 109267) (lf 14519711049742) (lf 109267) (lf 109267)) (node (lf 33353271) (lf 10189288777740) (lf 33353271) (lf 33353271))) (node (node (lf 10069198377856014) (lf 17070130262094) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 10985779033828376) (lf 17065010289704) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 42523) (lf 15347303339044) (lf 42523) (lf 42523)) (node (lf 208137) (lf 21512091662) (lf 208137) (lf 208137))))) (node (node (node (node (lf 71301) (lf 213273) (lf 8315625528123406) (lf 71301)) (node (lf 30249665169) (lf 10464720859152) (lf 30249665169) (lf 30249665169)) (node (lf 17205419664538) (lf 8741140020903976) (lf 17205419664538) (lf 17205419664538)) (node (lf 48671) (lf 14523743888422) (lf 48671) (lf 48671))) (node (node (lf 27022135943) (lf 211273) (lf 31180509240) (lf 27022135943)) (node (lf 23800925861) (lf 12802238986264) (lf 23800925861) (lf 23800925861)) (node (lf 104131) (lf 15421642156078) (lf 104131) (lf 104131)) (node (lf 61198023) (lf 31193878588) (lf 61198023) (lf 61198023))) (node (node (lf 2285640201) (lf 219519) (lf 22832771114) (lf 2285640201)) (node (lf 16241464267916) (lf 21239446556) (lf 16241464267916) (lf 16241464267916)) (node (lf 31730013380) (lf 14521856968712) (lf 31730013380) (lf 31730013380)) (node (lf 56937) (lf 6274518809596936) (lf 56937) (lf 56937))) (node (node (lf 48049811) (lf 14594746656812) (lf 48049811) (lf 48049811)) (node (lf 63796915) (lf 8737565265909790) (lf 63796915) (lf 63796915)) (node (lf 60999) (lf 16383592684558) (lf 60999) (lf 60999)) (node (lf 33484820696) (lf 8385169370662924) (lf 33484820696) (lf 33484820696)))) (node (node (node (lf 5509637) (lf 199973) (lf 8319473818849294) (lf 5509637)) (node (lf 10280714513697314) (lf 6555170228419600) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8740695599) (lf 7471616935095340) (lf 8740695599) (lf 8740695599)) (node (lf 54887) (lf 29975148586) (lf 54887) (lf 54887))) (node (node (lf 11279883) (lf 210263) (lf 8174203796737060) (lf 11279883)) (node (lf 87595) (lf 6766964731039768) (lf 87595) (lf 87595)) (node (lf 52792967) (lf 15417623494710) (lf 52792967) (lf 52792967)) (node (lf 31333388969) (lf 16248990390376) (lf 31333388969) (lf 31333388969))) (node (node (lf 21647138445) (lf 15419373043728) (lf 8390121199556650) (lf 21647138445)) (node (lf 14914706987) (lf 15416273426460) (lf 14914706987) (lf 14914706987)) (node (lf 7825252091006094) (lf 14311929716744) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12955422593949744) (lf 14311925772296) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 21649238665) (lf 42794030) (lf 21649238665) (lf 21649238665)) (node (lf 8470687271) (lf 12803062133790) (lf 8470687271) (lf 8470687271)) (node (lf 102039) (lf 16383594257428) (lf 102039) (lf 102039)) (node (lf 33349183) (lf 6697144131543052) (lf 33349183) (lf 33349183)))) (node (node (node (lf 43330181) (lf 208171) (lf 13076581087252) (lf 43330181)) (node (lf 5299825684776764422) (lf 11839110404112) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25954186935) (lf 7895066353897516) (lf 25954186935) (lf 25954186935)) (node (lf 120515) (lf 29976721456) (lf 120515) (lf 120515))) (node (node (lf 4829408839209325572) (lf 199017) (lf 15964957601828) (lf 4829408839209325572)) (node (lf 6588487205) (lf 15413589072920) (lf 6588487205) (lf 6588487205)) (node (lf 31325523653) (lf 13769698218048) (lf 31325523653) (lf 31325523653)) (node (lf 65920747) (lf 7327988395808776) (lf 65920747) (lf 65920747))) (node (node (lf 28093784713) (lf 22591328284) (lf 16241715607602) (lf 28093784713)) (node (lf 8737021457) (lf 15418152481820) (lf 8737021457) (lf 8737021457)) (node (lf 59089615) (lf 14523468636172) (lf 59089615) (lf 59089615)) (node (lf 65399509) (lf 8389841758244872) (lf 65399509) (lf 65399509))) (node (node (lf 49100427) (lf 14182435036224) (lf 49100427) (lf 49100427)) (node (lf 8739122729) (lf 6556135522326568) (lf 8739122729) (lf 8739122729)) (node (lf 65385173) (lf 29980442686) (lf 65385173) (lf 65385173)) (node (lf 203659) (lf 6909212438330380) (lf 203659) (lf 203659)))) (node (node (node (lf 43855495) (lf 199997) (lf 12117486886954) (lf 43855495)) (node (lf 14105727527) (lf 7894512839983120) (lf 14105727527) (lf 14105727527)) (node (lf 17071665) (lf 24460684334) (lf 17071665) (lf 17071665)) (node (lf 62247653) (lf 58488888) (lf 62247653) (lf 62247653))) (node (node (lf 4865508142411944966) (lf 205173) (lf 8174891259944998) (lf 4865508142411944966)) (node (lf 8199096845) (lf 8739488605966360) (lf 8199096845) (lf 8199096845)) (node (lf 8177645701662856) (lf 7895895551027278) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33349227) (lf 14315161690120) (lf 33349227) (lf 33349227))) (node (node (lf 40184467) (lf 14182426123294) (lf 15970863194172) (lf 40184467)) (node (lf 25816291496) (lf 33319088156) (lf 25816291496) (lf 25816291496)) (node (lf 109141) (lf 15346492262414) (lf 109141) (lf 109141)) (node (lf 64874167) (lf 11703822603276) (lf 64874167) (lf 64874167))) (node (node (lf 25677872783) (lf 17070935568468) (lf 25677872783) (lf 25677872783)) (node (lf 8471737907) (lf 8738253802859560) (lf 8471737907) (lf 8471737907)) (node (lf 114379) (lf 29973573668) (lf 114379) (lf 114379)) (node (lf 204045) (lf 7329638468569102) (lf 204045) (lf 204045))))) (node (node (node (node (lf 71303) (lf 211229) (lf 13075775778830) (lf 71303)) (node (lf 15418974878864) (lf 19339425808) (lf 15418974878864) (lf 15418974878864)) (node (lf 8740173341) (lf 12804923350060) (lf 8740173341) (lf 8740173341)) (node (lf 115297) (lf 29974100006) (lf 115297) (lf 115297))) (node (node (lf 27022140041) (lf 221513) (lf 27959271484) (lf 27022140041)) (node (lf 31319216807) (lf 20434139160) (lf 31319216807) (lf 31319216807)) (node (lf 5840189336398889988) (lf 30097850414) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62770855) (lf 31999188028) (lf 62770855) (lf 62770855))) (node (node (lf 10876100105) (lf 13421542128656) (lf 13079533877290) (lf 10876100105)) (node (lf 8468586027) (lf 12804386476060) (lf 8468586027) (lf 8468586027)) (node (lf 31730010252) (lf 14522662278152) (lf 31730010252) (lf 31730010252)) (node (lf 56881) (lf 7330049980126216) (lf 56881) (lf 56881))) (node (node (lf 6414433838244998) (lf 15419380383788) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 47008405) (lf 13215362735134) (lf 47008405) (lf 47008405)) (node (lf 111315) (lf 15346493835284) (lf 111315) (lf 111315)) (node (lf 128755) (lf 6204150601765900) (lf 128755) (lf 128755)))) (node (node (node (lf 9705989) (lf 208165) (lf 21513662484) (lf 9705989)) (node (lf 45437605) (lf 7048438636105744) (lf 45437605) (lf 45437605)) (node (lf 17062723119) (lf 6768204365984812) (lf 17062723119) (lf 17062723119)) (node (lf 58915) (lf 14527771484202) (lf 58915) (lf 58915))) (node (node (lf 44898955) (lf 210267) (lf 11704338502692) (lf 44898955)) (node (lf 5370334616419582986) (lf 11565306236952) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8106588688450694) (lf 13219137093690) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 17073763371208) (lf 16386966215788) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 23794622089) (lf 13421544225816) (lf 13080339183664) (lf 23794622089)) (node (lf 14910508559) (lf 24979725340) (lf 14910508559) (lf 14910508559)) (node (lf 107089) (lf 16246152157192) (lf 107089) (lf 107089)) (node (lf 64874163) (lf 13074970474504) (lf 64874163) (lf 64874163))) (node (node (lf 14864921996436) (lf 15419383005238) (lf 14864921996436) (lf 14864921996436)) (node (lf 5588619561848556566) (lf 8739489411272734) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 25473621) (lf 28363538470) (lf 25473621) (lf 25473621)) (node (lf 65121) (lf 8597100238495756) (lf 65121) (lf 65121)))) (node (node (node (lf 3936775) (lf 207153) (lf 11704364717092) (lf 3936775)) (node (lf 12529537205382) (lf 13763241597968) (lf 12529537205382) (lf 12529537205382)) (node (lf 13219823971486) (lf 8739903607184428) (lf 13219823971486) (lf 13219823971486)) (node (lf 8530729332999330) (lf 15972895346736) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 38083211) (lf 209257) (lf 14315683870756) (lf 38083211)) (node (lf 8199099941) (lf 8738251655375896) (lf 8199099941) (lf 8199099941)) (node (lf 31327621829) (lf 14594331945024) (lf 31327621829) (lf 31327621829)) (node (lf 61707947) (lf 7328125834763272) (lf 61707947) (lf 61707947))) (node (node (lf 7330463521249416) (lf 26221245468) (lf 31703726136) (lf 7330463521249416)) (node (lf 6588486161) (lf 17068231524380) (lf 6588486161) (lf 6588486161)) (node (lf 30253883025) (lf 29967284236) (lf 30253883025) (lf 30253883025)) (node (lf 65399509) (lf 6202226456402956) (lf 65399509) (lf 65399509))) (node (node (lf 9998687764228108) (lf 25812597824) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 16255315497) (lf 8737566608087080) (lf 16255315497) (lf 16255315497)) (node (lf 59093657) (lf 31197053032) (lf 59093657) (lf 59093657)) (node (lf 209815) (lf 8389842295115788) (lf 209815) (lf 209815)))) (node (node (node (lf 3359904263) (lf 209815) (lf 13491876431914) (lf 3359904263)) (node (lf 7663276581) (lf 13763255767056) (lf 7663276581) (lf 7663276581)) (node (lf 17068593) (lf 17067426214958) (lf 17068593) (lf 17068593)) (node (lf 64346853) (lf 28374507576) (lf 64346853) (lf 64346853))) (node (node (lf 21378702987) (lf 213369) (lf 14315952306214) (lf 21378702987)) (node (lf 23801976485) (lf 8740313239693336) (lf 23801976485) (lf 23801976485)) (node (lf 120523) (lf 15420844720206) (lf 120523) (lf 120523)) (node (lf 29138479) (lf 5992631513925640) (lf 29138479) (lf 29138479))) (node (node (lf 55913093) (lf 17068644167710) (lf 16248963387452) (lf 55913093)) (node (lf 13217941246096) (lf 6555859302240286) (lf 13217941246096) (lf 13217941246096)) (node (lf 6128138514200037396) (lf 15347297571854) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31780469) (lf 15964430192652) (lf 31780469) (lf 31780469))) (node (node (lf 7824008820896910) (lf 17072537792608) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 16524801579) (lf 8738528680768552) (lf 16524801579) (lf 16524801579)) (node (lf 128723) (lf 15349987703844) (lf 128723) (lf 128723)) (node (lf 206095) (lf 11426507803662) (lf 206095) (lf 206095))))) (node (node (node (node (lf 75403) (lf 220445) (lf 15962004813838) (lf 75403)) (node (lf 22051) (lf 14175560022032) (lf 22051) (lf 22051)) (node (lf 21723960603692) (lf 14591636560940) (lf 21723960603692) (lf 21723960603692)) (node (lf 15491735330976) (lf 16383598976038) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 7048438653193348) (lf 215375) (lf 32791128124) (lf 7048438653193348)) (node (lf 31317117577) (lf 6555171302161432) (lf 31317117577) (lf 31317117577)) (node (lf 52791941) (lf 8738530559816758) (lf 52791941) (lf 52791941)) (node (lf 119401) (lf 16383605267518) (lf 119401) (lf 119401))) (node (node (lf 10884489741) (lf 13425300239376) (lf 16240641865770) (lf 10884489741)) (node (lf 6589009423) (lf 15415736553500) (lf 6589009423) (lf 6589009423)) (node (lf 6020121941324106766) (lf 14523736024072) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 28627505) (lf 12112897269768) (lf 28627505) (lf 28627505))) (node (node (lf 9855475836790792) (lf 24445217838) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 46745748) (lf 21239454750) (lf 46745748) (lf 46745748)) (node (lf 111255) (lf 14523739169812) (lf 111255) (lf 111255)) (node (lf 65918651) (lf 6907838048785420) (lf 65918651) (lf 65918651)))) (node (node (node (lf 18106885) (lf 204071) (lf 16239310198804) (lf 18106885)) (node (lf 60119717) (lf 11839089432592) (lf 60119717) (lf 60119717)) (node (lf 17062196791) (lf 7050091661656108) (lf 17062196791) (lf 17062196791)) (node (lf 124645) (lf 16247771682858) (lf 124645) (lf 124645))) (node (node (lf 53288587) (lf 211297) (lf 8315216164049956) (lf 53288587)) (node (lf 5372024291182003210) (lf 7048714587756568) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14112034313) (lf 14181209775162) (lf 14112034313) (lf 14112034313)) (node (lf 17073763356840) (lf 5779876012365832) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 28097979023) (lf 13426107645976) (lf 16241447172144) (lf 28097979023)) (node (lf 5444222897855679502) (lf 33317477404) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 25469519) (lf 15343538936844) (lf 25469519) (lf 25469519)) (node (lf 16271074901) (lf 16236078462984) (lf 16271074901) (lf 16271074901))) (node (node (lf 79387) (lf 14182433463354) (lf 79387) (lf 79387)) (node (lf 24608853655) (lf 7895889108576286) (lf 24608853655) (lf 24608853655)) (node (lf 25473609) (lf 28366159920) (lf 25473609) (lf 25473609)) (node (lf 62017) (lf 16786373242892) (lf 62017) (lf 62017)))) (node (node (node (lf 18632199) (lf 210231) (lf 14315704852516) (lf 18632199)) (node (lf 15829951136902) (lf 6556819495873552) (lf 15829951136902) (lf 15829951136902)) (node (lf 25819966622) (lf 14591647590444) (lf 25819966622) (lf 25819966622)) (node (lf 27576901) (lf 28366630962) (lf 27576901) (lf 27576901))) (node (node (lf 45425293) (lf 204141) (lf 8316590553594916) (lf 45425293)) (node (lf 14645746219) (lf 7471889128649752) (lf 14645746219) (lf 14645746219)) (node (lf 31325522569) (lf 7473269960645704) (lf 31325522569) (lf 31325522569)) (node (lf 25028547102764) (lf 7328538151626760) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 40708755) (lf 33337176092) (lf 14319173532732) (lf 40708755)) (node (lf 8737018385) (lf 26876612636) (lf 8737018385) (lf 8737018385)) (node (lf 30253879953) (lf 15972885909516) (lf 30253879953) (lf 30253879953)) (node (lf 33354359) (lf 5850795049756684) (lf 33354359) (lf 33354359))) (node (node (lf 81439) (lf 26894728264) (lf 81439) (lf 81439)) (node (lf 16257413657) (lf 13216704912424) (lf 16257413657) (lf 16257413657)) (node (lf 48733) (lf 32804520052) (lf 48733) (lf 48733)) (node (lf 198921) (lf 5991532807596046) (lf 198921) (lf 198921)))) (node (node (node (lf 9808654857) (lf 222127) (lf 16378094476330) (lf 9808654857)) (node (lf 14107824677) (lf 8740312165951504) (lf 14107824677) (lf 14107824677)) (node (lf 50691248) (lf 17068231524398) (lf 50691248) (lf 50691248)) (node (lf 64342693) (lf 31999188024) (lf 64342693) (lf 64342693))) (node (node (lf 27824823943) (lf 199555) (lf 12117460672554) (lf 27824823943)) (node (lf 31855040165) (lf 17062864416792) (lf 31855040165) (lf 31855040165)) (node (lf 62235339) (lf 17070917480532) (lf 62235339) (lf 62235339)) (node (lf 32139496654) (lf 8174062599686152) (lf 32139496654) (lf 32139496654))) (node (node (lf 8139287) (lf 17068646789160) (lf 16799258171452) (lf 8139287)) (node (lf 10770410849977362) (lf 11566111543326) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32939281045) (lf 28357193742) (lf 32939281045) (lf 32939281045)) (node (lf 16271069753) (lf 5992632050796556) (lf 16271069753) (lf 16271069753))) (node (node (lf 25946308249) (lf 30115953760) (lf 25946308249) (lf 25946308249)) (node (lf 25684698795) (lf 8738940997632040) (lf 25684698795) (lf 25684698795)) (node (lf 128667) (lf 16246159497252) (lf 128667) (lf 128667)) (node (lf 216337) (lf 6907838317220878) (lf 216337) (lf 216337)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a563c38f39e5e0f89e862329e121d790167a68cfe10ea3e276f844619387e24379d9e0258482130853a1cc9e8e7948d0a0ad84928e3e3fe1bf50df0e9815616e883a3e4c56e31ae41243643e3437a38e4059e9a4379e767a483e278b85be3628cfe784843a8f89dbe8f39e5e1118482130853a1cc9e8e7948d0a0ad875a1f986fe42d90ba3e58f9e41d9096124a3c215e43e34059e9a4378cfe784843a8f89dbe8f39e5e111a38e12084c214e87327a39e520ad875a0f8814e05e816e76b9d9e02e806a27790763e58f9242d801631a87050f8ddbe79482b6342843a6969a6216385863278dae36987da2029e961bf90b63e5907612489de19b80aa76b80520b28b5e0f88a5a085638f02580a628b50df79d90167a68cfe784843a8f89dbe8f39e5e1119a5a69890de8e39e2e16e9d9e025848214e87327a39e5234282b61d687e61bf90b63e59076130a3a290090167a6a3ce1118cfe16e9d9e0259e5e120853a7a38f024059e9a784843a8f89dbe797873279482b61d687e61bf87ca42c91fe43150df8f390167a6a39a1119a5a69890de78ba38f366858a1638f42202a38d437e3ba784a3ce8fd9dae1949831405de128f89dbe8f3844640590de7a3853a33aa3c61209e8a0158ae690351a79048fd1437de5e3bf8cba8f89dbe1398d0a4378d5225ca4163a391de3e8910e4768f9e438a4067948e7a8f89dbe4699e8a242807a24c51a78f3a3e276f844638d9e924698e7339c8f49905cade2b99e8a46dc9160298d0225150df8f39e5e3bf8cba1d79e869019e528f89dbe11191a23e590de46d91d63a38e862b98c663989e8a79d91a67a48dbe17a85be3839d9e78b9e9605b87fe38151a779d87522869d9e0e9a39a21088461f685ba1ca9e2e00f8d9a1645017784a3e276f9e5e90584c214e9e8e32e8efe34290162b78ae67a289160298d02251897235491a63e890ce8e687c9405de12905853a7a3a3ce7978efe32e84c210e90163e3907227780ba76ba41a4328f964758e8d906de5e1f288c68fde3f6777501732e91d23a34fab3ea9015905e3e276fa3ce8f19e8a2b9807a903641347f908d903ccd22429e5e3bea40b3a391de3e8910e24c640710ea3e276fa3ce79782b6399875a1c190b23e391d2901a3c67a28cd22b98efa3a264078f39e5e1d6843a399a3e276f82b61c190b63e5907642c8f8e43184c214e9e8e3bf89de1f280ba900ddde2319dae8fdc2761b963e38f38446027a3e27a48cf6120853a1cb873a7a39e527a68cba8fd63ff41da3fb48090b58f8c09e8f39e5e111a3e2767872e1ce9e767949e9a1108e66331a3f61208c7631e8cea7a38efe3a191d23e3907242ca3f2784a3fa1c087da1f99e2e05b85918fec75212c63f311084e61d6a3f18fdce66110a3f679763e38f39e5e1cb873a7949e9a1108e66331a3e28f1a3f7130851e14e9e127a3875a3bf8e864748f8e41c90b28fcc9de8fbc0121c163e3063a3e18fac4b68f9c02e16363e336d8a2d8f7ce8e476a3db3e791ba36f63d70f784218f3c60a7a49e761819d9e17b9e2e0558d8a166a3ce76fa3d679487327a68cc676f806a0e98156362859a36f81a64708fe345e8fe18f5c06a0e9815610f87e615ea3d34238f8e3f481a58f3cd8a10f872e1ce9e5e7949e9a1f98cc6399857a42390963e38f9e43691d242e883e3a187a61c063cb3f6910b47991098f1c4460298d0212063c31939e860559d9e181815e76b82628efc6e68eec8f677763b747990618eccdae0618591464cf9e4648c718ebddae7a5817a8eacda616363a72e58c3d8e8c43e02e8652125639f3fc95574839041084cd1635b420f083802e08447bf1ee87a61ef955556ac7ae1f095a98e6de762399e5d8e5c0b234284958e4c5561518cea35b638f0618c0179acf023bd9e6905fcb322cb817605f8c018e2c17a36685955dbc5a21f9982d360cd825bc8d465db512b47391298e1de12791862a78b4d833528d425be4d7f3608c7635f63833088ace2e58b658dfcc228decbaa31063773088a9e27a8a5d26dc16e17c81c5267c9b62678b658dccda637f636f1ff872a32685958dacc9a162636736a858d368cda237d4f3f3cf8f3a32b636323887c5277cd0a12649d32778b3627455430739541368cda23678c0127dc9f63008d9e29a635f2ed8371550d53a07595418d6cbb60dd6357481914d8d4cc0e2bb83ae8d3d15247c90358d2cc0a0eb8c328d1d03248191818d0cba63088aa630e633f309895627a8a9a297633b3088ab230e63377759dca1d69dd1781de0678e84e67924e073698595380ce063228e018ccc34e8cbd0424839019206cbba0dd437b414918a487436b0de8b3e0da48172068bfe205632b1b68482007858d8c9cdc23738cad20ae3265a7882a597632720b883661c631f30783828c74dd33718dd232b63230e583e98c7c8628c64bbf3888e168bb4b132b18b122ef8af18c6c3060f163177a59e923869e458c4c16a05c8c018c3c43e19787e215c630b10d8461) (ReplayFast.packedGroup 6 0x1d69e521ff87528f8844600fa36a1ca50b38f8919a0f89e4642c816e05e9d9e0ab9dae088863e51f50b31919e868f8919a0f89e4611185861638da67a5864260c889e60a46478f89e5e05884c20f89e4611190b23e390721919e1210e863a1d784921238d0e02ea3ad191e44205b817a191644305885267a3a3e20f89e461118e3e90fe3c27a44647767a3e246683e21919e45908c22251f46470ab9dae088864651f50b342990b2466816213083e2791816e05e9d9e76b8646906c2221b250b343683e290690b2369a31542ce3e242c641b8f88446366859246687da20f9e758f8c46e05863df10e875a1c0638f41c91fe42986c9697d1e643851bf0f79ddd466c59a0f89e461119e7617485a21759d9e78b9e9205ba3c142cc446163502b36a8c013edcae62869e8924cc90a3348ae624c4fa32e68b09281ca0630041630f89e4611181621668fa2120809676785d279d4fa305883e27918cf67a485d679d4c5b47f90b12b8cfb640a41630589e5d1facbf6289416379d919a7a683e279188e20589d9e2b88fa23148c5a3349e8a8f185fe78ba42205585764238f8e43691be76f872e1fa51bf7679e760e98845036c0da2d94fa32b8816276783e27919e7623887ea46fa38e17f872e78b9dbe05583a601a88464398fa23f781a546fc16276783e27919e76238919a7a680a60279e8a76f83a62b988464388f9e47691b33be8e8d1fad19a79487ea8e3809e1d147eb1108ae20f89e4679d88e217f9e2e90887e93eec0e22d94ae30f89e4679d88e24669e9a7a48ae211f8cc60589d9e46c9e521cb9dbe0e9884643890e63e78fa247691be36f8c663ee51b34669e9a7a48cc63999a5e46e8f9e47691b1697d19a7a69e9233183e27918dbe3618e3e8c59e8e3458df9695cd1635d51b33be8e853eece8638fa3163ba9e8e3eccd1635c4c6b47191dd2b8c1621fbe3c628b41630f89e4679d88e2025a38e17e9e2e908843e0589dbe1cb9e521fac7e68f8824b31a883d058de76025a38e184919a7a69e9233185fa78b8d8a10fa4220639a5e695a3de2b881be36f91b23e3908e8f885761f887ea1fb81620579e862f69dae777916e45c83de3ee8fb23fc904609283ca51563df025a38e184847e17e9e2e4669e9a7a48cc636283e27918e3e8c59e8e3458d723baa3dd8e3c3e279184461208cea33d9e8e38f9e91466de768e383e290685fe466643b03584b590dd20242a6433784a42f12b84b200b8c8a165642b12ca4273489e8d906e38e33f83e27918446120873a1cc801e0259dbe7979e5276783a62388442909883a4368f8e90690b2784875a405642711187da161638f33f83e2791844678b843e908a38e120873a1cc809676f9e5e7949e7676788e21f990dd8e3c3e24669e2e79da4261f9a38d909c6127679e769089e2e10f83e2791873a76f9e5e23890dd908de2e0f89e468e1863290880d676b642378b83e279184468e1863612d8d2e7a5641f47f9071466de923919e4541ecf9e41e4faf31c8fae466641736285718f8c59a0f8a3e2791640f2478c01902ccae01484aa32b80523b8a4070ca87998f8e3e215c9d9e36286127a463e305585a615b63cf41d884348090910f8e3ce11183e2147a3ea78b88427a1a40a120801a12b8772794a3e21f99e758f8e3ce0f8a3ea78b851e2109e86111a40a120801a12d8d2e7a58d8e12b8772794809676781561d4a41e8f89dbe40590ba79d8f9e16e909615e48430f8a41e9018841902e3e276f8cfe7a6a3ce0f8851e8f18cea274a4167979e8e3bf8cb231da3ea78ba41e7a2807a242844612c84b602a80d676b815e903a3fe7a1877279482b639980163a2a40a3e2640f1d4a3e276f8cfe7a6a3ce0f8851e8f18cea274a4167979e8e3bf8cb290788427a1877290363eb1478446906848231d8c7a8fa641f147a3ce111843e1109e2e794a41a1208c7631e84b21c38589906c01a00784b6322858d901c51e8f384461f6a3fe78b858a1618c7a00784818ffc7e279d48438f8a3ce0f8851e8f19e8a8ff9e9a797844621080961208cea7a38efe901640f7948e664058e8a42ca40b47f91d1901ddbe2b98cd201e890a9024f933e4883d210dd9e8f89dbe8f383e2147a3c67a2a3fe7a68ae63349e5e79d88ca28b83a633d88424388f9e4768e8e3ba8efe7a3a4033488d718ffc3e2147a3e276fa3ce797844633f848200780961cc9d9e7949e760e982b61f7875623286fe42c8f8e436883a17a85ba7a49e2e8f0cd9a16343e30f89e75405c2b61bf49df193a40278b43e30f89e864059e9a27787de8e3c73279449df8f39e120f8a3c278ba3e276fa3fe76783a69019e128f39e5e0f89e861d790167a68cfe10ea3e276f8446007817a1209dae130853a1cc80ba7a39e5227782b68e364071119e86900858e3669e9217a9649900c66a199a3ad8ffde128f39e5e0f89e861d790167a68cfe10ea3e276f8446025816e12084c214e87327a39e5234282b61bf90b63e59076124866a1638da6)) (q (ReplayFast.packedGroup 6 0x23287e23e450e746c9e2e1669e5e0589dfa132a3ae4399dae8f5c0ba19484368f584963138c5e117a45291a63d710d907241d91fe480905a424845e314a4698ebc16277e84ca16684367a1875e79da45647f905a3e7c45e1168cce3e79e91439e3ba8f59ddd3e5d1c64394e630b084520589dfa1ca8e6239a9e9a335a3ae3e5477f10d8cc23c0845e1f2905e48090c9001d1b278b859a797816277e843631e8c8a361877e767860e7a49e76333800678484ca117905a41791fe480907242390ca0929e86905875291a9dae098a47a23186ce1f28eea3c08d727a3647b91e88aa1089ddd91eddde0f788b991ac15e1948575905c59a46c9e2e0019e12797816277e84ca10d877e767860e7a48cce79d845e41691fe41c908e0929e8691e86ce7778d86905865276b83de22f64170589dfa10d8576905815e1f6a4693f5c6563f5647b0589dfa10d9e5e79d8cce132845e41691fe41c908e0929e86777828e23d86e93f5cd0e3f564738e6883d092c75e1274007797816277e877e7679e761839e923338d8632291b278b859a10da47211a845e00184c291d9e8623287e20926477114877212c647379d8d86166816277e843641691fe423a47215e87da918647341891e64389e5e79d8c8a16684520579dae03584be1dc9e86232a46f1f8883d918cd860589dfa10d857a1f8a46e7a1477f36191b278b859a0589dfa10d806e055a4627a48d9279d9e961df905a47f908e15e857646687da1959e86784a46f1dc9e891dfc59a797816277e843611a845a33084ca7a3877e7846463166a4618f5c2768f564630589dfa333806e10d846a41891e646ea46191addae0f788ad918c16277e8cce3618dbd917ceda2ec8d6a3c651b346ca36f17c9d9e79d9dbe0e9859a17d9e920589dfa10d8cce01b9e7611a906247990e28e6884546cc16277e843616685f67a48cce17c9d9e01b9e7611aa45e41891e646e84521cd9e9a91891b1477c4521dc872a8db8c8e00b84bd46cc2c20589dfa10d8cce01b9e5e11a906647191de0bc8ade46c646710d84ca19a8491918c16277e8cce0078dbe3618595917c16277e8436333806e797846a41891e643887da1ff9e86232883d916c17a163645741c908e12751bf46f8201914e412416511345e9111913c16277e85de79d644b9079059911ca0a30064433428d518f8c5de16b85e27679e2e7a4816e366a3e1127c64e1f8857215b8c5e003849d8ffcd8a36f63e317c85918ebd06647191de3a1630f2428ae624b5e8b1148c8a32684be00c872960fde967a1919b363a30d42dc3a63c850b300b803e12f8c8e1ca4f9f0589dfa01f806e7a28a1a7674f9710d8cd61174f2305482220674f1341891e6438883d267c1560589dfa7a18436267a3fe15b499f4258f9e42e899e78490923e59076416816277e806e7a1816277e84363c4a30a31384921d79e5d3c4c16277e84ca797499f416816277e806e7a18f127a38f22794877f348844a0589dfa10d9a5a698846a1168cb23358cda1309e9a7a28d7235d8f0a267877e03784b93c8d05a0589dfa01b84361fc846a31587021d59e5d3c4d05a0589dfa01b8cc28c284fe797464703884b9092c24a15e43e33c48b3a3c8416319183e279181621498e527a34fb70e7839a0144f8f03584bd1c8c43e1f888ce437464719183e28e19e1278b843e46681621309e5e1c88f8e794875a12490763e5909242d9e761f9a3de31985713e3c3e27979e4642ca3e21c88fb619183e28e19e1278b919a05884c27919e7611c872e76f983e7a48d8a3f58f8e42990da1b2a3ae211583f05883e2155983e908cd168fbcd9237e583f7a583e238b9e453f5c43e41c908e125800e15d4e734808fd51c8c16211b9e761c881620f89e123179e5e191a38678b843e46684c279188e239c8576003848e41c8f8e431984a3d987c939cc3e27919e5e23887220589e12191a38678b843e130908e4248f8e3e590c641d87ca123800e60f9e521cc8efa7a6472311181620f8855633a9e123439e963419e5e791875a7948e72013872232b8d928dace467a44e7319183e28e19e5e3179e12111875a7949e761cca36a1f6875239c87298ebc21a0e981c6767636b0f89e46238864678b843e466824a15c583f19183e28e19e1278b843e46681621308c5e318857642490963e58f9e797907642e875a8fb848d3edc16211b8fb55dbcc9a37e4fb705386460f8a38678b843e4669e463ed87da15b908e3e390da7979e76238883d3edc3e2191a38679da36a8eb864678b919a0f89e46696976e794872e1cc9dbe7a68f563ed983e2868b0d3e2cf8a00563af76b919a0f89e4676782ae908636b1919e2e46683e279181667679e765db9e521cb9dbe0e99649191de5e0f89e4619190b32389e75191e3e246683e279184461919e8642c9e128da802e05b817a76782ae76b822251f94861929e963698d2e162889e12f636b42ca44278450b31919e868f89e5e11190b21d69e521ff85861919e8679790b2) (ReplayFast.packedGroup 6 0x8da91bb34ba3ed418ccde8cf8d6d235c5ca08888ca23586c93f5c7ce001845205ea38a381a315235e43641747cf797816277e800679187da1f39e862359e761718f122324f8f1d78d0e9194e633488f8d232de5e0589dfa0019e4613b8f9d1f3c7da1ff9e5e0589dfa79d80067919e2e16788e213ba3ad001c16277e87ce767806e696843600187da913845a41891e6438a47279d40071149e7679a9a5a3e7905a47f907246e9e2e0589dfa3989e128f59dae232800677788f68fd4e631149e7679a9a5a3e7905a47f907246e9e2e3f59e96232877207a8e613f5c8ca6968d8e3f59e1207a8e1e7a351bb69688ca00184520589dfa10d8586162803e05e8c9a369872a4779dae7a58752784866e02e848d277c18230047cf11489de1f39e6a79d47cf1148006277899e78b9e761f3826223280068ef47cf1f39e9269689de3e7905a47f908e23284520589dfa10d9a6276b815e8f59e121dca4624399e9634b84be37f80e22828a5d42cc45242c4e637a38d2e12f803239847cf362816277e8cce69687ce3e749df69688ca0589dfa1ff9e2e79d85ae3e7906247991ba2779e92333a3fd696c8ca797816277e84ca13f9e1207a9e8d277da6269688ca201c806200c80291148cb79d88ca0589dfa16b9e2e232a44e7678006114816277e816e79d85e290f48cb277870e232519b6979061232c8ca46684c2277816277ea3da767806e8ee63db8f688ca46686da13089de1f69e860019e5e0589dfa10d89b60719e2e053816676b865a60a856e1d7909678491e614b90627a38cc211763db232919a13089de015a3bb23187da0589dfa10d845a3c49e75466c8ca23189de1f6919a79da3af3c48f9d8e6cbb22d9636f2ee8371466de5e114816277e84ca13fa42a78448cb2779e860019e5e79d88ca1c3985260c88926244dbf34b8da68f984bd277de8636f9e76130845279a8f9e41691fe4239e5e232816227785527a3800677ea36e7a49e9a78b87e2466982e7a5865a34b9dae03584be1d4877d8dbc4c21149e6a3e7906247990e279788ca8dba46e78b636f2779e8e00184521628da63839e957a6cd9a16249df130852e7849e7611480062779e5e1d7816277e843679a8f9e41691fe41ca4561249e2e3439e96369858936fde860019e5e114816277e9e9a13284fe36f9e127a39e2e9059dae1969e7679a87e260b5e9b7a180061149e9a78b9e7679a87e25e75e9b7a18006114816277e9e9a161858a05b8d9a76785e67a45e9b00184525e5858616289de00b8c8a12d9e1136fc00679784520589dfa132858a7848c8a36f5e6b058a3e277e583f3378d2214b8d7136fc58600b84b5267c16e16147cf8f6906107ac4521dc8d2214b84b1001c1ea78b859a17d9e9217c9d9e00183321f3899e7a647cf0589dfa10d9e5e79d8cce01b846a41891e6438905e48090ca114a39a3be883e1f587ce1f684c2132875290c499f07a9e2e1cda36d07ade5e0589dfa16681ea78484ca3e7905a47f899e15491b27a58d1636f8d8637e4dbf07a816226785521669e127979dfa1328f9e41691fe46c9e9600183324179202432a39a1f58efa7a68ce239a87c61d48d1641891e646e908e157845210d8dbe76786220558d9215e8cae1f6804e1ca4dbf0589dfa166860e7a48cce36f51b33638fd5267c59a79d9e5e0589dfa07a9e121328f9e417920243280060cc899e1959e9623987d63ba8efa3c09e9a7a38ce23ec4f933d997d1267c16277e9e5e132a3ae8e6a3ba5ef41eb797816277e9e76166845210d899e07a84fe7a38d22905a47676b9e86057865a3e441eb00183321668f9e416905e47f920242390ca07a84520589dfa10d983e12c80320358c8e34b872a76b9e961f6815e363866215f499f0589dfa79d859a10d84c21b48f9e41691fe423899e34ba4267a59dae439cd8e198815e15d499f001833279d84c21669e5e0589dfa3e7905e48090ca07a905a47f908e14b9e8e114843612f80320359dae0578e621f6857a3629e923c0899d398c162114872a39a874e79a8e6107ade5e1d487721f188ca7a1400711490e678480069059e8e03581ea46c9e2e1669e5e0589dfa79d983e1b4a42612f87521dc9e86232877d909c0d660f81ea3e7905a47f908e32384a634b9e96363919a7a1a42600f91bd909c4520589dfa10d872a1f6857a05391bd60fc1ea3e7905a47f908e11484b612b8d2e1dc983d905cd2214ba43907ade5e114816277e84c213fa42612d40074399e1200191b278b9dae07a86627a59dbf34b8df9267c59a7978f9e41891e643888e61839d9e211883e0e987da3989dbd07ad1b278b815e4399e12001859a114816277e843679da41626787723e7905a47f908e3fa857615b8d8e1f69e9634b8dfe91d84be28c86ce02a81ea0ef88ad3e7c16277e84363e7499f166816277e84367a187e215b909642391e647f9062267845e7678cce1839e91905de5e0589dfa79d90e678491b278b859a10d84c213f9e8e348a4767a18f93))) (q (q (ReplayFast.packedGroup 6 0x29a5e530019e511cac4521ca481b0c588190fccc2a0fc43e730a83e50facc2a0fa43ef30a83ed30fcba630f6417112a4158ecc44e8ec63eb17ba3e995acd3e0f843f730a83f5959c95a2d965630f08bd228f4aab2558aaa27664770c091df2e18c120d3a476477655f27a8a25956c29e05165573238d71954e316411439330a8391953c9a62d9654b1ea83027a14c3f3088ab230f64c7448901e0d08b220bf89965c38a92931654739e83e1950ccea35d64839208f0594fcb5e276652390a833d947c9ea92fca9e28764b73a78f1590ccc1e0bf83c58decc0e0b4a4318cecf723df98c97a3cf323cb8cad449d1f24494aef2b182d290ca34e2bb586f03f87b661b50ff43d88f140fd0fe40f586f30382d20cfa42690c520b92f98c142ed1e642e4b0b9459e426228baa8ce905261f8b0a9459e42622a52261b98922eaa53e3ca8c1a55e8b8e3088c3a21f87aa3b3830292d901a483920a3d88de62a79881790cf6e62450432eea5052c2e5162eea52241498923db988a308a37a10594861bb86c28ce987e03e8d4a942986e6248c425c3888a308a37a10594862ee8c3a29b838622d9852790a31a0d790422c2920e6218b7294750d77a390d594fe50a614653b3b68f1d94dcea20f864fb2e8a4f994cc1ba014652f2b18aed94acc0e0b49e85948e4b294850f740c90f5948e52a6328f7e948652b3dca521949c94e265652392ca515947d11e3fc8996094894a25381ca8dd9881946d13a3fc65176248f6662357ab5ea834662d82ce92a651333d8f55943cbba3c5650b3b6a5073a88f15940c4461d064df1d0a4de1d164ff41290c21da4fa7005917a3e964fb3ad97a193dccde32b64f30bf834593bc39e27c8c0193ac0f20d3631b30788968c642ef3cd82ed939cac60b38af1938e4da62264df0278481936cf7a62364d7307888e8c664d340c8ff5400d0fe400513b483913992ccf3692c64cf0218135932cf368f863c32e9a3390d4c44e8f0433f0d48b1a0cf64c71029485928c8929284c43308840231064c340890f92c2cace2c249372b3893592fcf7663251cb47391c992ecb3e2d88f1592dc3460d382ce0b480fe621987e3e8cace3ad8fa12c2ce9e2c264b33a88f49929cb7a5ea41ef0c38c2a0fe83e60dd836e07ba4a5781e1de1449e0592bc2ce0b4988692acea269764a70b78111928c48a1da50a347390a15e8cace5e842ef39e8f490b8c2ee0b880511e3cd42265478b1e28b621e3643730382d20bf9e85424d09290d86c9927cace3ad8b098dacc2a8da649b3088aba3116497294820d924cc22310648f04aa359920e35647b41130488112014631748190d542fd20e42f4c432eb8c41457d20e4578b29450d1ce45057b303d834d5ebceb63d257ab0b483455e9cc22310505341497ae3d997b15e8c2ea2c2579f1c387455e6cad630056e33488d75588cf2e3d2518b3b68f15414d7b2306a3163a897a292097aa2ea8f163b6979a588840e5b88382225a31a414918a4878eba3088c3a91b979e3ca8f623798a9e5e9648b2c883418c5e4828c5648703d8341920cf6e5ec632330a88a28c85a5f2b39a5d415d0fe415647f2ae8c3d5e8d7a23dc97b191ecbfe3d250c347c90c191dd186408d1f240864733b58ed232b646f3cd8f49919cb2a406920e45751db47991d9918c30221ea4618eecc120e28c3245f920e0bf88828ee63bf8ef9041918cb86304838a05283c5915c6628a04b032b38b0924dc9362c0644f2a889ea288643f2b38b0190cc38620b83b190ac3b2909d03240763f70e082fe76783c5052e32e0d14147051801a05263ef3378d7578bc2d22b19e2d8f9c70e20563e31c3881d8f6cbba0db63bf483917d8eed0420f163af3ae8f1d0e4c39207b83e57a1cb7a2b19e85453de8e45363ab48392098e9c21e0eb63871c387918dac8aa0c9a3218c5e37e5ea5e9725589d97a4d14e4819121454d1f24545e8f48192117a1caf20d19e6b45392064075e2f2bc915247c90360ec5e1307482513a6ce923a68cad77ed18a4145033481903176bc3828c79d9f0ec9042483902d698cc228e95a5f2e78b09696ceae5e5cb9e3c551df2e18c31118c07e11851bf05ba3a941cc10a41c91fe3ef51b334d8d322d9508f3698df9191c44a34d8645328cca232280ca12d4fd705b81c5235cc5a41648cb3378d711f3cce235c424b09881c5001c1624779e1269688ca41691fe42390727979dfa10d88d678b80067a1824a79d40074779e1269688ca41691fe797816277e800679184ee2359e2e46c9e96151a3865e5907210d861a36487ce1258d0637e47cf1f39dae797816277e800679184ee477854669688d68e1979623288ee1858166417920242a86ca08680aa46f48d71f38fd676b47cf4779e121f39a5a232905a47f9072797816277e800679184ee114843618fa3d602e9e2e1258d0e7a58e0605b9d9e23b88d5696c006791816277e85c679d48d7797816277e800679184ee23551df0019e464778e2e7a551df0019e46) (ReplayFast.packedGroup 6 0x3d19e8e3b5a4b57a6d57a477965692ba4662ac987e2a798822538c162e3816252180f62b19e9a3ae8eda61483028515e9b4779656303957a92ba4662ac987e058948603d8c367a6658b0bf91f307491f17a6cb8e3c58f1e39e8d3e7a68af1960d142413656b7a38c01939ce7a93964e32d689d5931ca1e0268945919d1de78ba5158e5c09207149ef27b8cad8d4cede1c58e752cacb2a44a8995851e4660d05e9b8d5a4c5777c3960fd5ba70208a210c7c31e85151ff412913e47c51df05884313e7cb9e92a8e9e0b3a43e0d089222c889913bcc3021ec834d1e3c9ee300432b0ca91fd058c78e0588a6e311816229b878e78b988e95a957a2e4878e102970e0bf96560588a6e3bc82d28d48341304c2fe0e083c11e3c78e93849d345f95560f0478f62281622c28a8a29f987e620812e2ec8d6a2aa41637908aba05843372e597a50bdc94e1e341f740192163d841630588c4607d42e38d5900625ea52d07dd88a93691de058a076274988655e988a2e18b0a4c09306595a46a461902207d9dde0d081160bd82fe5c383920b841f755e988a0588f9e2749886477965691a9186449917e5558b863048b0a03a83367a6970e2e78eae8e5987e6e9a43e24881f6457898e3aea3f734f8f1907dc1f661f51df6228f7a47761471c482c9477c2ce274988692a988d274d88a55e8b8647789d23e78c0630c91828d5a4a1274d88a62389d24778c0655e8b860588b0a7778c3204b9182461987e8d591264088af20d08e7a2c8a3f5274d88e477988a301957a2e181622c293024c180ea30c91828d58af294b8e7a24889d261f8986851a49f356a34b358a11b7a38f497a6c38247183c206381ca0aa5e9327a8a59797cdee29151df55e82d2595511b2f48a3d3e7c1628464e7f7a489912e6ceb690f4b0336d8f55058e34a05848d73e98c71058d65655e9e9a6238b924468162102970e0e082fe60ca43241290220d082ce0b498860becb969274163446965655e9e9a6238b922c2988a302a46a46091868d5912640891de1ec8b020d08b220be88d66218eb6001812e61f8f02265400700181621d048d71308af239f8efe265987e04b9e523e788d61c14b0355e9e9a623988a595a46a461912610a911a2e482ce0b498863ad8b022c38b9a248987e07d8991477d57a595a46a46190224498c0a4469e9a6238b922c291de0cf8b220b382d26218eb62c39e5e248812e264987d446d6567a6988e960840a5c3a56a3bcd57a0bf83823078b922b18c0e0b4a352929a58661f983290c9046415a35694b8af225e8ef244665872e98c398d4c38240695568d465837a6a4e195fde6a0d0656b9589885901c4a290165632e58c39928cefa2bc64771cb85261e5646b302a57190bc70e1e2639704b8d6a8e589d92d6cb5a3c741f7252894e62081f627a8a5d8fde56a26563bb2ec8d6a275a3972d68f198d4c3c660cd83222698917a6de9a8d2caba790de42622632b27f8c017a6de426229e2f2ea8c39274cd6a27455ab0058fd92c2cb0a595520f1eaa475481c0ce2d95203250a43d47fc31e01451f3305a561479cc1e8fd51d73039e2d127c43a127477f13f877d437c43e43751cf2b1a351471cc128d251af1b5a329465cece92847232e1a3b918bc62e1c849f730989f5118ccda118517b1129e9945dc44e90b499f17c899d45cc44e7a6516f10ea46936fc44e36f516b1ee95a9405c442405516713aa3950f2cc1e0f2448f10e848d1c1c4421c1470311087011c2c4421c246ff11086fd125c43a125449310e849115dc43e15d456f10f856d15ec43e15e457310f857115fc43e15f492b242892924bc90a24b4af72b18af5117c436117446b10d846928fcc1628f4af32b18af12bacac62ba43d330783d10f0cc1e0f043cf30783cd3d8cc1a3d84a4b3058a49291cc162914a433058a41119c436119445b10d8459254d1e6254401747980153f1d1e63f1516348091d5441d202441500f480900d417d2024174fff4738ffd422d1ce422500747c900544cd20644c42bb48182b944dd20e44d50ef43b91ad445d0ee44549e745e89e53fbd17a3fb4fcb45e8fc9433d1c6433501347190113e2d1fe3e24feb47f8fe931cd19631c4bdb45d8bd944dd16e2f6513345c8bd92cad1662ca511b45a8b29401d1622ca49e744d89e53e6d132279495344689510aed0060ae40173e6801595ecd0a126c43a12665770c183c730783c595ccb8630ccc1230c49372e6893591fcc2291f653b2eea53924cc07a24c4e631128e61439c43e439645b113a45990ec44a90e51bf11391bd8e2c44e8e2656f34ba3718d9c44e8d94e071138e05251c9162514e772b58e750b2cada0b24483111848112ec44a12e44bf11284bd161c44e1614c473088c4530ecc2230e44b711284b512cc44a12c44af11284ad2c3cace2c34b072b38b05297cc262974c4b3088c4925bc91a25b45971138595162c44e16245931138591163c44e1634a633098a61296cc262964a673098a6529acc26)) (q (ReplayFast.packedGroup 6 0x2d95860d3985e62f8f6628e98b90d3c40e5c582fe10794924c6931e8f0989a2e380f662fa5aa3d9904a62e90220d387aa3a8a11a41440bf007813902dc1621bd840e107960202d89523d980be28e958d02fc0be5c78a3b2eaa50902fcb7a0b482fe28e82e239ea46e24398768f0988262880be4124a3b0e08b7a0b48c0e526890e39e8af2452955690c889a51f49533038ac6103841e564949e5c88b7a0b88c1e0e082fe42f8e7a6328f4a3c98efa3bba4a6406955644d915e0f0894a28e81ca8dd98b1243cbaa46242e30bf83822de82d2303a4662bc914a456955640fa3a60f040bf408a48502dcac610380b655d95360c18c1e5648ece96a904a8f08f6655f958e2dc9e2e401894e2a7958102dcc0e103841e0b48b7a2c28f6602d9706514971e0c08baa02fa46695280f641486fa5c440bf92c970a4b392c64b492ca2de8e7a02f87aa3c583e2414815b3b5a34902dcb7a0b480b652098662ea8f9902dc2fe0e08c1a2de82d23038ac63b388968c690464129dfa41590328d59022401921e0eb8af20d0890e39e82e202d8f4a3c98bda3d8815a2544b0b10397224c8986a0bf82d230387b22c29e864068e7a555a46e2f498794c8c2fe2de82d2303932242f98668f098a203da4660d08e7a406a46e5558bd261d50bf2de82d22ea90bd4c8c41e5274f9b8f08c3a6158a6e2a780f63e6985942fe3c230e98a629b8a9e03d98b23e6c94e92b46f71bd98b6378cf6e62f4ddf975902d1bdc6f6344e5de23549533798de237789523e6494302581c5235e5c6630476705e80511bdd60260c81621bda6061bd84261d9a5e91dac89e23f47673db95925c88ea23b68c0e0f88f162cf8bb297f98a661e8a8a1c898491bdcc0e25084065ea958a61894960b483021bda54a919905203d989e1becd6a94d46f7631840652598624c9932a4c8932e39e83e291b987202f87aa927905102fc87e3ca83863b38c1a0c082d23038ac60d1901a40790be8ea915e40ca3561d9876a3d883ae94b86f61be80be3448dde065819233488d561fccde3d557ab3038f6e527959261a8a960b4830296f9182461a3564088af2929834239e87aa03d83e24148d6a62949433a884260868942562971a618987e0e0a5f641290225ea87aa97e9051250cf6e564821a61fa46e0b48c0e982884a61a972261e83820f1a462411904a55587aa8d5902245f90520d08c32250a60f2a298a5982c8fe61a972261e86da91887aa41466073a883263b688a61e683e23c58bb23488f5623f8cde14b8d7597ad58a5c68ea297a66031b688fd97ac2fe0b498c63b683e23c58b3e2ec989e97f9872620904a408834297ea5e997fc89e3d588fe1e68cde1b696e197ed3264cba11b3d583e23378d5a84665f78c698c597cc6a609465ef369858d97ac0fe41465839608a45979d0220d064eb1f0a4e9978c16e163497725d8f05972c89a97265bf3018c31580c16296f95165809662596cf66599560310396022ea9666596a50a593565b78b8ece225a4b259498823ca9dfa4878f623798a9e59665df3de8f6e63265db1a981ce09465d75558bd1974cd163388cad973c88e972c1ce0f365c73d998c58e1cb3e2ce889e8e165c322083c996fd65e96ecf6e59965b70e5a4c996cd55662065af33ba4b73648cad290e3ea205499b074899a2905e4335a8f1d624c1d20f0494303a833a250a3b9620c38a92d587f0c082fe52084065c1583360c95862e198b560ccb7a2db95895c3c0f24835657445906d058de420588bae5e994870589e4259584025c384165218bae30e8a9e62081d28f0987e2538a6e0e09892291914641598320f265ab0e0a319969c3820f1496f25b8b654c0d3020f042e32b18c1e0c1a31a41182e241265a305981c5255c956296659f8c99e8e3d1659b026a59733e8945964c1d20f2658f2518cf2289657f03584bd47cc94e47c65477a68f51945e3be30c58933799891936c1260dd47271c98e75917cd6232b588f04c8369622c1328d758872d88375614c30e0dd557b2bca3564608c314c0cb2228f4bd321e838a95d499b2f483c1250c92294b4163266894205894864c08a9230f987d4c0c99a2508336250899a8df988e945957a05894865959886614987e03d8d423118a9e620894e265912244ba3562b89301614c94230f89993e7cf363d3499b622a4da266988655e965605894866228a9691a91862e18e9e24d987e03d8f9d454c0ea0914b0b0c087b2929499b622a4da55e988a2e196560b48c0a05894862a5a46a460a35694b89222bc8e7a4619022449899a55e8b0a8eea45e03a98520c08341266d87e03d899a34f9151945c94255e8b862e4988a8df988d3e7d1264088f9d92dc88a90c64af0bf81d20d0a4a340891fd922e3562bc614725381d285191fd919e57e2bc61474498995266c99a2658ae69225e9b2fd8a294c1c08e04e515355e8b7a454a5462bc4943250a5154c0c2d230391df928833d250e4664778c364c093067a698863a7a43e2838942) (ReplayFast.packedGroup 6 0x5ca66fb30a8856216973d8f8cc2a9b5973e9be98dd6fecbe62f8a3e169ada6a14484fa6fe5a6b69a84fe6885caf01a83a69cf5c1b348a7416f1dcae6f1a79272584ca13e9c196f1dcae1309bd66f784d61419bc69df9a219e4c4c213184ee13c9c269df9a45706c4c272b9c1a9df9a399e3c0ca12d678b03284ad9e1c4d670b67831309c9e73785061429a4e748a77f032a75b34884b59b1c73a9b157c730997c69d697d19decbe264f67771ce8f499d6cc269d667733098c2a5bf981607697d15f1cdea37997c59d6cdee9d666af08881a15edc17a9ab4f133c4a69d5bac21e02b81015b9cc2a9dc96ea5b988965ed677330a96fe5f4888e5f856eb22688925ba676f0de8f619bde6f69db889a22097f19dbcc2a5bf88865bb5b236c89aee19c9c856c8c65e1969b219dac7323d267671d696299abcc2630aa69a151826a9ab644b912a7059d8cc2a1ff88b99d7ccd69c3ce663a1574321c88662169741728e70e728675b37a98159d5d06a3f881a19d4c8e623a9c959d3cc2230a842d9d2db962399b8d9d1cbe62f88b522d58c2a207879622f674312d803a32b673f3f8819d9cedcde23b9c9d9cdc7321e5563f58f8f76591673330a98e25cb888a640672f30a88b99cac0b29b9672722088865d9672334b84b59c7cc2630a826e083671b3088c2a0a6842d9c5c75e124486f196815e15d485330a886e21a88525d7671302c84999c3c8ea74367033098c2a9c0670b36385759c1c0ba19ba6e59aecc2a9ae88bd9c0c25a08366ff03280519bec87a63c66f730aa6f35ee97d222296e59bbcc2638066eb098820d9b9cd0e12566bb9ae88b99b8cc2630aa6df5cf991a07494b99b6cd8e3e666d730a91e9529cc2630a972a63981d252966d33728cad9b3c16608166cb309a56d381c17a38166c72f88f499b0c37210a66bb2f98be29ae66bf2dba5bd9aec70e20966b71cc8f519accbe23d3508743b90859abc0c208166ab1ce8f519a9c6323e6cf9a1b266a334ba4399a7c06e116669b3098c2a05e80d60855caf72b9cf672584f66f766972ee8f1d72be69672b84fe6f5669713b850a6fe570b221889a5c266932ec8bba050668f018a3099a2c0e20358a5d9a1cd9a17da4599a0c06e8c24f9b3e6857599fd1163f3667b055862a15d667731282a224166732eb841691f666f2e78e9e90f666b26f8ce602389453c1cec23538f05999df5a86285e689f6663162859605b86258f7ce668f7665f0a0829e2885dff997a19e85784e277f665f99784ca13e9e15997de62133a1e5996c02601081c5995ccf233e8f55994cd4658d664f3509635883e20e88ea1b2167a279883e20e16885c685e620f86485ae8835f137c4a1ae16c9f89992c59a1b85f1316e85ae7c4664788d9f42177a175990c74e98fc2c21ca663b2b9981995fe63a95f9f3616d9f0995fc5c295f663b7e4a1b616ca23d98de63616e85de85f66377d285ae7c666333ac8f4994ace7a94a662f0988296297662b007803e0bc662700680320bc43d713484de86241770f5817608066230e88c01987c35e04d661b022a61733d8481984c6ce23f557b2db9579982e60a1fc87de88e660b8b087e689265ff400918d97ec3fe0fa4b0b2db8b0997dca9e30e65eb10697a5977d19a35c65d77b785ae7b5657f179a16d8d1e3460ed4bc7122a0d10eecda616243ab34ba57d0c8c3aa2f183b90c6cd1a3b941fb2d7831a0c881fa29741ff07f81fb07e8051971cc923278dfd952cc7a37f4bcb205881e0e7858d28fd04e450904a30781d225390062f28a3d927cdd23d349fb27e8051920c0920268b05918de8e3d363a705982098d2cbf6287621b228839620741f325981f2297611b91284957a1d5c621e95b1595d65624a5dfb91688210fbc8a20fb593f3758f4d630cfca46a589b3d995f961fcf66542587737c9fd1617cf6654b4b2b305894e2ca585b2dda4822bc58570e0a4313bccb9203d8ef15eae5820f449c325389c15c5e3b63f657132cf97a547ed1fa5c5971287f85de7cb571716785ca1719f355c4c5ae16c9f5947ed1fa8629f0216ea16547ed1fa7bf85d285b560316785ce171a23d560c5ae16da27d47ec5a61689f0947be2867db85ba88651eb47a91ee22688865d051ef5c9888a63351eb25f887e22597292c4cb1264f996222198d92c4c97e63b887a5ce497f2238876224975d25dcf66664434b2b18976452915a8d5915e2b891ee0d2897e3c1414b0bf814a90c41f725381f52bdcf6656c497b3d995f125dcac62c48af625e834a4068ae245791fa25d497b25e898645791ea3c149c303da4ad268c9c22688b6555fcd1e3468b65524c2fe052532b4669e8d4c8cf66657519b338987d211c45e46688454c7cc2a230531b3af8ec253143470c083454b3cebe3b0995d4b1c01e163521f057863215b4603180835142fc6ce1894f9b21090a93bbc2fe620904a3be90229294bdb225889a60a4b0b8efa5bd254c7c203c833d1bdcf6a5c7434f34884bd02dd60205886f6)))) (q (q (q (ReplayFast.packedGroup 6 0x219dc861949c422198bca14b9c0a69d90512f2cd221478cea120801a12d48677408c262d48c2a2cc9d663c78f0262b81da5c74603237a77a2f886029aca686366a6ee1628bca16387da6fe871e00b801e011816e4c788666fb9d0e6c49d426ad85de2f6866e70c84ae1308f112f6e6ee7508c2660e8de661248679dea6b29bb8d9a16286022f88bca1c7858e00780464c7816e9a188be2f688666b785de69f48679aca6ee9de8d9a163816e16286022f88bca1c7801e011931e22f8bda2f786722194bdf6b285de702486718088be9dea6b29bb8d9a1628be22f2871e163801e011931e05b802e6fe88663098f5e9b8991a9808a366da96e612b829a0a98bde5ed9bf14c7ccf64c7970714e84812f6e6ee9a19b0a74c8bda3d78c269b8991a28d9b960a99d192f6c6721999d329b29c2d22fe77a30a88be5c0984a2f6888a6fe982d22fe77a30a97065c888be6fe97095c1e77a2268882223987a6fe9869267cc2a8f8897e9b5974d22fcc2a5c897022249705219c6029de88be26791be48288de6e79bba6b5867221956f737c99a14c7cd9a1138b4e2d4a3ea33d8d3a32b499f22f86022f88be6267881e4c7a6ee9de8d9a16380461c7844e2d38b521b7a7ba33d853a32ba3ea34e54872d58b32936531f9de88de0588be29ad9ac5267e77a237899e05848bf9de88de05886029d3828e22f899f214858a6ad9d0e36685ea74e48bf9d3829a1808be62f8881e603a6c122ec586162801e6f7460330a860223d88ba9d8a74618088f69d88c2a22fa77a2379486113a3ea1d0a74e0a39ac6366858e01186de33b84a69e746039ac86028faa77a26788de45c8d9a163802e05b84ae227a7a52f7d6f673746039de899e1b886024c7a77a2f88bde2d58b325caa6b245c8d9a1ff858e1cf8742007a74a33b837692382ea0a8a7dd6b1dcf66ab9a961789ac55cae6b246bc44e33d8d9a46b531f30a88ba9d8a745482cc2630aa6e9180c16e180a6b1267e77a3098b4e2d4899e147853a3808d3a482931e9ac844e366858e011a46e3a5a325482c99e482a77a2f8889e45c8f4d267cc2a9f3972a1b6899e30986da2f78c229f487fe1cf87429f280869f582ea04c8ac29f68cee9f7c94628867db3088c262b08bde28967d7021a77a2f88f4e9d2cd9a9d2858d9f4e77a45ca6b19f3c52a9f287721ff931d9f2cb562cc83769de8be21cfa6b2366858e007a74b00f97ae0bc499f113899e1ffa74a1cf67bb9de88de9e9db6a058674b02489b5237c8de9d2677305b860171fdc7e71785b674a5c7f16b85e271f4db336c8cad459c43a459675303281359cecc8a163672f113859232780519c6c59e6f9669b74a9c9e1739be5985ccf63d448df9ce88c6237828e9d35ce7025a6156f7cc7a1205af705b858568accea688c09612057b713e84ca68a56f76a985de6f7520b30aa3ea5ca48df5bd920a6bd920a9d288de231a7ba2f98be230a9a469d49a229b0520b739a749237d6f623797b66b59b9e6e3920a23b9b81482c8c69de8b522d58c2a9cb88be1c387969059209728c54641457b723796f62319ce66bda7529b09ca22f98be230a97b6688c72e9cb88269a6972b5ca88bd5ede7529de9a2241497b69ae5af76c09b0a2389af5739c8c69d396f609d9b022399b09237d6f69e988de3088c2a231842e09d88da6c05b6b6a39b6a1779b95709c2760835aa334884b1691da466a89aae1719a95691da466f585d26f95a4717285de72756f79cea74a231a71a9d288c67399c266918be29d3a6c20a996f6603c7363d256f72318c262f98be23088c2a9cb874220988be9d1a7ca9dc8f765bd980e07697c99f2c44e2f88bde1298f4e3a58eb23668cae2458a21709cbe62f8a74e0a6a6c21cba72e209a3ea9d15a472318be29cea74e0a6a6c29dda73a2f89a6a9f29bde69184ce3d38f4a7098ea260f67cb2399a4e13e9be59f1c38a90c67c33088c2a10b812610a67bf33aa7bd9b0cc222d58c2a2cca6c19efc53e9eac08a1205cf79ea85e61779d2969ada6a73d9bdd9eedca2237c8de2369c959edd06a3f28101739e7b674388e673967b723488da7375cf7691850273d67b3042a7af3f290699eadbe617a9c01482dbae2d48c222cc9b8e3c78f0248267a72369b8d42dc06a42d5a3b3098c2227182722b05a239e99a226f584fa68e5a2314184ee68867a77259bde13c9a459e8c9c604f679f3a58cad9d4c26a9d3673b9d4a7399e6cd2212e4c5731587059e5c0ca12e679336285759c9d126949572b2d48b561e687969d8a6b9214cc2a214972a9c988659e1cd2e12c678364c8f7a64b5c133f890e90c7c2de0c75b1b23d9b7969dc4c274084fe13e9d669df9a75683c4c26c09ade13f84fa6c6a77e6835ae76b9866e1959aed6b9dae61989c119cfcb522d587999ccdc9e9e0a78673766fb03584ad5cae6fa214c8525ca66fb30a88665d4889a65b486730a99029cc9bfa21957273799731219e6fa5cb88665c966fb21c8896634572b30aa6fa63c8872) (ReplayFast.packedGroup 6 0x2bfccfa2bf5a0f34588c9682c30e97e48ab05e8585118c8aa96d443710d846145ec5f645e58e717d9171625c30e6254b072e58b0562acbae97a4a673cd97ad27eca66298896627e58970ffa321475c39630a91d561ec3960f9582f03da5f1603c3fa0c383760e481115edcea23d557331b689055cac916247a4bd5c9cb9690f570b2478c9e2468c922ab97092f7cab62f7570b37e8a59599cdfa29a54a714d8481525cbfe3d3548f37b948b3799361521df1299154831b58905514e5b245253a70739ead4dbc45695f85e298d480b2028c014a2e66218651d73cd8c013e0c88a9644bdf245891a04a8bb62734b572d58f823dd94052d5d3aa3da93b11c8ccae2e08b563e18f6e4ec8cae245891e246928a50193e64b091d64bd83821c88a6e2a58a7e2f7926a4f4890698b8a211c8e6be45f95564db884a1c888fd4dbe43295d92964dc92eb2eea5091c8c6021c8a4b24e551d73a883e23d5802a01391d60ff82f21d3874691b872a3b683262298dd623f8bca1e651d73a883e2240890622988a21ca874247592bb14ea4dd2f4c53a68a4723301a6be45f95562f4937248292961c893614a2c91699b9405497c386237520b2ee8ad22468eda0c58b652f7c916247891a29b8a8a2a593be2f792692c2cb0a0f14bdf2eca65e2734b5732b8bde2d54d9f245a66d2f7c9162e093f699b93da3a8804e4ae8c0e36793a63d593fe2f78bba0ffa50a4ba936e0e0a31a411903292c938a1ca87460b383b220c8dd64cb4bdf4ae891699b802a01382f292c8ea21d38746245a66e4f6928a0b483e200a804e011803a4e2872a9428bb235d846e02da72e20c8bde8234b5732b8b564e98d9f3dc93fd2d5ccae2418d9e2e093f6240804e3a883e292c872a229a50a37e8bb235d86da2d54d9f2418cae2e093f6367932e475cea21d08f131828f55367c59a3a88742937853a0f84bdf15893512e0cf7a3d993fd2dfc91e2b4804e011a6212d5d3524ba891e246804600e925e08081ce29a9fd237b93c92d4c46e1d04aff2bf894529ccd5a91748df2de91d5235cd163678cad22fc17a97b46f72f7860223f8f129de8b523088c2a2cc88be5c8971a94186f522fc84a22fa77a3c48b523088b3259796663daa50659848bf30a88be08686022f7890630884260e0a77a3c48b522cca50693e88d63098a723da98ae62e8a820748b6e2374a7330998b263298be2a081d22e088df5c2a5bd22fc8de9de8f1222f94a62f7860224148bf9de920a3c490522f78c2222f9496104948522fe77a3c48bde2d48b562cc88be0dd84125278f6a941949922fe77a4828f124148bde1808c2630a80ea04c812629c948a527948e514894e2df89060d7942a1cf8c0a0e08c3245f918655591268c689965208d3e152877222f947e07683c929ccc263088a725c998aa29e989d5c9ca822a3989529ccc2630894965238a72522570b8ef83c9529cbe25eb80b53c4c6026918f129dc931f4c794a671785c66f354a7168a7194c7dc9e6f585ae712520b1809bc53c4e69a3c485c61789cb53c4dbd61759c012f7c6029de88de0588bde6918f127279bd616b85e2712a77272d4f13180a77a23781622f79a463c49be616885d66f3a7727004f13180a77a23781622f79a46171859e9a6a7727174bdf2f78f129b1a7c29b04f139de88de05886026e09b963c485a21759b7a9dc9bb52f7e77a23781621808bde1208096027808a9b08f136e09b961749a8d2f7cbe233d8cfe3d4499f20c96b125fd4d221e94c5219cf6e61e485316c9aad180e77a3098be62f88602219884a22f8822214897e9cf899e2f786da1478e026c88f124829b0a16b9add482cc263808c2a529a6e21f8888a5c99d313c4cc263809b2230a9aee72194a69b88de622297312f7e77a2198be62f886022128822214897e9cf899e1128b522d587921c588be9bd8bde6838f127159bce13e9c7e13f9a3271d8ca23379c193c4cbe62f8884a208a6f6196a6ee3c480ca12d8d2248285ae1f885ba52982866a5520b7379d2213f9be53c4cf1216b9a4e13e9cdd3c4cc266f99c0a1f898f237998e52f7c8662f98be2180884a208a6f69de897e9cf8b522d5879222f8bca1cc8bde98584812f7c0960228bde3c4920a1449cde16e9aa5482da0a16e9a4d3c4dabe16e9d212f7da3271d8512715499f3098c2a9c7820e1b6a6f62f7a43a9058c761209a6925fcc2a9b5a3e2267897e22099412f7cc2630a801a0078215219c6024c788661808bde9ae88f63c4920a6b556e715086e13c4cf126a385ba6e54f139de8c2630a9ad66e3a71e0839a1a1b6905214484e26eba4166dc4bdf3098c2a6c4820e09d9b9d219c866180a77a2f7a6ee3c486624c7dc666c6a6b93c4dc8674c865216e85ae16f9c426b29c0a75c851e7394bdf2f88c223d28ea22f6e7823db8f6664a4867180a77a30888666128f6e61048670728c262d48b329bb88661989ae67158bda3c79c763c098ae37c98c92f6cd2214b8bca12d90526f380ca13e9a31)) (q (ReplayFast.packedGroup 6 0x41d91623bd8e859eecc7a33da12216f85ea839a5e27b8633320ba331845ca1a24ca1159e9cd2290e4db32b48ad62fa8bee36c679f339894566dc98224a49a32688d7d66cd9b23df8f7a3d999b5912e44a1196783071816a0f9663700b801e04f657f95fa63617a85be7bf67630a1808226d42db0ad82d99d3ce661c1674b335807611967470798fee42666eb3308465961c75a9ba44971328465003c49600385750d1c7a20d14abf2afa5855eccb8e5ec6743030a3a59cfc2720e383e572dc1d22669cb5970c2b60b5495b25689d566cd9b23dc8f8668059b397099b19cbd78a3d9978d9c7c412520671b9c5981e3db98259c5cf7a3d9982197fe5fe09366f7156854a03284bd9bae41e316a712318870599fe67e24a66e315ba3ce12466d773c8efa75a66cb0e2830621e83d19b1c0ae016821e04266b332fa6b24595f03030813a0078209173c5ce7c04b232c68b2226557a32e897a1514cf666124eef2de8c0e3bb94528a166c39b08f6661166c30588baa5e9841a99780b536ac4d69c5459336a8591365c8a62404a633668d9620849672968a622598201999c02e12d662301a83a6067619f05481a1861c0ba18f84957c6e18686784de85545cf1739f1a17185ca7e45f1b1739f6a177a665173c5e217985ce7d65f037c6a6227c085ea9996623175a6217c6e1967c685d286d496f46c896d9aecdaa16266b70c383fe8d6530344e95564c0582f2a4982d9acd07644189299a6c05a32da4eb26189295fac0f25fa580f3a7a46d07bc1ee0e3980d36bcdae1635e8b0b4814971fc2d247952033db99ad266d13a55589993a9cea6480574371f904d480cb9e480485b5d088593c1cb8a3c14edf2dba4e91c9cede1c95baf36b9bad42cc7721ff90b27a285950d2cb8e0d26677107a67528fca7a28f51f329e91f1919cb7a919667b1ae8251998cb1e3d849373a78935997cb9e3a791892d6cb362d666533e18f6e539664f07481ce645664734b908d990c52e1ba66231769f09987ced63c766033cd993d97ecd563c765f3247891628a65eb51d80f660165cf3799915970cf6e66e65bf2588a5d465c7aa46565b73db95fd6c6c9ea6c6570f2a5970d483ceda1d083e23c58cea2cf8bb21e5a4765b8511b03f920d0f3d13a55581d20f383ca2c8911996ccb5e1e6469f073869d64dc88264d640f2b4a40d964c35e155658f0879f8d6b7c4526b76577046a35d959c9ea29864ff3758f5193acc062ba541727a941629a64db2858a0a29664bf44191a1266c1d22668b22291648f073982d917c38a917467b0f2867a428904d5e6ccae3cf97994c0c1d24c0645f073a5c1659c83265963e32588b650dec37a0f463bf55f8d71621cb3a621633320c81618a1c2d22bc627316da0e9825c062333846581fe41e1254aff0288afd802c1be3759d397f9e3263d442cb0b782c95d0c8725d05f6f136a7297c4c452113881512ec0d612e5e5f0c1888e935848a93f5de702482f15eaca7625381da2208dee5ea5d732539e5d759c2fe8cc83c143dc0c201443b743d83b50e6c06211942cb0e682c9750e58e2884bc32f083b5698caba6985c7771d83c974ec9ea2a88a253e0c38a3e05517545846e54455d706683b5505cb423004c4b2eb8c49504d4122a18a9257554135048a765055d1b3b8a565743c9e229a5d030c59889566c1ce5665cf73aca79d566c1d2566469f1a7824d737cff20945cb73fc824d721c2ce2c15c7f0738ffe60b5c778e7824d045c46e1b48115719d16602c90713e9cfa64205c57157861504bc12e2764ee73248ca63b98719712cc823248d6d710d57e35b5c331518e621565667324891a327891e5995c1b2308901321cc863258d71702d95e223992d700c5366e05bf303082016fbc6ce2415bdf36685955fac0f65fa5bd72718d7d6f3e6421d05bbb05982016edcee23b78dd16ebc18616544a33668591045c116128854564ed93a222887a657593b664889664e5b9f2ce8b3e1e550bf11b90bd52fcb3a2cf879125fc97e222889652f5b9703081356dedb7a8485b8333f86066885b7b81f833a7795b731dc87291dec2fe62447771de87762d95b6b2cc8c01257c95e2764cfb39e8cf96c8db22222889a63a5b23664888264b5b1b2598a696c4c61a3cca6616c0c8829f15aef14a9ae7032813d290c89e1c388fe1e28a421cf5adf111873d6b5c1ce0f247f715887f55d0c8622159941216d742216975d6b2c01a00782016b1cba62a99e956ade1962b2a2116abdcb27578e2675b5aa78109fe616ba0091c6c91a2b48b6506de652353a64d06ac1aa06d80510b2c71a0b2430b7db8ae67b142cb0c282c96a5cb2e2d2836d6a3c3120395a7f114844a1e55a7789ca2862b9a095216c8562165a6b6c09afe2d957131d3873e39a87290fcd7120fc55633518d42558485b213885a5d35a4f112a74168cc44a7064f071eb8f05686cb9293a5583169a67955ec0869874cfb30195792b2c59e56049e70c1a5cd0aecaca0ae491324489e5) (ReplayFast.packedGroup 6 0x3fd681389ca0ae36da8121ce8f55a04e7fa773a27282b859a8f1a0ee2618066a018db681a93023fd680f02c8d0a13a84994c0e3c683b8cca6e0a1022b9a30e4438c6a4c08e8da02c06645b67fb9fea80783785d683a67fb89ca0ae166808a36d85363fd82869fe680304ea7ff00b81c59fee63607156e314b96e17b7c33a839424b05982493fdcff67b99ede16f9ef141be0ae83185be82e439b3358986140839a419906e31a90ee3a18c6235460fb83ea273178a27183ee0fa16ba1353a2cade3a254a702294a59fdc05a45b67f39fca0ae177a0e99fcc5ba16ca0b9630cd52630810d421d08635465cb83d85ba84c53033bfa0e53fdcff683e85ba84d4ff717a85c283a4bc33be8ef684746b3074838206686b20938ff23fd930240c8bc1930e4c223c4bd74849046226a5ca0fe8dea2c98bd63d864e32eca4e1790cbb23b69e419fbc0d60824f8b30382d2215882e4794c6f2538a7a29142bb2428cd224a91024438c6a3a18c6e39982ba3e25d633868e3e75863533cba3516b5c68a6b567eb0b4a52d3d1cace3a7a66e2818f459f9c41e92667e3102a4999f7e1062e767db107a37d9f5cc0e8a167d33ad97258c8c40e8c88b3e8fd673f2289ddd9b0ca9e288654730382d20eb64eb2e9a3f710397a5696ca0e3d19e8e3b59a598f2c4168df4dd337497b507bcbba07b4c4b1058c498efe5065ed8ed63b48dd10fec1ce0fe63af3ab97a10fec89a0f243933aea505044c30e0fe83929cf81111a7c86a8e7869d6b5c19a095493f049837121ac86a6b541bb2fe8ab624f81ba288639b10189058c6c18e709cdd695158e32948e015bbd6ee22088865bf56ef5bb889a5fc58d333aa3bd269cb662698375633c452112878945bccbe93a4c5f3188499003cd0e36386560034b5f907a4128e88c5e45b4b4f2d38b362d78b4255f85422698d75611e23a87c865280f57235c880425c657235c88335610ceb695897262838f555c8c8c602d8eb63d580425c69726283a561010cf6e5c8403700d8042082572f3b0830621e8b8a074838a28f83d15c0e3ca06952070c492050e6ccd60e6547f638972e21e98d11d8c7f219387626335453610947e55c9452106970151fd47e610583b2ea98372ae8c3951fd47e5c0501b2538c162e38ac60b48c0e919834239e901a409915e44a8eba8fda5255c0c1623dc984951fc33251488c602da56260d9c26611833251488c602da56229b964a10397020e0841e2ea8a9e51f80f62e382fe60e98928518a3e34fa3ad709c3325149c2623180b6958a31a60dcab260d631b70988c68c6982a9b098498c6d452107947e592840e5c083823bc901a555a31a61254535e98baa5149845709cf7e058590735d8d723b6a399383d9062efcbbe8b78e0e8b859078b9a2f238ea2f9540c28e09883e52b2d5025808aca87f5503862a1b616aa16d2e7cb9e84840071c5992a3a880065404ddf0088729001c0063c4800614e97ca23d98429ef8bca59e9b8e377a0d61389dd9623c8a22298729001c006377990661055030f8988d001dc2600183e264a81eb3c09501001c74200193524d381ea3d5992e3d9992a9adcdc229c41eb641874207a9c2600197ca9f0934e1b8a6b63d5a4bf466a4bd9f0c4fa138a1599ade7c21329e0e9ada1f99f0ddf686ea6b70a88e2a77c64bf3458d921c85df387b84ca86b5c27641984223d9b8e59e590739b988f1c5992939bcdd65ed4ddf59e883291b98e91c5cf6664b4007001984239b8ddd001c00664a8c8e31f88f61b397ca35c8d4684787ae1c598d539bc71e77c98e9377cdde1c798e9377cdde23da111377c716635800664a8e6a3238c7e23d87ae1ec97ca5678dde39b990635095033bea2f539be116623813212f872e1544ddf64a87ae5f286da52c87b256788f61508d6e0daa6b60b3967a5cd819a3778321001ce6a39b8c9a3238c7e3c583e29438bb256799061c5871e63598ea5409c261ea97ca1b686ce15094b2610858a2a480f60019df277d9e2616c85b67658a1679f5df320c9679709d90656783e270986da1b3854252c984216280f67889e5616b9df1709cd760f855030f8853a35d54ff0f79c2524bc05e32e89862b9892e92f8d5153eccce179a6810fbc40e0fb52570c3840261e52535409252495a7c253ea7ce3d994fd954c8826c0db0295487f59f3cbaa9f2d7b63a8a10684867c33db95019eec40e8df47f70e188321fd478f1e38cad849c0e212d61233d283e23c58d1a7a361170c4811a8d6610f2d28b2e0dc61073aa8cde0f85fcb06c81c20145b8f8449b8e84185a217585d27f25b8f6e3a0b617885ae1779fcb848a0e69dc9ee16e3db8e7f29ee216e83a617aa0e681ba12245c873a91b5fcb025a7ba120851e1b6a0d296889b67f286528395b8f6e39b8a843a06e0e99ee2025a7ba120851e14d853a1b6a0d2775a11e26d81c6459a0e605a907616f9106848a1169118f42849610f027873a849a7ba120872e147853614ea10e8349dd68478e664598cba))) (q (q (ReplayFast.packedGroup 6 0x2f383320cf8ade5978f662a798b1264c0f62e282fe8518f02472433f2538ade2e2833e2f38d1229e80f6264911e555913a96283322b78eea010912239f93020cd8eba4788041448d65a2b74d132b78042448949e3dfa7e60584bcf2b78d122f3433f01089220cf8b060b3a56229b83362538ade2e28d1244895922ae949e3df80f6058a4ae47451233d98add0cfcade344833e5964d130108ade3ba8d121068eb9344e492010433f2b7833e2f3cf66564433f2b793022b780420cf80f634480b62f38aba3d9949d344cade3baa3390cfca760cf4bcf31180410cfcade0b48c0e2e28bce9498f023bd833e79aa2852f3d12244ba3562b891dd2b7c0422b78bce344840e3aee33a0584e7f3038b8e39fa7e9344cade0108c422b78bce8ce804230b94522b78bce5638042632965e30f98a22ae949a03d8dea2a798ae38081d677a9f027f44bcf4ae92369ee80412b7cade2f392ca4b48d112f3d2ba3dc81624a883824c280422eaa3c297d97a630ea7da4a980b629b92322f38d3e4c493163444d3f2538de6074a5826244bcf0bfa65e54d4a3f03d81d285191fe34f8f1e3ae8a3e4018bce624530b4ae804262a92373dc816148cd23648c8d114a9d30a4c38d114a8d2a64a88d112b7cade5c751ab2e3a4852b7c0422b7984262e4adf63280422b78f7205898aa56380b659782fe2de8c3e29b98a22ae8a9e52698ae03da1463798e5246a51cb0748a7a25382fe92897b10f4c2fe07391ca0f4565f010a56202d8c45562cb8e03da1454ced57623990194cdcd9237f4fbb0f7820d25bcfba25b532f7e58e127e453270e088dd4aed33a4cd8d139f3804334492ba3db80423a897b68418bba4ce933684852bb01093264cb8d12465cbba9f250d74358f61397c5329df4de383684fe82a48670c09195010c04205888663dc98c5219c0423e18161010c8c601080b63ad8f56378933a4cd8865378cf6e231804202d93264cb8eb63d588679f78d11010c042219932624187523448ea25ed83e284196222c2a46e2f1e63e1ca874e00897052c2d2ba1d048673448ea258883e224180421d48866414853a1d3874291ba63d219cea20f88b0a1d484c21ea9aa22f18f6e6124043397986a397886601088c62298de202d8901378cade3784e5f21988c6618971a36580b69978d11219c8666188e5e59751cb8e7982d397c8c6344a65e02d958a62d98c68339872222890224180061a098320bf8c0e0b4a5a6411904a413a35640891ca9428ea25eda7ea0d08bb20f88db66278d3e37a8982397486761a8866378cd129978de1219c8c62b780b634488662c2cf6e5644867240884a83388660e282fe9f18b0a411a3568388e7a4628bb23dba60d838cc062dba28696e60cf227890161acf6e61a5e8b1049429799cc0a0e0a5169355da71e88302759e37a909a4a5737c0f625381d629e82529468a4571fde66788866276958bf87984f687558a79f09e0d5e8e1da805865287f55770e08b7a7a2553755d830654d57233d998a54c0cf6662f51e323180b6474c40e5c851ab074899a737516f03c838a759501b3039c7d3fdc0f6406414b0e08149259c966083400b89c800a36d906d3f3c15e1988a369d1857d0b6cfbe040400b0b6800a16a85be36d859a3fda12a842a3c614ea1322848e3a84b41070cc8105331c7da1ca42db332800a16a85be89c8db641ba10a0b684c214d853a147a112776a132835806626180b2342916e4409112445a41e46a8fce9c48d521ec810d2c0c986019a6b10b6cdb689c906e3fd800a16f859a68a8e3684c400b8398db689ca0ae0b68972331a0ee3328b025e8a1021668ff683a809668a85d6120a0f68378c763bf930281a872e8388e663a191d2478a41e31691128fca0ce24a800a019a74e77387529e5530368aa0f601e93015e8c59a33f84820258ff52c0ccc683b82da25ca27282b84c283a85d683785361479dce833806602ca81a2c050ef342a815421c07a8c34cc789ca0ae1668d023319dce529a805331e0e689ca0ae166a3c613082da25c8cc6840873a1cca06a83aa0e2017833a17582b6837851e83380b29c34cc789ca0ae166a3c6331a0ce147a805331ccc689ca0ae166a3c613082da25c80b2421a06a017833a0438fce43ba0ea175a0de14ea0f63bfa441468c2b69615087331a27282b859a8f184c20b689721cba0ea83885d61d6a0de14ea0f63bf8d0a421a5790b6e27282b8db69fe9dcea01a812130853a147a0f6833a0e632d8d0a468a0ee34080a62518ade0b6a1023bf97a21cba0e21d68e8e9c49a5f90791d15e8c0a634082da8408efe25197a281a9a5e0ce95de262a0f22848ff50b6c0a634089462b78afe1cca06a838805e0ce82b60b6a58640251a3a01a27282ba81214ea0f6147a0ce342a7fa77380b283984c20198986468a102a06c73a1cca06a838833a0ada70f043a5863ef51a32618cb63bf892e354a06a468872e458a70e838681735491a2441a809a04e27282b8db6166a81283d9a2a) (ReplayFast.packedGroup 6 0x171a175412cc2e4b44f8b3e2833e4128f72501504b3df8f89401cb921f0916d2c1cb061ce97253fdc38a5ea4f8b0cf93aa3abcf664ec4d9f39b8041305c386302a46a06688328d14a470748f2a2a18a451dec38a1de4b278ea8b263d84b7f010936e95f471b945a5a50cfd2d21c6834a0cf8c162dfa3ca4914b7f2df8d9e4b54b7f308920a4d987da0ef81d29b29e2e2df8a6e3c98a464ec4c1762a833f0d2871a0cf8c162e68f8a3aba7ba49b4f8b9ee92e53abc34a0cf871a3058b9a9f6802a01382f230887da2b48046324803a8f0a37e04e840e0e8929a48b92da0b480f636892f63799dc1305cbaa4b5927e4c28b9a4ac93664e88c16491840a91f4c170c08a862ea9e2e2ac88573fd93990e4c40a8df433f2ea834a305891699b9e2e0cf8aba8f0922649292520bf8b8e2538ac649a98824128392401433f0d2a3c22159e2e29b8c220e282fe624904a40881d20ef87da2df8f2629192c23ab833e4ef4a4741592224139142379888a9988a45215e3c20749e2e29b92822539296379a5823e0471b1c692d22ea88563e2a50a49d4f8b21592d2308920a3bbcf724dc48571c68eee3b092d23e2875223187da8f288b630887da00e8046081804e0e888560d28ad23248f72368926a074948e8154eef1c68eee3e2cf724a54eef3278ca632a8c923208722367c4028df471b3298caa3208c9e3248eee1c88b9a3e2906e30b8f724b08d9e1c6506f3dc93e53e2cc2e0c08f721c64eef3dc8ec23ab8f8a4b04ec33dc92f53abc91699b93e51c6d3fe4dc83261c64d9f1e89d652e6c9163ab97251c6ceda1c6490f3cd890d0d2c34a4e78f724f4490f30a8396903434b0d28f3624393ce3b092862e6936a1ec8eee4f1906e39e8d9e4f28c2290392b60e5a4364b7506f91b83493bbca660d24b9b0d289168e18b9a0d28ec200a804e0bc8a413b0d3d224393ce62a8f6a4f2434b4f4890e4f38d9e4f298aa4a18b923bb936a0c087b23b0804e329872a4df802a306887e4ad92ba05292de103833630f93c60bc93b60d28e7a1d14eef3bb8d9e4f24eef62a92864df890e4f392b63ae93c64f48eee4b7840e3654ebb245a7d1367c90e4f48f6a4f3471b3088baa1c64a8f83e906d243ca8e3a8890e4f48f6e4f24a8f2a392de4ada4b24df838636793c63038916329804e4da872a21e83063a887460f182ce41190320ec83ae20c818e70993152a3e4b23678a8e0138ca61ca802a32a8ea25ed9bce1d182f20ff89061828eb92a3d30e4938c2a00a803a3b6920a0c988a64c092861e48baa2ec86f24f293b604e80f62a38ac2794530f92c91e31018d964784e7f1018e7d4c2ceda4c0cc2a0c987194b4cca64b2ccaa3208c9e32487214aec9160b382d22c193c54a9cbee2f88b654a8cd9a91652375fa95c519cc6729b75233074991930ce5fe30c51d320c95d544dd9a637b990140bd32a3d34c4b0bf95892dce2663bea2912cadf7e3c09fb1252cf0289a42bb8d68bb694f419723f890609a81930f79bf1044c5ee52940ef22888a621281122ca840e0ff83de2dc98d64d398ea4d4992e52c967a5678f2a3068ece0e183023d9992a5ed8ea28418b9e6478ac63038b7a03b8f623768de6644819240b915e44d894a7434193951819a375945103bd21248590228d5903264a93524d397b63a8a1062e7991e30382d29518b7a94b8af246a8342065819203b82b92dccc4a4468f6e5a08a963028f7a2dc9931446cf6e52e4b2b07d8b2a1c5cf7a1c54b2b2ca81f6446992a3db9931446c1f699b89163a797960f88ed23b58ce69678ee74d78f6e4d34c070f88ba33758dc21b8962229c4b2b07d8b2a64b99263b981f664b8c0604494ba2a588a66378b735ed8ea284183e24d8935e3d2a1223cc8f2e2ec8bba29c990e569911a5f44b2b3db8ba207dcc3e2ca81f63d9990d2cac1f68dfa4ea64241f730b81f647481f62ca98aa5694b2b22981f66378ec2350811252e8a9248d8b722b1830203d8b2a6468a9e31141f72298f664a88ece48c8f2a30692362dc8ac6212a37e62a95a231183022a7a5ce07d99154a8e37e63652370cd99263d9a37e648523322898f25e98baa3d998ed47fddce77487e67765123448955203d97c1448c0f203e95952e8c00624141130448ba2101a499044c4065cc840622988a24789482448811210180423de95a25f3967e1ea9b8d478cea25ed9482241a1060f896221b68bc6477e50293751232298c4b3db98dd044c1123db8c4a0448ee73de9931044c1122e8c0068e641132e88c4a0c388a630a8bae3b981112e8cba2312cc4a4d78f6e0c384063128bba0dda6764d34c4b101830e8f688a222981ee329a63e5208eb92e8d1224d7436f2e882ea0db4113101830e2eb83760448c49474d9328df992d3ebc43a3438fad472ddf6136a159448cf664d54ebb3a897b60f8a1062c289050d3c5460d3855939fc8a22404d135d089e52f3c4ca8994adf3a5a3510cfc2d246a4043010833e2b7a3c25c8433f2b78eea8ce8042)) (q (ReplayFast.packedGroup 6 0x71e53132b38ada779530f6d2833a694530b6d1833a6925303689833a6cc52ff2cb9b694bbc4ce018833a9ed84954b9d1a23ef52df28da7064208fee07952db1689f914b5d2d64b69f2e16f9f594b6c5ea170a1fd4b5df6a88485ba89f52d331d8c7a37e52c38e7a5d94afe6d63c09d054aec03a01182014adc3de09d88f6108842e2eba5f653f52b3018845a9eb810d4abc6569ca457319585714a6c43635ea2d54a0cd8e195a72a8f38575202c80e202527f08e8109382c52a38252737e5a1ba179a2f948fc2c20bc430b0c29f6148ed23a8a38e368a5523b3848e1e8a24aa74b4804600e924648f820249f9346103a37e01392d2246891e3278c9237e8a5a2a9934a48f923a4a0927203d803a00a813a0119246080927e4d1840e320935a35b92873509de14a0d2d249f98aa4d1527f3dc9361274c6ba2744cc71f2883e1d48cc549ec1660998a529fb5277216947d3abc07e3ab526f01696e9498c17a06452572dea7e9493ccca66d4bcf16a8bcd07dc40e07d524b2dea7d5421ccd24215247599804d48fd70a0134bd31818bd148bc6127394daf0618dad489d72a013520b633a409473cc26505516f3b58d229a5471b3028719424c836575504b020a5a11c9cf3a1c94f8b1738eef18980413b0c33a0434eaf336965610d4e0b032a721368cd8e18d909215c4d7b333a3092f3c632057a791270c9c25c594f9270c06e08981a1243c90e2709e06142850678549c32439e0a875850e879490f24389c213684de79849c32439e3a13aa265243c4d613984e2792440324384027c684d6139a191243c90e62f84ee13fa1dd243e156854850a857440313184d22f3434b333a68d0cfcc7e955420b2ee83fe61441273118c3a2eb8421013c90e27081263278c9237d84020138f664b0404f0cf820a049834a924802a0138eba0bc8d7a4ec927e4e88de60b4a08135ec02a3ae804e0bca46e2908e7a3d993724a593e62e6c7b290d4b833d38b573758041270c4022708eae04949c30498f7a27049d3066824d270c33e3cd820a27093fe62a841e4b08f4a3ae929649a8e7a0b893e5270cf66049490f2e081250cfc33e2438125082c1260cf820a243cf664e5420b2438209100cf7e049420b0498f664bd4127100820a4b48126270929a4bd834a00a8c9e0138c9200e8df6379a3c29f698aa4b6813a48b926e2e682f203d92e60b49dc1270c20a1008ec24b54403049a4b210081264b48baa0cf834a4dd92ae62a927a2e693862de82d29f68c3a48f8a6e270a3c24de440304992d2308840248288c60829e2e2ae84228df44031008eed218c3820f24403049833e100a4b24d0440300e8c9212f8046082821621888c60d28ca601381da100872a22ba0267fc875a80b48572258ece9dba5a9100e4b2049420b082833e3dc890e4e5420b35e81264b48baa8fd833e4dd84022d5927e491802a013804600e92b22e693a20bc82d208289d1100d2460d28a862ea930a4d9840249f8b9a4ac83024e8a3c249f92462ea885535ec33e049904a2478ad2368840a35e4da32478ad28df8d7b47593892f7da460104b570c3804600e820a61e49d30d29fba97181d6522a08121cc84a96943ef0b48345049c33e2478ad24e3812647592ed049d2be21c81264a382fe0fb891600a891e013838241293f62aea47e6988c3e2da8a224f782f24ee818e0b491ce951a07640d898297948734af9406049928e0fb8916247838241293f62ae841e28893aa06381be21c933290c8836411901a40c93de7218321049c3ee99c93f604984122d541270fb8bde4ee8c9232081264bf8d7a27441270fb8bde04994064ee834a2458c9e3249c4a37d8de6850a14a2619de9274d4060d28c9e3248df63798d4a85243ef0fb834a0cf938e36889d2498928e00a804600e8c3e4ee813a03d890e4bb820648943ef0fb833e4e38da22478ad247584210fbc9d200e80460fb82060cfa3224e343ef0d2833e4e392622748e0a0fb92ee50192be0e08da24a382fe49889d20d28c9e3248df62a18de634f8f8a8164e0b07281d24bb83ef0e583ed274c33e4e389d224392ed2a0cdf2224a055274d262368928e4fd834a2a081d20bf92be0e089d291a4da34b4926236892ee0d281d200e80460818c9e324935a382841a4ea92be0e0886a413914237f8a8637ba05a31b8f8b2ac93b9382d35a0d281d23278c925018e0a61d4da30cf938e011803a36893f60829255368d4060cf938e6258f764ea433f3278ca632a8c9232087220d2833e45b8f8a36892ee5018de63278c9237d98aa8fd840e2e99c4a4ee891600a803a850a14a2619dea9268139368c33e45b92be3278ca632a8c923208722011804e0ef87da0e88f8a0cf916e0d2802a2b48c9230898aa3ae928e4f782f236894060b48de6620a082291841e49852270749da145bcf8a0cf834a2e098aa3d992c23ae8f6600a804e0bc92964f982d245b8c3e71293be350a07945bc2d22e4840e10792f649a82e21de8efa524506f88da20a) (ReplayFast.packedGroup 6 0x6f285362b38b462cb94a69efa3c631d8cfe71c9c6a7228f1a2b98efe60684e69e39c0d333cd0a8614c6b054a621317c6427db48e72cb8c39211cd16331483f0a98c390e6c28e10c405771484560159c0e1129c5a0e69c4623885c613b883e3488846419905e43390aa31786ca31a9aea1929c822398cc72b58ad2337a4b531acd227169c462388ace398a43a1d485321f19a2e0cc833a6cd9b764c4861602d4c5f7118c6a6ba80d671688e23174c6b086822208a82326a69a2e71b808203285329e84c5f34884b612f85321d49a2e1f182360cc833a3179a99211c39a71184ee71685c6116845e2118cce71e483f0e69c4671685c6115883e239c61a010483f211883e6dd484701f806e71a8a1a6a6483f0159c0e2119a2e032839a71184ee71685c671c8cc2117906a3f8844a2b48ada239808e20f89b2286805271b9a9a053823e06848e72119a2e0e69c4671685c671c845671a88e6313c61601048e70159c0e032839a71184ee71685c6330845e41990ce02082824cc9b36239897204e83321bf48e70e69c4613b9c5a1718cc2117906a4448056703844a2b58ad238990867209c8a34ba5ad211dc720e69c4613b9c5a171845603a855a4148c4e18589862869c690e6c056703844a2b58ad22119c8234b8e0a68b88e63648cae3378cee33c9c727229c6a3bf8399239c8e6231805670388467208e0a68b84fa0189c5a11593161169066433927e31a852e37c9aa131ac4560159c0e2119c823829a2e01884fa2399c5a4c5845a49f906631a8f9643388c638e8ad62b69c724939c6a4ac9c8a3bfa75e3319c4d4accace2cb809a2849e96965524f0159c0e2119c823829a2e01884fa7169316116906a3f2911271e89869a6924e6a69c6e49e9aea02b92b1239dc5a239805670388467208e0a68b8d2e1128ad62b48b422d18b2e4bb8d9232b8cde33b8cf271c9c8a3c69c6a2758efe26199994acd3464ac52ef2fb8f4d38ec05670388467208d2e2fb93363d34df31d487c60cc833a317484737680567038bea2d0884629aa41637c48472118e3a0159c0e2d18b2e4bba78e3489c723c784fe3c098254bbda2e13e981637b97d138ec056703852e37cce1e71c484738e92ee716805670388e6211932a348852e9e39a2e13e97be37c97f54cacb462cb9c723c78f025bd98fd211cdda2fa8b422118a694bbcf5e71888f66dd4e3b3d79c61335c9862629c6a2849c6d313c06213b845a41a8fca0159c0e389810a720a6a26ba410b02b822a0424aff25c8ead20fc08e2b3894633c8e3e71e47d726198051bfcf0223b87d5099cbea28a40571bf84ca2b3805641a8fca0998cda3338cd63309c6a71e9c8a71c8a1a99a9a9a68b806e02c934a042810225c833a2bf9b35099c6fe20f8266211d2b66dd4267132805641a8fca3139c6a01f88466a6932a1d69c4e114883e43d9a2e02c826671684861159c4615185c64d49052285861920fc8466a68e3a20f82826dd483f6dd80564ca875a7138ad61d48ada1ca9c5a1f690663e592ee71188e2171883d4bbc0561bf932a1d69c4e2b587522b6872a71687da4198f964bb4e3b0158c4e71a807e6ba80ba1bf932a1d69c4e2b587522b6872a71687da2119a9a41a8fca4198f9668b935638e822a6dd9c464bbc8f61b9859a4d04e3b13292ee38e81014d5c4ca2b38ada08692ee0409b360cc9de54cad32a716535368b9c6a2d08b2e71b89ce260824251b42670868266042898271b532b6dd88466a6805641990ce416a41e1bf84ca23987c60cc93126cd9ade0ce9a2e0a090f66ba80ba95e848e71c863e71188f615086e9211db764d484562118ada1d380862b39329211c456132935271685de4d59c4e1cd9b360e988e621153571218bf22fb8ace2b68b462d286f21e588264d59b36021935b0bc835e6dd53572b682ce5c453530158c4e71a906a3f886fe13284866dd9a2e4d2818e01f845671685de4d492b68679ae94d4c616728527f1888041313d06a3f28c4e6a693522b3927e4d59a2e99a9c722838e3671e535701b86fe1328ace2b680b24d292ee0409b360cc82f14d2c21e4d253531bf84ca02380a268b9b3602c833a4bb926e4d2c2366ba9b764ad9c4549fcc4e6a6806e1329c6e49f808e0289a2e6cd80b208e92ed49fdc6e6a6906a3f2927e3939c7149fcace99aa79e68b897202c927d313d06a3f284ca2b3809a2849c6e3139c7299aa79e68b897201880b204393473b08e3b0cc8c5f4c49b35313ca1a38e9c79015c0561328c5d1bfc4ca1bf90764178c4e317ccda3339c6a71e8a1a6a6a69e1779c59313c6fe41d905e015c496015806201d9a2e6cd87034cc9b751bfdc621d784ca2b386fe316905a1c0a57a1269c72313849601f806271aa66a68b47031328ace00080b2125a6ea68b8cda71ca66a71a46ff7169c621d78b462d284861e684ca2fc8bee2b58ada208872a71387de1bf87020048c5d43dc0822b48ada05990f54d0c8e620f53332b38ada4cac35e0bc531717885ae))))) (q (q (ReplayFast.packedGroup 6 0x1668056182884615c857601c815624c9102445a4123f9870206983a674b457701c9c9a0e9970224c45731118056211a7be182859a14f808a33480722488002055818e2fa843a15d872e28889c68fb8d221bf8fda3f490ba90485721c09cfe7359c3e1f9a3dd1c0c6369c2457372e9c8e7058d8e1f985711bfc1a2086814604f835e0309b7e0889ad115dc0720559b5e6ce86363638576425909a4428fe224a81a225c821a088813e0309acd10ec446211860a1668cd22428cea10f9b467269d2e1cb86363639cc215d8e66425910a464892a341897235d405739e8df1000c0566f2875600042d72fb8f49005c75a61340032fb8f4e1c080566f2922e184800271680167118b462d29c52238843a1cc9c4e0b5a7be1489c7270387961d68ea23c099450b5db360159bca10e873271382b62fb8bf220980021c0861271680167119c5223881622869c6a01e922e1308b4a2cb9a2e0dc833a56d88323a882d6573900a3c091a271c8526703443b71680167119c5223887022b38a1a71a80566f2922e18480026cd8b4a2cb9c8a10e8ae633495ca1bf8371000c0566f28bee9da80011bfc4c21c0801671180566f2844643da7be1489aea71c9c0e3bf8cce6978e8d10edc521c08bee10e9c6a2868f5110edc8a2fb8f520059c460159bca11187020ce9a2e43d9aea6dd82822b38ae649482322859c6d000db3671387d600084c271488c61c0801671180566f284460ce9a2e43d852214f9aea7039c721d68cce41f90ce3c087c9000c7d6130843a6cd9c4e0ad9c5223186fe703875a1f190c6432a41e316900e1c1a5c2318800212646ff1f584c210e9c4e6cd9c520059c460159bca148852668b9c72017a5c23ea90d21bf443b1f580566f2846e6cd9c5a2fb8bf22099c4e71487022d28b2e010883231a875a70385221499a2e0dc9c7210e833a33595b931ac0566f2846e1309c522319c5a0059c464058c5a43187ca8d88f020ce9c729ef9a2d1f5c0566f287022fb922e3d3470331a87d60059c467148cc61c084d69df9c0d1c0c7d62b38cc699a9c6a7148c6a6a69c5a0159bca2d18b4a1c09b360e9963a2b99c8a1cc8cf271347030159bca1f5808a1c04cf33979c0e1e5a765331c0566f287d60228ace2b6935a0059c467149c721428c6a6a69c5a2d18b2e6cd83a63c78f025904c6b1f580167119c5a6a685d20159bca2d18b2e11b852214f9c5271c8c6a6cd83a633187327228f1a3bf9661331dc0e7148b462d29c4e1e5875a5934c6b71c9c0e71480566f28b462d28b2e1ce872e7228f1a71387963bf875a61947d70059c467169a9a17480566f287d624bc46e01047d76a69a2e016801671182361f588c671685d20159bca2b38ada2d18b2e31a861e11e9c521418cf21ce9c8a24b9c723c68efe6dd947610482f124bc01671185060159bca11f84463318eea2119c8224b9c0e34880566f284462b58ad29b44cf368b80167119c521419c5a6a685d20159bca2d28b2e6cd83720e9833a545492f0059c4624ba41e317492f02c801671185060159bca3ef90c604087ca0ce875a24b9b35331c0167119a0e9009c827038c5e190a38d31ac01671190521419c511f5dc5a6a687d66cd83a60059c4617480566f2844671488e2058861e11b963214284d671c9c0e3488cc638b9c811f5c0566f287572fba77510ecb422cb89d628489d9005c0566f2843a1828bee3d49c520059a2e0159bca10e86066a6805a716859a2d28b2e1ce9b360dc83a60ce95161cc84e21449c4e7039c72970a4164049aea3f7821e31a443b0059a2e0159bca2d28b2e1d5873a6cd87d66e09c5a6a683a671483720ce843a54447d70059a2e0159bca1d5873a6cd805e130851e14e9c0e7149c7202c8d0a1f59c6a2618ec23efa41e126875a1cc9c4d1f5c0b20159bca1ce9b360178ace46d89721cc8ec24b99c4d1d5c0160159bca2b38b422cb9c8a1d587d6130851e14e9c0e7149c7232e8efe33c91b62768a0e2849c5a71e9a9a17a804133cdc723429a2e02c80566f29c6a2618d52467a41e126875a24bc72e71347d70159bca0279c8a68b8b422d18b2e8f1848271a9c5233a9c723c689d63bf85121f54757714801668b9b3601780566f28ace2d28b2e0ce83721d584c2147853a7039c7202c8d0a32e8efe24b9c6a46d897263047570059a2e0ce80566f28ace8f19c6a2b9956610ec4e21449c0e2f29c71005c0566f284462fa853600590f610e94a68f18cf628a443b00580c20159bca022853609b813633c9a964ad9c626cd844643d9a9a7148bf22fb8b462d29c5a20883a610e873271387921d587de5a1443b015843a6f24cf30159bca00580c214d826e55e9b75005c0566f28bee005873a33ca6165294cf30159bca005873a10ecbee1828f51005daea71480566f2808a1118bf22fa8ad22b68b462d29b3633c859a181860a6a6818a716815201a83a601480aa0329c0e10e8df21cc8796713875a0ad92aa0058fda0694df32fb8f5133cdb367148056) (ReplayFast.packedGroup 6 0x169855e1a0818e1a480561148012169855e2d18b2e21181567459d4e0e9857a1cc9cee3c69d5a1428efe598846e59041570158452004884605583a60694157114884605581a73959d1d055c15601a823e169819e3f890ae06380421148846364855e1a08ad62b4861611f8cae34b8e5673c9c3623884d618a86c9015c01215d85a61578682063805673381a6010861611188463959cd1069c18e2fa8a25015c5766cf8012730862e73183a61698156157868206380569888fda1a4910a15781a62839cca1249cd2a029a3e0a79b85124dade21141a736486822b58ad250a922a185846e11f884632b94267348d2e1379c1d015c21a0889afa6e183de925401315d801238b9cd5004c7e201585a605580120699b4273f806a0e986bd069c0561f88012005846e0699b5e70f83a618a84d658941a701587e200485a605587024268fe21249b3201a83a6069449316980561f8801223886360558702389909641e801611e846e1578ad62b68d0e1358c5e12487c69b98752086823e02a872a1f690de6d586fe9e89b51004c73216981561578ace70a9d2e74d9cda135856e4a09d1e692801299a9d111f8c5a6157857b1a0818e313405715d8056730857a1f885a60559d2e7369be21c0a45204147e31cc9d3515ec056112855e2b58ad215b857a7478d221498cea0048db232b9d12372a3c515ece7a1d3456f3899d2d015c0562389b422389cfe0e9806a16981561af405715d8056348856e6d78e266d5456f18b856e1f6857a1f88e26734457b2b58ada319456f0e9806a16981561578bf22fb883a15b90de43890da43a88261c3863618ca3b69048fe26c7857a988a6fa314823611a9a721489c05015cbf215d855e2fb805631687da209870e437863618c84be0359b1d316c62e2b58ada3168636319dcd66dc9d3d316c3a61698156157868206387e273587024268fe2988823668f964a31886151f8c3a618b806a16981562b58ada1ca877274f86bf8f48701015c57616981562b58ada6cf9b5e18d870290490a61af872a01587721f89b491afc5766cf85a61c384be12c80d6130a41a6b3405705585a66d78702425a3b615d9b3e1578ace6d081063899b2a6d587321499b62015801299a9b4d15dc5a6055855e2fc8bee1bc85761f9882615b9b421cf86be6d786361c0909641e87d63899b326d58d221498c6201546bf15d87e62fc818e2fb855e1bc882615b9b426b7874616981561a086be3418d1634b9b566cc850a18a875a9b846bf1c18693187804115bc5a6055855e1a0818e0e99652185846e58b856e1a586929889c1220e456f169815615b90de42686be72b457715d84561bc873d1c1cad62b4a5ad15dc5766f8443f36d8d9210f457773686f2169855e1a0818e2b58ad22d28b2e11185761c18c5a1d19d2e33f8d2e32b8c6236483724c2861e55c4c63148a78d316c6f218c84462b58ad21d19d2e6c18cfe34ba6a232b8526364870b7478e3e74947071c1862a70a470773686f22d18b4a1e5857670a87061d685a61578682063861e60a47071d684462b58ad233d9d2e3648cae341870a41da3fa210958231987060ad9b4515ddcda169815618d8702425907a15d9c2a1f5c4d61d6874b34384911c2c4d61d6849115dcdda15d847e1c28d2201c470b111855e2b58ad232b8dca36c457715d85a6414850a1419d1e9ef9a4915dc52601c45731379bf510fcad62b4844a34b84b632b84761d28cee6ff443b34b8cad041c06e13b845901cce2674740572388b4a2cb83720159a72684863643740571698236141955a368833a6d74013248818e2fa801228a40171698041004c0021698056334890a05584462b38b4a2cb884600484c2149846e01c80160b38ae60dc95860ce930269c9a1618a8d0e1c080b642587a241e8491005c526130800216981560058d8e1c0909e0419a12689872e3eb8e6668f4107169815608d8105005c46e14980022fc8bee2d18b4a6d79d2e70fa4761cb882673587e600541074a087c62389c2901cda4273f92827084013111884600085a60158cd201c890a0558cea10f8ace2b6857210e9a426d09cda73f8236027872e363870272f90961f98e6642e8fc6464870a341801235d897204182f110ec05600085a6111884615c815615d86fe08d843a1cb9b466d788e21f1443b0158446211800215c85a615d86fe08d9052334807224281562fc8bee20987d623884391f5ccea1118ad62b48b462d287c674b9cd61f98e661f58d8632b8d221e59c3e1d697d51f5c7c610f857a3e6a6a6425862a6c7919270f8d0690e47c718da6d91bfc0022fc8bee69c9a1269286361cb882668f87e65ee457711188461698cd20558cea14184d669c9a1268987021cb8d224259a3e35c91da3998eea3a1457339e8ae62cb8b4a0b3837216981562b3874615c83a618b963a54885766909cfe08d8702469a62115dcace141930e13587aa68987725a245732cb8b4a0dc8ace7369a4a4c2850655940570008156111a7be)) (ReplayFast.packedGroup 5 0x41cda61138ad62b488be0ee964a6bf87fe18f87467088cfe10e40570048002369844e2d18b4a0158456041859a17485da22f84020dc83ba16387fe00b814e6d19d266c19d1e730843e01a850a11082b670a879618f80ba333875a4cf8fa50dcc0120008056041859a2fc8bee0dc873220783b9100cad62b48d1633a8cad0dccb462d28012000810616685d20dc84861e686822cb88ee3c59d3674288fe3be875e65143731d19c2a0ee870e36f410701580120008da61138ad62b4810634b8cae11d847e33fa7865e783b9041c0560048002369844e2b58ad20418cae11d847e33a8402414410701580120008d1615e87da0419c2a6cc9c3618b83a601a90ea3f88f226b888be17f855d041c57a3458d0601580421008012000844e2b48ada17f846e11e858201480aa04180c215d86fe2cb8b4a0dc818e2fa83a6692930a6e48236502827a28945772cb8b4a0dc8b46589951218e930e1ff879658a875a6cf833a68f41071f686fe1c285760e990e243a962641e8fe218e849a04187521ff86bd15ecd16100805600480022d18b4a38183ba17f846e1a486fe1c283a6589863e6c5857a1cc87961af46ff6d58e3e6d646bf58a96261d6863e6be469370d855f38f9c39100c4d61429c35041dd0a6d290b66c340570048002369844e1a0818e005859a1d3862601587063418d2e1528402157873e00480021f6870e1ff86920419be26ca9bc26fa83a61d796291a4d05a419a41e3e5862e1a49d0a15d9b491a4c63a36a462f70a9b3215dc8e215bc3a620e455f1a08012000844e369874e015801606386261c18d2e100854a341859a1248ada38197121d4855e041905a41aa41e3f8856e8618f2270a83a66cc456f6c19b16238877d157dbe26ca9ada6f083a618f9625005c0120008da611386821cf874e0ee870e36f8056005815717285d26f840572b58ad2974401715284024144013015845200485a6157868206380161a488463949b55005c7e2063856e0558056114801215786822b58ad22b38732005846e11f861e364884632b8d2e15d83a615e9d6a70d84d658e8ae62839d4515ecb2e2d18f1a14296423bf92bd15dcb2e2d18f1a2b39d3615d9d1e7448efe142a63915dcace46d8a0e26b870915bc05611480121578682063801618788463949cf1124c06e01a9b29069c50a6f64157015845200481566d481a62118e566d541a706385a615786821a44157)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,7894587888943150),(2,22859012653),(3,5378642594998538279),(4,14519686682125),(5,4312876988077466125),(13,27691655311),(16,88108),(19,105667),(21,8423584618013197),(28,15971267672113),(45,7470928281763884),(47,7047339142091398),(54,4439367835568381575),(59,25954172462),(65,296378739646587755398401644572),(66,4758337853920645636),(68,15691842144905),(69,12598928286343),(73,15489849965712),(75,4186954599251923601),(81,13766483845257),(82,1587452352362983956),(85,14521834166797),(86,4494292567642952354),(88,25814925356),(93,11084677324422),(95,33611390603),(100,6731298269631625),(101,13286518887561),(105,7435186610655780),(106,3500891359399975558),(109,13766475698716),(110,27018470021),(122,16798722586681),(123,8774262013637265),(124,14321487258247),(125,15487836438062),(126,1922197484753781599876),(127,3735817413582200452),(130,17137095488136),(131,27690344591),(132,17074569464008),(146,12186470390404),(153,31730796684),(174,8177094995554952),(178,49099411),(181,125139),(182,6990995647979850756),(184,4087232486191633),(187,95861),(189,5912986078204957192),(190,59091604),(194,2254039801739206746124),(198,17075645567670),(199,24602292883),(200,19524392069132),(202,6838365632402564),(205,59091616),(207,33349817000),(209,9857680237408788),(210,10281332988987913),(211,6415673073930374),(212,31854777994),(218,21515020424),(219,28630397590),(222,13479879285156878),(228,33479278225),(230,7894517286252685),(234,32125832847),(237,11300513693053964),(238,32126884011),(240,19657937923086),(241,19662099985430),(242,19662099985422),(243,14536653850295825),(244,1317235756244677137),(245,6203733590430247),(248,65399016),(249,11016497343630),(250,13078217176214),(251,5047133657292880409),(252,15487425658510),(253,13078081645710),(254,10071464107324433),(256,8425176614914722),(269,20075359784997),(278,20072003291652),(279,20079520534565),(280,49114783),(281,20079519484420),(282,20079520532996),(288,15691170269828),(291,10347922430381574),(292,14521860102661),(293,10280716258265604),(294,10351222039006726),(295,2753863320959099885095),(296,16311525660298),(299,24471752326),(300,30917873831),(301,30914203270),(302,15829951401615),(303,30917873286),(347,5694805928494246413),(348,4186775633292185124),(351,10492234943714826),(353,25009673866),(354,31455795371),(355,31452124810),(356,17273598334602),(357,31455794826),(371,16241461893165),(384,114353),(401,26757124263),(412,3716535136288538127),(414,1015689508846934176782),(423,1443442098927313420),(428,739295191544033458705),(445,114340),(446,65376937),(449,8636626986706594),(453,58782254),(454,1750498386051349014),(456,8530729333014690),(457,32812922551),(466,10351840515870759),(469,55397013),(472,6556808622396967),(473,3500820990655270020),(474,25953136304),(477,4006810751191576243),(478,10068167183053329),(482,25549431974),(483,1182827828099308136776858),(495,6415121025106489),(499,17075374771368),(501,5300142550957710375),(506,33750622348),(507,8317828593699468),(509,5660817893910927901),(512,2310120247047819716237),(513,4277237834125764237),(514,7825388855981739),(517,25550480554),(518,17135753573000),(522,7894104281219645),(527,15490919776913),(528,201515),(529,16455825729186),(532,7855743767434789),(533,4476813809827357),(534,12806291751487),(536,19662099986958),(537,10915890115400217),(538,10067203499766801),(539,10492235614279183),(540,19679414073878),(554,25009673871),(558,12804953034917),(559,32123213455),(562,17074301029544),(565,4530145099213014178),(567,4087236378506265),(569,59090640),(579,15966584508457),(580,27845635642890),(586,22278551144964),(587,44386860),(588,43517250069),(589,65383113),(591,7611458537466001),(592,11841933744778),(593,15696547383940),(594,8597097688388144),(596,9859944751048721),(597,16383207118025),(598,8178677567555720),(599,8177645701632135),(601,4294759097229713034),(603,2272956331818542517910),(605,15418159054906),(606,14588961925144),(607,6556819497172496),(612,2182562408059122193),(614,14538715573272081),(615,6764066701080109),(616,2291836020415978098838),(617,1163855207281271471420054),(621,12186336434820),(624,1006808269162559576586),(628,9575652813709838),(631,8811376984807051),(633,19661164658193),(635,8530454180103330),(637,8282786366043278),(638,2198916836179791387780),(641,8812409389681306),(654,65389239),(655,158090122471261836142235707780113),(656,25953136276),(657,10106652781723153),(658,11759150042745870),(662,16383207118022),(663,14321487285390),(664,16318107055770),(665,109243),(666,16383071587470),(668,4494115958587740834),(672,2198590285407066021390),(675,16240656597037),(681,99886),(682,8177645567419016),(687,59085457),(690,8315629300906029),(695,124599),(696,221977),(698,11970670340647492),(699,850138489812765391385),(700,11970670340647444),(701,12527377607704),(703,13821887402021),(704,7224818159113),(705,30254925989),(706,4403726886988241058),(707,32805062804),(708,8738530569809983),(712,11547631627283976),(713,14539889449663511),(714,8600948530538508),(723,16042291978889),(724,32795876009),(725,121388),(726,65392839),(727,13689750181400079),(732,8600953362370608),(735,16240926607500),(736,128044),(742,2183829455355263513),(743,8777706860020898),(744,2301023505147060634768),(751,16248989605436),(752,31180518005),(753,1154493683242808130757292),(754,16035439791781),(755,20493046666767),(756,31319214733),(757,28604360310289),(758,65126446),(759,15348110805132),(769,4494186528251397264),(772,19657938711054),(773,1750215465683399185),(780,896327513966534466572),(782,59093200),(783,59085472),(784,59063961),(785,59089056),(786,1876317633397928465),(789,21041730053650),(792,30913940105),(795,11759150042456590),(796,7281835314229838882),(801,33347162275),(808,31585291913),(819,10351427526348303),(830,16849313243156),(836,1443724125808636433),(847,1172812185147399482385),(862,10281332988987908),(863,33347178664),(864,8739490763428382),(869,25952075935),(871,127532),(875,53303467),(884,8777569684511394),(887,16655125669509),(888,4185192351450550822),(892,64084179),(896,122574),(897,32126883471),(898,32124522121),(899,16386971770940),(923,127661),(924,201485),(925,17212950832818),(927,25953123985),(930,13103239802446948),(934,8777776389260450),(937,65391317),(939,4957074903077),(942,59091651),(951,23380216818244),(953,58803758),(955,16241461893164),(956,9859949053882897),(961,13237654550507049),(964,32795613861),(968,4829585862192536068),(975,8847113526539938),(977,17213347703450),(984,13449173917031486),(992,10071468409634321),(994,31721605260),(995,10351841726713381),(996,22580321320),(997,204605),(999,121019),(1000,55939732),(1004,17074569463976),(1005,6838640511356036),(1006,14181890072719),(1010,207625),(1011,1025706676258529615366),(1013,11842739051140),(1016,207629),(1018,199439),(1019,207631),(1021,2784589848002070),(1023,217873),(1024,221969),(1025,2181820919266419214),(1029,21035958691349),(1030,2994940296313369),(1032,215833),(1034,8283611403474586),(1035,16249129632930),(1036,213789),(1039,221981),(1040,65399961),(1042,11839114910345),(1044,23129511976),(1045,221983),(1047,201509),(1048,8742042127146638),(1051,3753199043803634218),(1052,5316783586016496644),(1054,203559),(1058,217897),(1059,62770347),(1060,5119330611738457105),(1064,217903),(1068,25682597543),(1070,203571),(1071,16243745968780),(1072,215863),(1075,204601),(1077,11091820987079742),(1081,20493313791503),(1083,1108699679660351442441),(1085,14521590422153),(1087,10032021148561456),(1089,201541),(1092,207685),(1094,19352804368),(1096,7048439703020041),(1097,215881),(1098,217929),(1100,7516303143849202714),(1101,14182015098432),(1102,211791),(1104,217935),(1107,196437),(1108,9579570223389708),(1111,7444104811786046486),(1112,201589),(1113,20217631100425),(1114,6767926818665001),(1115,33480855193),(1116,31858448555),(1117,12806295212199),(1118,16311526971047),(1122,33484288183),(1125,33471153305),(1126,119525),(1128,7009610039469812233),(1130,9856644067895313),(1131,8351982845512337),(1132,8142874722520726),(1133,28506688165),(1134,62773927),(1135,32123213453),(1137,1750498381620848652),(1138,2996169743511343652),(1139,17211867346062),(1140,5119330199421596689),(1141,28238771871),(1143,16798200715432),(1144,17137102569105),(1145,1659510221278818836),(1146,12806291783231),(1147,4401717386933198893),(1148,6026877271229082641),(1150,12117487982637),(1151,6274522053375496),(1152,14594324342848),(1153,4439367835569164935),(1154,1144975072032787807147140),(1155,17143946896533),(1159,10488935200347663),(1161,61981379),(1163,31853726349),(1164,7256645486518799),(1165,1848031006930516845065),(1166,16386971754544),(1167,14592593963652),(1169,99982),(1170,23380213643801),(1172,28491950096),(1173,11969020128410137),(1175,4087236386372121),(1176,6731987746365065),(1179,9291426235685385),(1180,4295741645883209773),(1181,6768205732806190),(1182,16452050296461),(1185,8173787726254600),(1186,8319617181244068),(1190,2697482933075846384132),(1192,31854777999),(1193,17281662946454),(1195,10351839037902345),(1197,25682068111),(1198,26213949583),(1200,10103418664002056),(1201,31452124805),(1202,63553731),(1203,15417622195808),(1204,122597),(1205,8315629294608429),(1206,4256331288622159372),(1207,524930602805904386298886),(1210,65367705),(1211,121043),(1215,33611420826),(1217,7050432593597062),(1218,7434091262669337),(1220,28359862925),(1222,12526303899152),(1223,15348110280749),(1224,15417622183990),(1225,4087236379032089),(1227,16386947577868),(1230,2995146723179033),(1257,1625876452191730672140),(1284,7261744984531480),(1312,25949454481),(1313,7330053753970733),(1317,120987),(1321,15691842407049),(1327,29175148210),(1342,20080727443981),(1344,6238580965450381),(1360,3716535675418321423),(1365,211743),(1368,7048439722725912),(1373,2994939759442457),(1374,5922058382938758),(1375,8213862748890262),(1382,7258430177813007),(1386,4848197706489269252),(1408,16240626391589),(1416,125171),(1423,15415728427036),(1464,16042292241063),(1465,16035439779977),(1467,6555859303554600),(1475,3419213677212177),(1476,12806293366930),(1483,2182526809497419281),(1484,25948405905),(1499,63823590),(1510,1107159247667671765697690),(1512,3176526907431739439),(1513,59093152),(1515,128213),(1516,9856648229432337),(1517,127724),(1521,29974650408),(1539,65383099),(1547,9575172044759566),(1549,59093137),(1550,65389201),(1551,17074301002407),(1552,115413),(1553,4185333223974271023),(1557,19662099986969),(1558,1118157804029904973844),(1559,20432828440),(1563,1533796807164049945),(1567,15412521910288),(1568,19670831480345),(1569,33193800328),(1570,13835337804948),(1571,8527906587098770),(1573,25953123993),(1574,15413595652120),(1577,2996169743513440806),(1578,59081369),(1588,2291601445794934246038),(1592,62759567),(1593,31858451115),(1601,1102436881185352412123286),(1613,1774244517161117179423),(1614,7894105623395871),(1615,128173),(1625,2069500651668174559773),(1644,65126592),(1666,13288402138265),(1667,17074570515112),(1670,9859944751049745),(1672,15691170269837),(1674,16034767653517),(1676,8530729735639207),(1678,16041623494281),(1681,15348108695597),(1683,8530729332986023),(1685,16455287541928),(1686,2301023187115340825762),(1690,4439155484330061838),(1693,4402421487757457456),(1695,33065617046),(1699,6977933679333511),(1704,31320527015),(1705,4257390680574286350),(1707,8390129547567212),(1709,4257602202076471341),(1713,15973171958408),(1714,21244223109),(1717,4902734380209021448),(1719,83604),(1721,7048441742037636),(1723,7049060217328260),(1725,25009673869),(1728,1126370360317687118361),(1732,8847520201530020),(1734,31998155911),(1736,15418152484383),(1758,8314526829172761),(1765,5921439236297348),(1767,29173310630),(1769,14320814592645),(1771,53310635),(1773,8706852508228258),(1774,10877042236038),(1777,29976774697),(1779,16800081865892),(1781,17073757835401),(1783,31858448010),(1787,25949459104),(1790,29980456631),(1792,16860071664265),(1794,7893823229296159),(1798,13287871299742),(1804,6415673073933960),(1808,2291601657314299973782),(1813,12117890635819),(1817,969752721797568008708),(1821,738988346639628114956),(1823,4293417964945825288),(1837,1984404021099373068),(1847,1984368424414622225),(1853,16867739141282),(1856,13837221048980),(1862,4169151857939541654),(1870,31729721996),(1872,7473407698475140),(1880,16386429344305),(1884,11757088458169870),(1895,10104245042033684),(1897,2995146326817305),(1899,1659615777616837140),(1903,62772391),(1911,13081841052814),(1913,14588969297037),(1916,3752846776486359593),(1918,4511845852283745423),(1919,8174203805159465),(1924,4902736579635454472),(1931,65389264),(1936,33472999081),(1943,2127673134846066202),(1945,1750498385116020253),(1953,3357092140772245016),(1954,3482841708711917584),(1955,17279518606498),(1956,31998451398),(1958,33750616204),(1975,5992344015088137),(1988,49903267),(2034,6837678436326022),(2041,8812893115614370),(2050,54352529),(2079,13693736313703942),(2085,20080727443977),(2099,25953136288),(2113,65395429),(2115,28360124552),(2117,27019784839),(2118,10316036593176070),(2120,8777706860807330),(2121,30922330279),(2151,9432437528205828),(2179,8174891812573229),(2182,17205822317727),(2242,10280714513697284),(2244,17209720642187),(2245,213819),(2246,32800594445),(2247,19662508932637),(2248,30249678495),(2249,16661983364258),(2250,8812409389687450),(2251,147225),(2252,13217241003549),(2253,6274247175466504),(2255,54366862),(2256,59088585),(2258,33750622404),(2259,174877),(2261,213845),(2262,13834129845384),(2263,13833189533832),(2265,33733826186),(2266,25146769567),(2267,17131724417160),(2268,32138435755),(2269,30253354126),(2271,65389216),(2272,16935246204054),(2274,31858448015),(2276,4475677003494018184),(2277,11839786261130),(2279,147217),(2280,10351220562611727),(2281,14175577119366),(2283,65383065),(2284,27295045803),(2285,203557),(2286,8777703231672968),(2287,17140191681186),(2288,115401),(2289,26486067365),(2290,33479275153),(2293,1551072688359951),(2294,17132664728724),(2296,4439684908055109270),(2297,25550483114),(2298,23801450149),(2299,16317849112744),(2301,30255710879),(2302,201523),(2303,25028545501227),(2305,16930540704391),(2308,199467),(2309,31319215759),(2311,199463),(2312,62773993),(2313,146201),(2314,9893138809500692),(2315,25550483110),(2316,19662099985433),(2318,30914203279),(2319,32805857988),(2321,8812409389659277),(2322,2003119425784651268),(2323,27834524300),(2325,4293623424367744527),(2326,31452124815),(2327,19661701529105),(2328,16248726455458),(2329,2092913033848825864),(2331,125115),(2332,8777913827689634),(2334,125083),(2335,30255693969),(2336,29046938245),(2338,14679866991487508),(2339,4902736167184380433),(2341,16452047937679),(2342,59064465),(2343,8812754056600226),(2345,9857472864203286),(2346,65383060),(2348,127675),(2350,65398935),(2351,8531073871233186),(2352,9891283660206128),(2353,4259434681573413005),(2354,25550483098),(2355,5921439907648134),(2356,146193),(2357,19661164658202),(2358,16387099430029),(2360,17142341011592),(2361,11979542804607061),(2363,17209720665739),(2364,9857679023157780),(2365,4367839247170372770),(2366,109209),(2367,65661101),(2368,64054435),(2369,65400024),(2370,65384631),(2371,33484826777),(2372,64080549),(2375,31734472388),(2376,849633063622406318088),(2377,5912387943879447048),(2378,8626019841094166),(2380,3500503231660102790),(2381,127720),(2382,33481125529),(2384,16042560671909),(2385,9998206727893516),(2386,32138447566),(2387,2273154701721233337481),(2388,2199835731973388825),(2390,7367300252774537),(2391,31730015884),(2392,59091664),(2393,31998451342),(2394,2125490676725617083546),(2395,32132126375),(2396,24202299088921),(2397,13833189533831),(2398,10351428197436934),(2403,4184273421175365129),(2404,4185544539601449621),(2406,16864778488461),(2407,8601647832990882),(2408,11839114910340),(2409,19662099986966),(2410,19670830431773),(2412,16931750506150),(2413,17062862832152),(2415,15902170780814),(2418,8174478137776653),(2421,3068228997557279244),(2423,33347194024),(2424,31452124813),(2426,2291005065728112996873),(2427,32123213450),(2428,61965964),(2429,59093199),(2430,17144227934409),(2432,95917),(2433,33470901919),(2434,8175853869495859),(2436,25953917609),(2438,16309645560457),(2439,33481150168),(2440,4830008073718340106),(2441,28494080647),(2442,28494080651),(2443,7297072978272909),(2444,128229),(2445,13766481745545),(2447,16655125669525),(2448,16037454368400),(2449,62740135),(2450,23800651821),(2451,8739896604500495),(2452,25807602192),(2453,117445),(2454,23128252557),(2455,65383095),(2457,30914203275),(2458,31328406153),(2459,65383108),(2460,59060881),(2462,9575652810562568),(2463,18224102017540),(2464,10280714513697293),(2465,31856088719),(2466,14321487269511),(2468,8775843361131652),(2471,20072003291661),(2472,32122162831),(2474,33616382613),(2475,4829585860447179780),(2477,4494116164746171042),(2478,33737496747),(2479,47270111824),(2480,15489718388876),(2481,9293627406424585),(2483,7258857692535430),(2490,20080190573060),(2491,122591),(2492,6555859303554088),(2493,8178604278108836),(2494,24471752335),(2495,3500680253165605508),(2496,29968112265),(2497,20218434833935),(2501,30108873256),(2502,33344802856),(2503,25949450897),(2504,32122162822),(2505,7587727005261271560),(2506,10351839440555529),(2507,17072536469534),(2508,29976721449),(2509,8672216411097750),(2510,31049471626),(2511,13287999483022),(2512,14175577119369),(2514,20081801185813),(2516,5922471102452356),(2517,10312046829900804),(2518,31316856454),(2520,23801436809),(2524,62215821),(2526,114349),(2528,1589307898742986840708),(2529,32125833383),(2530,24471752329),(2531,30914203273),(2532,10492439491008010),(2534,16036109831814),(2536,4204719950711295108),(2537,31316856463),(2538,15691170269833),(2540,5280754788997532676),(2541,5279627789579062276),(2543,31317904009),(2544,5851883828957705),(2546,33476936866),(2547,33479296162),(2552,59063953),(2553,59081361),(2556,11704364718605),(2557,22279221418505),(2559,11839114382980),(2560,3608941878620525188),(2562,43514104329),(2563,20217633197577)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32274,get4 s32274 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32274 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x372d1ee3729f9a169a245372c5d21689f51176d2d61768dca16992d9372c5da88f85d27d245db17585da16a9f3536fc63e8744db31e1877239d9a3136adb225d54da32c58f61361c082412a781360c58622a81820f94d73025a5a1354c88a4064d13158a4228854cf33de979133bc03e00881c5333cf6a5a74cc72b38c0131accea35c481b348a78e2064c5b3168de28344c5b316a11e132a0c1316c4d2139a0b5314c7c255d48cf8449dda144a1311c6c2fe2e187190b1ccce24082c622986d61b388ce51398aa8df953231696f9233c6d61b38c5251e98aa2334c5324082c622786ce3148f668df97ed314c6ce314838a31a8f660fe8a46311a37e2a798110b1ccee3338cc624086d61b38c523d982c662a8c3e311a37e29b96fa55a980634497dd0b1cf6637a8c425e98c3e311a37e0518b3e55a98065f780f677a88fa9e198e28cd83e60b1988d33bccce33186d61b3947a33b947a31088cf30fa37e55b88ce6094cef5f896fe07389e64138ffe8f0980a62a982e55b4cd703d96f1334d47a3db9471333c6ce9c58cce1b38f6e39b981d333c6ce9c58e6e6094cc71b38c6b5f48f6e23aa37e5f24c679058799206c316206a35a35f42eb0ba8369317c3962084c5b3d98c3e233c14635f88cd314c6ce1b58c5251c8ad28df9475314c6d61b38f6e51e4c4f1829bcd2b4cf6651e4aab3d996fd270cd8276c490b2ff993d23ecc8e5db48ef5bba6f123acf925f348cf60280f64a1484710481220da43130c4a5751c7c71e39d483b2ed8aa91f8c89e10489010deca5a2978dda072837a3d847d72488edd1f1cbaa97d43b70ed88f11efd0fe42447bb48f87411e4c58e36b858a0e78c011dfc5e6270474b21692761d2887622397511d2d9365d1472b58a87ba5a3470b29c83e11c1c70655787be55a47071c197da1ec97fd1c1c7a21ef97dd1c0d4ee67081d25dc46ff33d860a5298a0e18291b68f1853a27646bf33085028c2469316c85ba6f8463b0169c6518bc2628e9462718998fa3df9929189cf7a3e198fd160cbb2273457b02c9166262805e41c457779b9e261fc9e4d15ce5a2006a3a515bc1ce401455f0e19d9e91741a70699e0d124c50282e41a7069a1f1121c652198a1f911fc61647e8041115c61a2b280410adde3e13aa279069c50285641572a789ea931a55d02dcbba462407301c8e1a3929d5501cdd6e38c9d51005cb462d28791004c07205586820638eee005801223a81a5004c0160048e2e6d7401302d807212481560ad845a4198f9600580121f6856e0694013004800200580b6055807212482b61168d9a41a8fe28e285960538456088a62206944570058e2e6c7444319087490adc0720058e2e7014157055807300582b601c892e0ad80b60058012000807241485fe1109d62757444300580b60ad8012000807241485fe1a08e3e6ab4073174807274b443f1769d250adc18e2fa82b6115440319087d50adc01200085fe10f8016069ce2e74b40b7004800206984020ad80b613184d66f6440302d84c61359bda02d84de135818e2fa845673c41a702d84d61769cfa16680b613684c613584c26f6a61a69040b702d81a61749c29069c1a602d818e2fa8ace110847e46d84022899c3626c850e689447f110818e0994443069801200082b717f8041069c0b66f084ee70840571138ad62b4805502dc0b60ad8d2211081a66fd444313b84f673c42b702d84c29e382b668785066f642b713b84f269041076f884ee73640b70418c6202d9a4a02d850673640b70048002041837202d84c2113818e2fa82b69998442690850a69984571008a29110cad22b6808a9bf42b70dc84c2141850e37c83a6174806a063873272f9cf211082b69e984026bf9cea05480ae3c8890a56a44032fa8ace46d89ae28943731138ad62b48d9a33d8cad041cd2204185061439cf1041cd220419a661429a41041cd2231d84c20048002022848217f8106757850a73e4107348801675840b702d8d226d5850a6d040b702d8c6268485066d040b71308ace1249b2a17284f613c9b56684a7a699a9ace6d381520888cda9d58469015cd9a93d401700580566d040170159cda00583a623a80b60048002113868222f818e38186262118056124859a1f68372041845620e840243844571318571041c1066f0845a4198f9623a88390dccd2e1c1874d041c4c29a8847d005c1060e9837211580b600480021a0818e1218626005448711388461d3870634b847f6f084f670d445717480b612480566bf8f223f684038eda69e6f6437301580b612485d200480021138402131845a41a8fe20dc9afd10fc5d2010440317486820639ada3c88fda41e84026fd843b1378ccd100c8463bb4373054a6ad041c05673640b70159cda01581067389b4200480021a08ace17483a6233837222f81626bf88fa0889e8a02d43731138da61009cf22b58ad211b847e32b8d2e70884de18e9625041c012000844e36984020159cf26d09cda17483a604185fe38f9cf9) (ReplayFast.packedGroup 6 0x2a79951234cc0e76b879e4bc92f623496fd1efc9ee5d790460e09032424415b3a8815a25e83ef3758f55056ce6e92c8a3a3a89e2e29b86c63038042066815a56c99420b48b7a2bb832224880ea03c80f65f8a3ba653415b010a4b23a88baa1b18c0e0fb92964a495c60e1884e1ef879e3c583e2056956d234cd6296743ef0b483ee9098ebd0ecd33a234838230383b240d90222de91e6236a4f11aae4b24108ed23b592ea664950a4fe93fe657882e07b8dd2213978e010a31e76b95560b390f224f86aa6084a2f53494c6769941d27bd75e8c7994124eca2e289893a27b4faf939873d3eaca9e7a44f972d991b28494ef39c98ff93afc97a3ea80412d8d4c68c794652c7d99257e99d661b98210fbcb7a0fb46ab1aa8b1d24fcb3a2d8893d397c6a21b194b529dca763f14d3f2a7a55d344e07284a8ae684f4c4b805a45687f4c137f0a08a194a085301c61a3974ba3390a2752c7c79e23c4a4b87c8e3687d4a3f0a88a2d265e4fe010499337b81d631b497b20d8041211c84625e8f7267f497b3df884707d99aa3d999ad06ec1ba3ed42f72e480f60bd477b0739ea10fcc1ce71d43c30b988450decbf63d241f73eb81f662a93da4f591963eb81f662a83c107dc37a2928c228f0a49a8df97a631192522cb897a07d8d1203d83f23e7a60228589fe010819a7b99d7a0518902241880a14da5d507dca4a0dea37e07d89790fcd6ce3d996d107dca4a0de8c462a78a6e5e98b6a92692528dfa3c21de899228f8f6667299e203d8de626581ca07581f60fc4a3f67399fe67980f6350a52644b8ae23bc8d9665549938df8c491dec37a292a49a4948c462a7a37e8f08a3e264998667899fe291877928fd97228f99bd292cfae2928ba23eb95ea5b2837a301977e2c799c64148bb29414c074f693d63a891e25ed8c062414b1f6608c126778b1e4948f966474b1f67e8f2a2c74c130bf8ff66474ba33eb83c334f99f50dec3c20de8ebe1f18d110dec3c20de804e2e8a3c2107840e5ad95da66f92525da81d2304904e3ff8d1278b8a6e2748fcf9808041344e3c23444ba33eb837a0f099c634f99f62ec93d63cd8f9e91ba6323708e921c8a47297e43c32e883c23af840e1f18c490f0cba227a837a3af841e1f1a5f64948b368dd81ca25e82fe03d8f3698092fe010837e0f0904e3ff8a9299e4d3f3d999f92e8cba292c83792e8cebe1038c4a25e8ebe10792520bf89925b399e267f8a760e08d3d264c9922e84ebf0de8fae292d9fa3d9a4b267d437b292a3c2107840e494837a65c95da5da8a3e66f87c6344d9ca3d999cd28fc77a29199cd0deca4a103841e8f08a3e2a789ea1f1a5f62cd897a0de8c4b344978125ec97a57b437b49482fe3128ebe0de8f66661437b0e28f2a22283793afd2523af8fce5b34c4b40496d128fca4a103804e3129e2e29b8a3e4b8a7cd28fc41e4948a3e56f95f25798a463e04a3f2ea804e28f93c29f34a3f0bf8b8e307894e28f4c4b292841e494840e41b95ee5e099e22a48b8e03d81d24068c4941bca4a1079252103897a2e88992344cf665e14ba33d999e5292cfae292977e1018fae67e92524f693d66608f6667d991e37a86a63a88e6e5ed8f4a0f880429ae8ba234450534f693d63b58ed28c997b5292cfae57a96ca66083be10999fa3ca8a4a6778b1f8028042954991d292d882415922241391422228f2a0bf8de63d88b1e647a5523fd81da01099c62928dd606f8ab62788a25406ce1e265ca922538c6e44f914644990022658e5209450136738f96649500f1eb9e5d402c8a623f43230c88fdf93482553f3d9ca3e599213ebcfa63db96d13e9cfae3f38fde3e950070ff8d953f9c3fe2414fdf40192ea3f74fdb0e191d13f3cfae4028fa63f68fe64018f9a3a88e6e21288a63d280423f38f266c0500b3e98fae3f7cfde401cf7a3db99fd3f7cfde3db99553f7cfe61f697b63a88dd645c83e2010a42220c8fdd3f9cf6e6494fdf1f68876158a22e83a88c223d83de3bba1fd3f6cf6e57c42bb2ad82b93f1c1da75c4faf3f18fad3f4ca6a0134fcf3db97853f1cf764804f9b3a8a4ba3e641af06ba5313ebcf8666b4fab06683213e9cf6e3de998a92c99fd3e6ceda9428ea25ed83e223f879a2eca1065b84a7b18386e1264ca7a264483b04a88393e5ca92073a48e8e78c1125bc7821e1896d3e4ca129584e8f3a68f553a1d06e3a385ae3a14e8f3a3a1ad3dac4122414f230a089053c6cb362ce8d393bbe2421929ff93b7dec6762833a7d54ec33cd88253a3d06e168a18d3a1e236167a27539dce6239d85ae171a0dd39de0b2168a0ad398e0ba83a859e8424a5b246891e296804d397c0422b2caca3978e6216885d685f4e6386585be8594e5f2b296021789ab5176c5da0104e4b64e974a5d5887e5e34e3f3cda6b938ed2c612048730bf924a45288fe5558871389d1729ae8f4d381ccda9124d8f3ad8f55012cd8e3f34027009804a0bc9add37cc89a57e4dab36a9b225cd88865e34de320c925d)) (q (ReplayFast.packedGroup 6 0x46688d544bd49695a512710aa109445c4ce78f510b38da27929dca767d650ff08ba01543ed63e58c4f7759e96823dd967143cd52e03d96bd0d6c3660d68b6543ac4461138455438cf8a06f91bd3a3c44e3698e8d437cd16423414300b801e050419315588fe064890513dc4f613184de86c44f785684f687c4eab68a84823aa83e1436c59a1624e473918f3f396a2e136fce46394a2ed18ccea6010462b34b8c61090c2427fe862a7fb424318c8dbd08dc24208d9f8908ccf3e79d823276a50ab1528d2e9bd4fab42aa27e384a281192c08a9d4432b0ca8795081d6063ce942d036cfaa2cda5f5034c20603480d9031c0c604d835a241461f0049aa908ac64a87e863e811422308a9d960889da9176c61e176422b08a82367ac50d33a6a4723c78b3634e50cb04f81462ee9205143c50e136a1f1034c0d208144d71359e55141c50687850c7904800d3bbceee79e85068aa4eef143850a79546373bb863618ca04513cc4f277d850e86c44f313d84f279e50b747284f21319e0d217e2c6217a135192c6421929fed3abc9863ab4f3f090822a80e45931138f3e16450ab39190a738ba2f9427c4368b5509336485f6421d1723cd879141bc64e414c75e123504b369902940ec0ae08b81e540dd83e348852e1128cde366917a6939aa21c9ce9a1c945639168c9e3268c8a31e8dae22a8262113816e1b9880a1588902071801a05d502b17ca5e1406c5329e94ffb0308ff93fdc9c63fd428b0328532020828a9e849f727d8df9404ccf618294a53fec27204f4ff7345853e9504fdf509951203d9635067c152087819d3f4ca528dc4fc70209b951bbc59a1bb4faf3af8de637a9675374cfae37a8dd13ebd9ee37b992d3e9d4ae03f9469335c0f23354f473ce943e076942d3cec1ce07496753c5d61a35096113afd68237b96c5186c61a4a29bae40a4ebb7ae9eea2b99ef53a9c00a84d43b784d83b682e4e5f020a801374cde66444d8f6f18f9535be1ba7e585b28904d4f5f286a651c4c4f07392312e7cd4a7784b7b37a8de663d4b6384e865683a4b1f13da0b92bbdd0235b4a7778f821e8054a2f35380fa14549fb11b854925ec01e25e49f33bfa221049cf7e04949ef41183a692249a7989957925ec9f2750493f27a86b695a493703d80fa55b48f329689f9234c25e968477f054877d1afc0621af471f3ce871d21ac25a412485f09a9261216cc0e495427f09fa495213cbb626948373a78b9d065c17a065482f13891a11e8cdee8be43473dc95fd056e64e5ce81d65dd412705681260d188451e3cdd6363434761083451adcc263b8a3e11acc6d20104423246891e3f4439329988450d1c15a10841ef8aca21e198a029056c15a8eb81ed056c346056812607b83922eaa4b21ac882e25e93824e1a3bd1ace3ca4949e2e29b8baa3dc90424f993e23b58ed2374804297d86b267941ef0d1a37e2ea815a07b43933dc97850d1c1260e486b63dda4b20d146b73e983911aacb5293f84527a343930e4a4b23dc83450e4cf7267e415b049839205686aa3ae8e9e78b86b61b1c45294046b799b8e9e3a99a591aaca3a92c8c424949e2e3dc995657c998a1b1884e1e8830220b88f243e90225ec8ab26734323258a375056cf7204983220d181590c8c1260c88159158cf3e1e343933dc8391157d8f237b997d0ecca5e0134393049839205683220d1e4aa0b3893693ea65e39b804220d8f8657e9992675995e1e8884e2e386b693083450c8cc2a0e58f363d1415b3e999f9049cf720568322049869e15883b299c8bae5e4950e64c886a413a3c297d91421aa99d9049cf7215888c60c8815a0eca6720498a6e5e4950e15799310eccf720c8815a5e483b257f4323216856231088d23dc85628f0815a3978c0e66595fe54399da0e1882e0b48b7a2bb80f62a488de21789220c88e7a8c68041234c5620568c422168e5e8f0a60225e80423dc885f57f950e67682d206680f62a48321216e7e215846ab29d99f11a8cfae1d0469f0e083865d64563056842323199b10ecc2d20ec43b71799ee507bc8c660d8421056c1ee05683b5157c382157869d0edc5623dc90423b48ed628ea4b22168ea28f283b649a8b6252e94d24999046374a31601087f63c99fe50edc6c60ed45638df88c660e8421056c1ee3dca4b228e8392310815a28b455f0668fcd07bcf862348c0e07b8f723a888c664b978e92c999220b86aa92e821a157842e0b3a3d907bc8d23dc8ea22ee88c64fe992e4ff86a207b950a9428f166578ed63b4885e37480421b9819a92c999222c85627d79af688048d392c88d23dc8ea23e1995e4ff93fa2b7a50a0f88bb22c78d62356a59d234cf723e195fa769999122dcdae47547bf3f78fd90edcea292c904294d8ed60ed882e3d2919a4e593927a343b74108ed2310a4b228e885a23188b63a883b601097b6313a26d0edd0423b48ed63a8a4ba310a4b228e885a94d9e2e29b8c0e06687be0e18fda0ed903a3ff825603aa36e0b388d25d386b2) (ReplayFast.packedGroup 6 0x86d84c28f5449716585421649e7e14ea1b6018a2ae7499d2a130859a197824a026a2d63368496416906a907911224a89828b885623fea23e4aba2f9197c59219787170a3a135197c59281085961509e7e14ea1b6018a2ae130865e88f8e4619488c63a98715197d04a26da2fa026a7068b59076336905e1254593165854214e859201086ce1b48e1219786222d780b239090523f4a1ba0108fd28ac86d21b384c20d29066433a13a4ad84328b2833266c88da1d78eea1f44fd33458fd1414c53a18890de4a14e431888e1216584c2390843210b83320ef905286e9fda7c28d168dc8152087926e28c81e30788fea3ef50530cc8e1216584c246790de4cb821e8114e43280a0ba0d2906a3f880627f3a19e7b94b5f4379e81197ce12390859616480421b486ce150853a13085f22d7910a02c906e00da1ba8ac834a84e905a4ada41e19790528b240371b48d1600d506f02c8e4214e84c288da2a686b834a416a41e4ce92b641ba2bd442ddf679d9e822848a5279c90cb2bf8ac12d7ce4216584c243280b24cf8d164458a12442843210b830e47692726f8a1aa7f6a16e0198b5e3ef83d949cc0b2018834a416906a3f283da6c18b5e00051db52583f5467c0629ed8349442c4c283a9fce442a0b9450d4aa049942d445e23680ea1ae442cb5e4168349432ddf676a9e2679d8b5e284905a10d9e71359cd5a3588ce37a3993d280dee60879fcd27dc9f67e2821e80e49f708e822e7ac4037294804e2b08036359a46124cd19e4ad9dd90f6c43210b83320f6810e25c8ac229389f5164c59614e85921888e124379271164c59a165853a3908e121648932412930e74b856124cc59a4508ffa49d4593165853a1508e124328dba16684c2442904a05b9286108a1ba0a58a1228080628e5a2da829a09641a911224a893225ca3022b08ce229a8d1e1648f4d442c59614e854238490ca39084c216d91420a58e462318ea6495871748a87164cd50cb498904a7a04ffb0a58a5215c4e4716686e52e8ce462e8a27d090c2425e84f0f7279c9a3fe45971658f0e36fcdbe442a27d3c3d7b61658faa345a5dd3c2cf0a3c390c9131c4c686250cb95390c90adc2b613784da79e450787685067834ffb0d6a109135cffa13684d53fede3e138a261131c4ca131a2613fdd0b6445a18926bd4a633f8f5526ac08a3fd89c62b0813e3fe9b191fbd4a69ef8cfe0f84633138a2ad165c7ee18c8f5616589aa64f9e9a3ad91b62a689ae380930126ac59618ca3c67a68f4d165cf561fb934618c862211391da1b5993e980a5f23cc9e9a165801e4d7a6564afa71a3a7a47225189aa26b8f1d4d7c9b298d535b29a8ac1476c04218c87ee47686e14d5e1f6390a1ed4d4ddda7b9823a84b47ef18c87ee1fa993d1fbc6321fb86321888dae289534b82ea0d6132a1114b5cdae380908e22f92d54d1cf563a899b14d0e13238da1354cfc4863ddcf7604999023db98f94cee12e390a1354acdf26783823a87b463318c85f23eccf9e6bd46333ec81be18c8fb33d5933a3d586e21818ea24ac92d23ec84d14cecea29c650fb43e81265fe8f6e600533702c875e123907e1f2d0ce1f2533303799054acd2b24c0532b45b8f1e2ec81454c5ccea69552f74bd8a494c0d2f24c0530f74a8e1274c530b4c29cd94c0e2ee384a2f14acd2866f592b14bdd84638da23e194a0414bcce1e38da2f94b9c4ca8ab52e377ca2a516de21e8ab85b686652db52d8f7a52c52d734a8a5d4b1c65288f52bf4af98a687852bf4af84ce9f0a1994afddf61329e554acd2b2384a1b687d84ce79f52b387ea1ba1339e814aad2aa8b88e368b752ab3908e4e8bb52874a1a2e6384a2e14a1ce2a390a2f94a0c9ea9a2519f789864e79b44d346784d28aa84ca86c527f86684ce878527786e85b6890512331d84b5089de76765822676a466b8bea1f619aa2c53e9d1223e9940d18bc0d618b52678bba23a1709f8d495d266495477f8bba1b21df9f8d32dccb6330a1b549ad1ca8bb46330a38631499d2667fb864e7fe5267199865a874526377d9e7e16d9e25495e03287a865288b44d3134919d450d1428b8524f493a1b277d8512866524f49384fa13f9e79493e2aa1409e5548ce2f288e866280f522b88ba1a616da2c5134c4e6134a1992dfcb7e7c9520712c84ae31d801a12052037e59f261959f3547ec48647bc65e4ad8b61468de7a963a03d069d1a206951e78bc866e80f45e78109eb21799fd9476c2a60ed51d712b84b200ba739464cb7e46485e68be866e8105167459a1f5474d13e87d51cb86c85b688e51a346884d213a9df546fdfda16d9ff9469de267a0866276a51a386c9e7a133a1f12d8cb62835465f468865e87e864e89051a388ba2ca195a1e9467e1f285684fe878465f19a865e874519386e866e7f651677c985e68564b7f7e5866e7ac46231888b7d3a9c8f63a94487121a1fa87486627fb44874598486195a045459e24219b9ff9450e23616da1ad44fe15a16da1d1235cf2e))) (q (q (ReplayFast.packedGroup 6 0x2d3886e2719a3a210a3ee34683592bfdc2a6f884ca7364a773dea5b5294cf6e3de950d293ce9a8484a4b61f9505131c4c68764a03090825e2d844f7876a1fe195a2810f5c4f687683d689e49f73fd90b687648c74cf91ee3dd486f3378b4e21b48b387ea1ba132a2b121bc9c627f9359210c9c6956475f097875d1f4ccea1f2c65a6a8477f3c8834908cc01a022a75a13c403700d823234b844a4b48dfa327a46118dc636312475f03583de6ee44f33bba27a898851278f434b13ca18a78f850289e42330d28fa9041cd8e0419c9904cc23204c9e3d19aca02776434b00d834a9918669089c9f6089465b348a75a0389331164cd22977442b10aa13512dc5128ab434b00d866a0d286221478d2e12d803a1128f5633fa461124e6923c7448f5298c76318434b0d287160d28036123859a181a1b612484c214b852a1b3a2ee79f86be018906a3f293024aa927a81085922618627284a2d5164c0ae043833210ca135124c34a123860686d859a00d866a3829e7e189875e8bb8a121408eae8b5448f0d2803612386e6189a2ee1b8851e010859634b84be16d8f0213088c61d48e0a79f92aa284a2d6a0287ca443448f00d86e214b930102dcf0a02d434b00d834a19a848e1b682961d7448f00d84921478606123449300d866a38285920d284921b3a6a29e1875e2848e3688e9e7a80f924e0b1a71a23da53a938a2c21968fa51d7cd2e12d92823804493164804238d91c9123c48e688802e448434b164803619a84920d2927a4aa44930a592a90f6c492776434b00d866a3828d2e16486ea1b984c2147859a4aa8e36747a1b288e9e7a80f80620d28d8a02b905a41aa4123f2886e8b083da84c466b1649301193e53a45b84bd124c49284c459300d8592189c52e905861b4b48e028cf9a55165c01a9ff459300da4161088d22112902d115c59a1b7406706f804100dc0360198f8a17690ea3ea8dbe3458da633a8722329a461088c22229d41930598191019d7b600d8dbe019934600d859614f845605b80822418282071853e15fd4963d3a6022fb8be2186406700d8596155803643a85960198cea15f8faa345a3922a6804e918457f00d8ba110bc16e17e894104cd0fe89d4067165854600dc036292803601992aa0a99341019c036165806604c86ce4c08f9e0ee4133019803616592aa4c098e24c086e617b859a41284c210b81328bb9f92810a1b632d80ba199a6828b1905a907a57a1d4a2ae1d6a29e1ff88b104cd3021b985ee166904a1308e3680f9f8e86c815253e806e41a8fe204c81a110bd3022a986263a38d0610ba2ee7e4a04286d8cb602ea11a9a0442f38da03e7e3a1b202ea11a53e41331309d1e748a03e7e391e61dfa132087a2de10c842e79e81320c383662b08a4e2d98d26423406700d80664aa98e24c04563158864e7cd823a88d45638af823a7e040671658066188853600d85621b3804249992f638d9f928109e7e08788d9158c596019862214d80364bd857e7e4a0421589e7d15fc62214d8e36164a03e7e385630879141053c6527cd406700d8596019814e1b385724aa8a524c0414f0198166123803616584c2053a1b64aa93022848a521b9a2d62b0859a2bf414f16580360198e36059814e123c606250414f130926a86c92aa4c08a1229490ca8b4406700d859613080668bba23e8108d0a8e89076441814e88fa2ee342a0428e89076417a1b64aa8a128b5807e9ba414f14d9e7ea02a2d628492a9019ce3600d859615886ce19a853616480b2250814e01088c6130a23a611a2aa36292aa36e8a128b48066236a13223da2c21d7848e41d907e2109106433857e24aa60a03da29a1f4873207a466b1b3804238d9269158c56218186e5164ce3679e456300d859638d84c249aa23a80fa3d686c44971cc8f55078c66619ba2ca74c880900dc59614e81e200d86d201091660a3a0d500dc1e2158849600d85923f4935500dc5960788562125853a87d913e010859200d9355164c1e287d8e1287e456316581e214e86ce01091663ec91d1125c59615081e27839fee02ba1f614e8496391804217c8e41125c5427839fee02b853a856806270aa1f6130913e8748d7a057905a41aa4123f290e69e4a1fa4958d164d583da83541e3165853a12586224378596164854279f853a12586227e4856201086ce1b481e2113a1364ad866a2a98d6618941e302c84c2810821e2d78d168dc8a3284d821e054843210b83320ef81e249b4b5f810a2fa19b88d9158c59614e84961648b5e1584d0f09da1352d7c6224379286179c2a684d4563166859614e8496188844e1649f921509e7e7499d2a158a45a36b8c7a3228c9e17948db44694b1179dd2674a912d158c59a14e862211385e60878dae1588aa64b68d5a358912d158d0de464449716585421649e7e02c853a86d80628ab84c212580421b386d217ca23e158a042236a2e228480364a6a2fa4168d0e195a07d236e1364ada2c6236864e52a8a9663e465f8b192b684d4563) (ReplayFast.packedGroup 6 0x2418a4a010868a3c38425064c1920968c6215340bf05399b206980360508d9207e82b613588fe241a6ee3808dfa2f68d2a34982429dc85fe4b58dae163858a2a8a33e02f880a964861e3c344d70ad814e15281a50d6cf424bf41fb05381a605080361558d92345906237d414f66c81a600d814236486ce1b680429088e0237e8bda2928d2a053a68663881fa4048d724ac935224c88f615841fb05081a666c80361b380429088e022f686da2928d9237e8d2a05398e29a189ea3498c96324a6ee13580c221a8a221a4808e271835a05d813a28189ba4a981fa10944d705081a600da422154414f27aa6ee8cf8a5e285814e404866a23d92564249c2a6c18666742414f9bb814e06686da1b38552135909297b83ba6c19d1e02f98960738f15135ca02495414f7c99aaa7ac909205344d31348e5a393a279134e276394a2dd121c22204cca1604c43d700d8dd61b841a7069a5360adc0369088141069c0360509a0e9c681a60f58cf60ad808a3758481069e71a66c9a0e36484861b58e0237e89622a889ea297a62e09ba44e8f181a5121e71a68386e218284d10ecc90609a8555078c91a24783b1061cd9a4214143050850e078848600da6861088142366844e13586da46b8186134a719078c48600da6861088142366844e061803612185f645c8f360d4818236b8d9a40a80429a18a4a2f68b7e06691ce13da1fa74b81e281144f737a8ebd135c48600da6861088142366844e66c8187841818508fe6525378f72542422b17f8cf608f40bf00b80bd061d0d20f8414300d8486366844e337814217f84d616380460618b5e2d341871218036050818636685fe163817a13d8f362f6822a7279c9a1e444f7121803605085fe45c44d717f823f3668e39061c48600d814217f8cde366853a38e414300d8dd600d8486050823e9dc8d9a0109a4617288fe1638186202858908fc23e00d848615085f69d884d60a88e2636ba46e288a66a26f8e9e35f44d7121823e00d85f65b944c72278589050c03637599b208f8036337848613d8d5a3558ed641081420d4423f135854600d8dd6121823e13589f619080369dc8ba213180426918a0e27fa66e1728d9a2418412163801e00f81820bc8c02236cf421d345cb6f89c9a1729aa9131c0363348dd613148c73298721190c4d627d854643e44f7366844e2d78721135c23e00d8cde1218d9a11385f69a184222d78cae29c8d5634784d613d89fe29a8ac20a98e264af89022bf86422029c2a6c1866e74b46435f19d3113dc0361218d9a17d902a3898dae0d4980e288801e25144d7121844e00d8d9a08f85f62d7a6861088a721b7423f08f89f6151a71908fd9b200d8cde1218d9a11385f69a1842213584f627f823e1b68bda38983523cd81824738ac2357979a70b9d3219b9b0913dc22629286da08f44d700da772121423f4afa71908dc4d608fa27608d9e7508fc23a08f9e3d135df5a08d9d95131cd9a9dc858e05e8221121c48694d803613184d6375a7bd135c48694d803637584d61218d5a131853a00d80422d788da1908aa5135c8c635884f613589062e8827a0908afd358c8c600d8dd600d84c648b84f61218cf60108482190809e2418ea223fa4ba03ba36e10948c700d84c648b84f61218cf618284828f18ea2027a66e07d88c61b882a634448c73a88cb5124c08a12444f712188c694d42b70ad84f68764d073758035231c036375848600d84c69ef8b5e2318d5a33d844634148c723184d643e4d1b0498f723e196d932dc37a28848db1118a16346450f14388d9318c55648b48db8a08e1e89e450f38b8e528bc44f70ad850d121ccb612199b231884f6241827a2364d1b296a325341cdc21c84cb712184c600d8c6232d8dd601086422f644f712184f62f64cb700d8096184a5a1143c50e78345077b39f862b99f99135c4d6141464313d920216986412d9d89a57d44872d984862f64c4b18286e52f8c60a1b841bf06f847d236cbe223641bf06f8c49318c2422f6464387486428904c4b3988041294cc4a11f4a4b2948a492e8cbe22e844c7131847e00d8c4b3758a160108e862f8ce2a396a2812e8e276236ce2e8b944c713188da1b688c5280c8f627148db131803623186ce2368a022d991ee2a9e1062a98b5e3708ee62d3c70a29c90d1280c4862f6804235b84c600d8b5e37088b21218bda1088ee629c48db13180362368b662808a1600d88c62d98d5a1b38a5a2d78b4d2d9d1ee2f648db00d8a1613184c200d8a1a2d984862f680362d78dc22d884862f6842229c88da2a5934d2d9e1ee86ba2e680ea2ce01f8e052d8ce4e38aa2f11a4c0021a49aa92d7ce925884b4f996a325280c5522d6a4da9d044c71318b4e11f8b5e2808afd2d7cb4e1318afe13d8afe1a98cd12d3c4c647e8aff5f28f6e5f448b3387886f86c9f8e16ca239210e1a688b85b27e044c721088b238b84c5210c86e21049c79fc9ee521bd2be0a69349210c4d24af80364d28afe22c884238a92e1210ccde)) (q (ReplayFast.packedGroup 6 0x2d803a00d80569a180be90580d611286da1b3804203191ba153862e6ee8a16309a4da0c988a63738a5a2cd8b42240817624f40c701586ce01080be02d803a00da68690580d60ea84be34d854e936862d02dc0be00e805600d80b6147860a1b740b7147860a4818cf6120801e48ba3c603586e209da44e3658215015c0be015803a00d80e2031813290e8c9232880d69d6a6fa66c90fa02da53a11fa38a050826a0ad41438da8232449413390e8d32035a75a12499b1031e43a9be80d6241826a55e814234c8d3631d922e022a7aa1929ae603183663c3a77a1879d1902dc25a3f1844a43d80829c081320c580b694e41330968fc645b84b9038c0be015803a035a75a038805613c90f9038c0e202f803a01580d600da43a9bea75a34c85560f8900a3c78f4205f8201038c0be00e80569a8890609e8ba1015c0be00e8056038852205099b1038c05666c813202f803a03581926ee80e24029c31064c03a04c825e00da77203881bd04cc05666c803a02f8036038847e8e280d61da834d038c03602f852646e850d015c0be038813214c8036015850d050c8fe06589061d7847d04cc0be038853200e827213440e300e80e270c80be129855a00da106112a4222948d9a8e287222318725038c3de02f403b02f803a04c852a3828422032a75a328803640480e21b885f60ada71a2f6835a48c84fe07b413302f803a03281329e3a75a34b850d04cc13266c803a02f88fe151852204c80362f68636366a77242c87423d08dd62f781f904cc0be00e80ca038803604ca78e328a75a32482b504cc0be00e853294d4057032853219383e2148844a3648d2e42a8e9a790802a04e403b00e80e202f80360158592292813229e8036038803a01580be1648a4a0d2a71904cc2221b883da9c6405700e80be00d805604c852e46e8a169dc85522f64133015854600da77200e80e218d81324b640570388036015819202f8056147852e038844a00d86ce01085461088142089866a46888f627f8a0e069917a0d48f3691b818247392fe2078ac239a895a8c941a73878d6d050c03a0388a49015c03a0388222292403b03880be00d803a01586ea4918f7608f84f6088a77218d405700e80e200d8056050860e1b94143050803a08a84d1050c236015403b0388036015814229e803602f8056050803a28584d1050c05603880be00d81420ec91ba2d884d68b7414300da1069dc80e202f844a348852e23f890628581e212181a63648141121c0ee9088635015c03601580e202f803a12184d21b8860a089924e334448700d80be03880560ec803b337a75a00e8dc212343b30ec8a0e93843b32d68ac237089fe76f8a69015c03602f80e294d844a348852e1498d6a11f8d9a015848607883b1121cac23758c2606143db182924d0adc44a84182b691c93290d2c22248b834908ac0be14c852e00d80e2121823d069c42202f80363378d22038844a3708141041d24e9c640e300d80be069810608a91ba0a58286038828e9dc922e0f685522bf40e33488cde9d68d7660f80e22868581041c22a00da772069922e02f924613d86363dd8afe2f6877e3488cde9d69aa235d80de3b68bb204142332c7a13108ac22a151842206980be00d823266c90fa84186de3dd85f61828dc607b848e48c84fe0d6c35a86e448f1128d2235d8bb2293423308a854606980be00d86d6010823260fa71a2f6848e46b917a475924e0a6a0cd123d23207b851213f91a61238d6e0d6dfda198a16d08cc22a1b5854610880be00d82321128d9a40d835236b81820d6423302f81a608a86d61318036841804208c8692158865a94d45636f9885271744c72f2a53508cc22a1b5804215181a602f9aa2481854d08ac23206990fa66c80361518f7618d822a36680be9cc84c60f88f4207e44c784184221128d2235d8bb22938dc6366a50a158423323f854606980be00d8dc2375823213191d508cc8fe10880be112803618d847e2f68afe33d82321208dc694d8ea23489aa27a38db1158c47e120801a9e6850d155c4f29c6455348c84d72d88e1e8b941a7135855202f852e0a38296069455313586d201086da02f852e147844a00d8546108854e366858e36b818266c835b84183e291c835a3c7454f22c8d6d152dffa16c9fd9151c0be46e8035135c03602f924613d84d69dc86363dd89060a48ba1135c03602f924613d84d62f68636366854a3418545152c52614344d700d80be49184f61528c8a135454b00d80be0f7847e3758547010858a6918f3607e44f71128d9234b92d223e8cad135c44a1088b5e8c943df149a5350eccb5e3a687090adce9a0f842431948b0108dca1600d41fb11f8dd601085ca1e441a784c8e4e84b414f33b83a1050ccae91c8e92943842502fc14200d8d9237e8c9632488fa02f814e069419337586e5053cea21c240bf069803605099b205380be90883b200d81a666c814e02f81429088e022958d9237e8d2606498e22f68a4a08d88fe24183de37599b2) (ReplayFast.packedGroup 6 0x5498f6e54b457b37c9545158d44a3d99445156c69a1b094b1155ca762d945535908f66591454f55a8f6655b45473d9941d14cd42250c942e512943e3d18a8112ccad251d40df12c84ae1918d3298980de8e04527528889a516450f60780a259044f713496de3db96d5134cf7a3d996d9131cf66553448f3d995a50bbd2ba49142cb491827a12340a305880a213183e20b281f62db8c0a30b8a969af917e46095568d582ee12489e62f644c702883aa13181f60b280a230b835a0108c2e2f6a45e41195568d5917e9af8a6e375993e3d58bf639e87d628744c702881620f8cf6e33c437b94383e2466a471028e4b205880a23a8a5364ba86c641084d246688c23b488fe98f84c66f340a330b81620b2821a1098ea294d97b613d89020dea422230a50a4838b362ec82c248f9de66b280a229a8ac228844d34ba88c213444f73a8a5365ed874e241853a2f844c71318b09134cbba3a8a5365eda5061d3874623f919a3b4860a2f1436f1eb86961228a2d0b2c4d230b82ca29242ef1c3889e90ba3e61a8a3ea23f42cb134836e07d8b6e3db82ee0f084120b287e2240890621286821b6849230ba71a2f6848a0588f7a33c94020e0a4d6799904e29b8e2a29f8a8a428867e67c99da07288f218688390bbc16233c83823de95fe64c8016124a4d6411a3560bb924913ac4823aca511005c70e2279bfa8f9876a005803a3e744d702280861d344d392c836d12fc45211186a10dbc36e0ea81f62db8c2e3db93924e5a5365ed8ea20de8b5e92f84d212f919657144bf058975e12f994279998f1134ca6e29f8a8a65f895665e44bf3a881625d7918a3e68bb2212997a2a287190dbcc2e0d6804207d8c2e3db8f7a0db8e6e29286d69c78a7621c8e7a0fb436f0588e6e5e441630db816230b99b10dbe4b20db44bb26499010dbc36e0588f6e049996d123cc923278dfa29644873a886c50dbc16230b80368cc8c2e0588485082d1520da416305898960ff830e30b848e086836e13d86ce360804200d819a20c83aa08287ee361a5d50dbc4d603b84be123821a12e81620ff830e30a8c2e0db81f613aa78a13d86e20b1850e181849200d848a13184d27b6450f316833e6e29b661329b6d13dcfe605844eb08698960ff830e0daa35a0b38d7e3f986e20b184c631684b23239bce2a58cf90cfc33e35f44d705883fe240433f0cf831a21344d30e9a065123c4be30b848e29244c71ce8f11123c16262584be0ff948230b848e0ea44bf12e816262583fe2ee820a241a5065ed8ea23b490126f344bb4018161124cf6e3de9961123c35a01043ab3db83a9094c6ce4024163094816230b848739b99b1058c25230b99b292c8126094816230b803620c84633db996d0f3c6a60f3425330b825109cc21a09c444b14987d1053c16a05344230258ea9064c7b6064419f016819d0f7e5f224e43db2069aa10bdca920bd43d713a86390ecc4ea15e42b704982b50eacf7a665436711e874e02486150d3c46e1b38dd66c4993d0d0cdc21c242530ec83da00d8f7a3db83aa09483660f7a6023028a9695c918e400918640886a62e18e6e65899965c38302609846e1b383d600c834e03a82560e983410f7ce6e29243670ea8f6e3de80362e18c0a010868e20c83de2a5836695c81ca46390026b580f603c842222883963cd9dde2088b4a22d442366597f21be99790f7ca4a5348ea25eda4ba22883963cd9dde2989df9094cf6e3de8036302846298188a60c9900a6658a4a1a088322a598ca95ca612463982640082510eacf6e2e18c0a03b8bda52e8ea2981a4ba2a588fe0ea8c161a0836663c81ca777425303c8252072890a0fd43db3de8e7e478840600d8f6e665883252098c90ecc3da29d8f6e3a8a5364a492960ec941e92e919a2a5883607d8b6e9af918240c83de39b95910f7cc0a3f6836657181ca9cf43db39f91e229d43d711b87da0e197120b391c60638dd642f43cf1b095510ecd5a61a9941d0ead84a63794ba984970e5f44367302819a2a58c310d6c83200d41838ec917216285866bd818228a8c7a0078cc625141f327a8aa274e81f206b434b58781265d9426f21f8ece3ca8dea09b41a71ae80f62a481a50d1d24a07d42b71ca879e1e99641004da060049a3509cc33203c8fdd09bd0d61fd426b0d195cd096cf6658742376678f6666642332668f5e0f3422b1a98dee73742273d995c5085cf725b741fb4c19ba5033c0ce8dd41ef69fa6fe0ca41bf2a19e11069c19a1ef4197535812650e41930cc916a1ea994505fd6de5a8888a58641432de9135041c10655241330bf838230382d290aa4a5041d5fe22295c103eca9203d86e679140e345a8705035c0d603c80fa57740d753a80fe50640c797a956902fc93660240b7262a7b21af40570159f4208b9ea9015c21e08ea00100ec5f6061403702f803a015803609b852a0f5403701580c602d803a00da68637580421b9826209d89c5031c0b600e805602fa416031810602f805600ea41694d40c7)))) (q (q (q (ReplayFast.packedGroup 6 0x72420b1e38dd600198aa009a60223f88c205882ee9de8f563d3857e3ac9e8e11e87323b88209094d6a25b7862e0e2967d082cbf62fba3c2055872646d8c367a6896e06c8329072c00662a824615894620be9419058c00662a824698089060b1890230f9c1a6fb80d60518d7e7759de213984fe7729dc61dc85ee47f8645001c246980820a1df84f60589a026638f2a2f68dea001888636582529c683fe15580f20fb8e7a3ad86e607d4007091820a13d81626808bda37aa6026638f2a1ee887e3b380060ff85560728f624538345072da021ee8ece663887e3ca8dea3d8921643086aa219a719001c24608284f60589a023b3a602663887e3ca803624182c62408682001848a37a8f624849216486a35643090a2219867e19d855607287e693e830e1db81f60f98b1a303838e525a47a1828e9662386a1082c246980a77a0968a4a13d83e22f682ee1a78c1e073820a109a4fa0c581f60288ac63039a024fa93f266393ee36a8f2a0fe8bd62918dea1a99132415a35667a8dd664f890a19e89e24888f562fb856a1598f6239e8eb295a86b62448b163b28ec62ed8c722ba8926674420b0f88a4a2f681ce980824613d869e00d8906240868221283ca411904e415a3563ff92220fb8e7a3ad834607d80a21558c0e680998e0828af23ca8dea368425b091a60213d83e21ee8616706842693e80a26808f2a2158dea2f6424f513942621c9409091e6020d3824e62aa6029de82468fd840e2cb8b3a2cf8b962e989060b189023658c4626881f603b825a0cf8e7a0d983022bd836e18e436730385464c686d20b48d46616433f1c68f55096c146158985e09c81b61f09e61091c24e62a824609687be131833e2aa43031a080f21f08b92980859a07d83ce30382d2254901e409a35642283462bc885a3d58ef63a085f61828516146879e1a8874e01f846a1d4923e41684d6907a412795849e788424f13d824e15582460f8816298083c6094846e4c883021ec83663ad879d0f3c1f60b486be23d9e5a269a0990f1c4f69c6824e1558a4a0cfc33e1e381f50cfc2d212f8951093c2460f884f6058a77a0ff830e24182c62408d966fb80064c887ae122824e351a11d093c3da708833d091e6020d3824662a83be980856e093854e23b82fb615848e411424f09198aa98083be15b82fa09383c61a088f615683ce0cd83ee3ad81f6129a2a23c0a2c1156c2fe68684bf407848f8d587b50f3c226220848d0f1c24662aa6020ef856e0e082fa23f884a0f183ce0cd84be1568eb607d84a72dd84a5156cb723bd8949129c3820f182261238dd63d58f4e39e8bf612944bf8988f0289e44a7303a45e411a3562ba89221298a6e28743378f08d7d0bec246980856219285462e483d20be87c20d38ad10bed5760be8149093c24662a83be98089060b189020cd97a63118c3e6fb868221281f62da8a6e35f814615b8c5215188ce2f0824e12384a70e08c0e073a45e27b9c75093cf66187424798083be1f3842693e8f7a25d84f607d8c0e2dd8a4a00d82ee2f69b22073a45e411904e8d58ffe12f84a61a086ce23da71a19683160918e7a3bd8efa3d5a02e8ae9bb631942473038b762bc8aea0b383a6093824626080ea8d7864d129c42693e81f62dd82ee9808f7a23f88c2375a4fa07d84f630384be00da6023d58e7a3ac8af20b383a61e987d21f584a634b855a48e47d73d58eb233847d329289fa9c6855a454890d1e9c3161e98c8a3b88d229cd92891e9caee1e947cf13d838229280360efa6029de89060b189021a086ce21288c22f683c60738556218a4fa0c5904641381f68d58ffe2dd8c0e0828af239e8bc23be8f562328d7e6e28bb655f420b0b383a6082465b13d8bda0f892ce1969321151ca4a62a85451eec49265643d322287b90e2c886586838a0f483f915bc62e1588f6615b47bf3d994650f4c38a0f48a465aea3425b0471b182879d149c5261c6456f15b96451eed4ba22094d11edc3460fb47ab7a3a49d156c55a35347a71f38c6a1d3479f5889bcd0d1ce7a3ad83451aac46e4fd9bce31f8c8e1aa477f5118162541476b51280a2542475f4b089e51d1c4c21ea80fe122814678291769e1a6fa71f436707da52a11b86ce1d386fa98a87ba77983666f790bd1cacd5a987472746d8a1e1849d4119ac11e257452719a945622485251c6d4c6519888e52e46fb1d382c21d046e730382d2492a4662c991491b7d27e79546d31f087aa530456f5a0961e5b7856e5a946c37259c923e546bf775a06e989a4cd1a5c69622488965cd4697702978d0b1c2c6241466b2258525196c382403464f3d999d50f8c3e29cb464b5348f6653346430ea86410dbcf0647d908a0db43c70bf9a1a8cb83c5191cb9e65d464325d998d18ecf6657842fb0b382fa07d463718396a118bd85e54a461f130814653492363519de1185d9963db998d183cf665a945ff5a98cce5a845b3222887e5824593162966a2219691162c58a21d88925a9458b59b887e5a04583) (ReplayFast.packedGroup 6 0x23a8552153824e1a2819a3b7422313c822209343f300183b6010430b00e80060358cfe68888ba176403b00e8f9d015c22201585ba7d99d8a08b9ead015c056786403b00180420358cfe120801e23f83523ad8ea21cc8ec21ce8a4248188a224181f6008801a9ea8e7a00e841a9f9832e080830a2438552153824e23a82d21a28c110c2cbe62fc8d7e2e998d100ec0060358eb63a8873233f848200788fe0d48ec22fe837e0109a22228884a07d8e7a8f184f69c683e22f688721a1855600e8a2229282cb29b819a0fc40d7001a3c60108f5633d922e12091de007809e2c3830a23f81f60b287fe12840c703580c5089c226570430b91b80063d58cf6010a3c648b8482027801e1288b0e07d830a32d82a61b843ff66388325b543fb8ab8efe8bb430b3448eba16ea0ee81a8ae684042cb37282ca69d8506169a08e2b9a2310bbcd7e8f086410b2c2ca0bb8309011cf360114303392830205885fd0fbe30689285be8b043e790790c50f6cda604a402b00a9fc90f5c02a7f941ff00a81fd0dec02a0de41f300a81f107bc02a07b43d300a88d50f3c02a9f243cb00aa4710f0c02a1c243ab00aa59d0ddc02a73d42eb00aa7cd0aec02a3ed425300a9e8d06ec02a3a641b700a9209060c02a8c9412b00a8cad014c02a014412355895de352956902ac4125cc803b02a802a00e98aa4be91969c640ab00aa4fa62a803a028929e4658f7a143403b048803a1048bba621a50500ec12210482ea3da86020ea800601098aa00d803a02a82ba3e7812a060824502ac41204898aa0f0804a0da82de3da86020ea84c235f8c866a8a11606b825100ec412048804a3da8602001818600e404b2cb8b4a0dd403b00a8412048836a62a8006010803613d8832190a46e1cd84c23b0803a35f8c8684581b900ecdc2104812262a83c200d82ea3da86020ea84c2001804208682ba04a9dfe06d9dbe12ba6fa00e80aa01243c3001804283383b713d835a19043ab0f0800613084e9094c2520eaa7c277d84ca78343ab00180420ea84fa1389efa17a85ba858818685343ab00180420ea85de17a85ba780818677b43ab75f84ca760425300180421b783b60ea825276441af00a81ad0eac00601083b60949f061339f21094c00601085de16ea1a2061a169012c29601285ae094a225012e17a7f8a1ca012a1c1094c5ae0ea4247091a1c616ba255091c5e216fa17900edf8e7c59aba6af85ae00e825106dc00601085ba177a17a6fd818504ac1b60288d4a35199d1048cf6a0a18412001804204889ae09141230f28f6a04a82a2048828693e9d410f2cf6a40484120a180060108dae05243c70a18a3d06dc4c206d8d4a5ae43b717885ea7c143ab13e9e310e4c6061479a210e3e1821779f4d091c2460ed438b26183d50dbc52e1f243670019af50d3c90a010434331da5490cfc02a11387650cac5de85e41e300a81aa0018ea294d97b61b18b5e337a4b20d09bce4778dde120404f00a8f568418baa84840472288c5d00ac04e00a8c9e3298caa0118c923208722489832a2a78dd60718c460a4825e078432b0138916247a6c10c3ca1630e430393e80a10bed7be04996250b1d1b21e541ab06a8c2e0b180a24ba84f50b1e4fa06a425b16f9fd5091c24617885de7bc42477b585ea83141ab00580060108c2e2b7803609181aa9978f9a9428ea25eda53607d80262cb8b322ec917216092ca09691b69ef844a6e7872e0b182fa9ad84210becdca0b28ede0bbc5a27b08ae67cf42cb17485ba8228ae688142c7001a7be23d8bd23ae85ba839a06a0ce9dcd096c00601086fa1d39de611f88f69fca5d506ac24606a42537bf9f3213f9f45091c016001804230b80a20d6a65e0ea41839ae8181082c17a36ba36630042071738fd62b241cb33a8211052e7f297589c502fc0be51e4117164858a5a1400739b820a08181ca04580069c795f61b588fe212948210182fa5e2411700186d623f884a52084069c7820a08181ca052824600583e215582ca25d8382615814641188468c58eb65eb86c62d48f26045424700186d623f884a52084069c7820a08183e215582460518391052c0061b588fe2129482101a71e08282060f885562f6a71a2e481461a68d461f08846052a2660b38fa235f414721c8efa55d411711b8116051424700186d652088fe10188c1082ce6e08181ca13496d5081c0061079481072c1ca39b81a9072c78e02841ab30b84f5058c5b25a4887a58741471bc87121fe81aa715400739b8005041d1ea7a140df0818f3a0759615001c00662a8246980a77a041a3f61038b2e2ce8b3e2e58ba624182c62408c463659bee26881f6009814603580ee0cf8e963ac816207282d27759de276d84e60379dc9072d68e1d196b9058d5ae57f928e577848a1ea8dea3529e9e34b9e15041c78e980824600198aa0728252058820a23d86ce07d8dd63d58e7a3aca3c2055814635f820e05681068138e36814410735f810623b82e203c89c1072c246980864a51883d2)) (q (ReplayFast.packedGroup 6 0x1ec4326e884462b38ada022853e0bc9baa6c98cbe01e892a440a412044858e0c2842e09390f66ec80026df8bce6b4458f2fa846b2d58a29044c00a04442432fa8b422cb8a1e28889ce272846a0c2419707d95ca0499521044cace2d08b2e6a29b9217a85ba1749bb20009b7e33d86fe044a6866859ad2087819614e86ed065da166e88b422cb9baa2758986065400b163809610b800a10180022868cf66b49ba26e485a26df8bd240483926ea9a160909b6d163c5ee163a772000458f1639b9117bc5ee002c42e0029bb1185c5ae6a4460f185a172177860d171c5c6172461f15f85de7f5461721085ba183461382485ba827460f2109f3a16b9f0d182c68a4e945c76a785c66a4438f35b838e16e85ae7c7460700085ba6a245fb3a18e4e88345f73b8a5b234e458b162a13117cd54e221953917bdbb26d985e26e445cf8119fea16ba00d16dc3a63eb45b316ea25227ca24916ac00a6de459f1808185166dba26c98ae66ef459783ca12e16ba0bd15dc5768bb454f2d28b422b6854d039cb362cf80e515bc56e48a425b6a991be1788259164ddee16f9e01096c25a6a9454b152857d163c5ae6d9458b972a0f67bb85ae48ba0c115dc5767d185ea895457716f85ba7ea432b21b832a16e8575161e25e8be85ae87341d7313977a075973d15fdeaa7a985ae7ac457716b9f1515cc56a001417f11e880a05f42470919269122c48a7ec8efa7de448b3bd8b2907ac1ea8aa8ef68ad417f11e848a277817d0cac32a7d1456f15b85be16ba1bd15be172178a24d0dac0820248369129c006129a7723e7456b0828f4d037c21a03745671d4869503ec44e03e44531148e6a04a453f14f89a9076c2523d3415b05694f251881da52d434b5ac8efa958a7e221193260d243df95888450adc0020ad85a216f9cb10addc9a16a9d25064c44e3228c9a36683dd038c7060ad80e206495cd156d99a04996b9154d5425669539153c0e601443db8c484d107ec5b607ea16a178a22907ec5ae16fa1a104ec2ba20940fb34583d9033c6ba25c821a0cc89ea2a780fa03381fa04e40cf03080cd06fc1be3fc955644e91f1151c1261b2420308099665aa451b332a3fd015c59a015420b1668e3d081c59a0824043166820500ac02a01040070018041145c59a39740fb16680f9144c59a4b5450f166a659141c59a1654187166818513cc59a9ea414f166814d13ac59a3fe44e7166a395138c59a38e44d71668e25134c59a25044c7166879112fc59a21a44b3802804112bc59a33b44a71669af5128c59a234449f1668571124c59a4a8424b1668249123c59a529448b166a6b9120c59a22a447b1668dad11bc59a45c446b166a7bd108c59a68a43bb16683b9104c59a22f4407166a5a10e8c59a9164353166a3c50c2c61201042ef182804109cc5fa010424f1818041070c1c2010422717b8041088c5f20104203166882906cc1b201041c7166848105fc59a1614123166858d035c89e8f9405716581c60ae816e208403b21294bd008c00200885a21679be1008dc9a16b9bd1006c7ba1249321004c0060358cfe688a7aa1ce8012008812200688f67b89d7a0ce9eb9006c05600680d63a8873200e4123015801a0358ea21cc803a00180d633f801223d8ea29ea873a0da8556015c02200480060358cfe688a7aa3a8873a62a805623d9ee275e9eba30f8d7e0ce81227bb405762a8056008801a00180d63ad81f633f9a229ea8ea21cc873a39e80422408816103817e18b8832089417f0809d8e7619d7676687e60b4860e05f42039f98006010a3c2080883219282e2335420309c8561015c022006801200180d633f9a229ea8ea21cc873a00d9ee67cd9f727dd9ece76598aa23d833a2059f821fc8225008c01a00480060358cfe9ea8ea21ce8042015803662a802223d8c3e776a0728448d7e0ce8122972402362a80060358eb607d8cfe9ea8ea21cc8e7a01088169f98022080819a192925e1519419080c81618d856218b80f215d4057006801200180d63a887321ce804216e8056080883206683a681a88f610788161924203080805662a80d63a8a7e618b855203c8561080c056001804216e801a00480d633fa7aa3a887321ce9dce7889dba78788f610383a678a881605f87de3c082ee78c4057001804216e801a00480d633fa7aa3a887321ce80567739dba78788f60e99e2a20587de17f4057001804216e801a00480d63a887321ce82020159ede81a4203001804216e801a0358cfe9ea8ea21ce82020daa06a83983a654a952654487ae06a9519080c01a00480d63a88732015c8f600ec8160fc4023154819a12c401b00180d633f8482007801a0d48f9d006c00622e401300e89060358ea2004840e0fc401300e80060358cfe120802200783a20109a220c284a23d0890623f8eb607d801a9ea8ea21ce8e7a0fc88c2106a7e60cd8202088824e243a7228f091ce004856220c8649004c90e1e1878230886ae0158c3625b86c2004851272a424f0018042) (ReplayFast.packedGroup 6 0x5ab802b3d98eea66c8f7e00a8d428f0999d00acf663df803a3ba99b230893ae3f38b822d5834e8f0996e2fb8f2e3cc8f5608d813206c806607094e605099a603395d22eb8c425d9972e65283160c783763ac802a06d8ee20b1896a1dd41438f0a51e2a7a56296640cf3df8f660bd80ce44741333ba8f7e66ca3c208d8b8a00e8b563d98b8234f9e9a1fa99a62488a6e2ae894e263911e3d98f7e53980cf44e84b900ec1fe39e8eea66c8f7e3d996b2033812a99c8aba60da7e2574a5625d999ae0bf81324928b9a20c914a652996e555870e00ea5a5033cf663df96b23ba99b28f082362e2819a1ae8a9203395d22eb8c4297d9766669814272d40cf2a486ba06680ce03d82563bc99a508fd24a8d3a54507fc23e07f8efa3d98f7e3ba99b23d28f3665b8f56285830e8f0a5622eb82365ac99ae574838620c8c0e04c82d294880f6539423f3d98f7e3ba99b23d28f3665b96b220c823e04a8aba04c83dd08fc19a7e68efa7dd41335ac8eea926840a1058aba5d995d20d2813107fcf663df8f4a3cd996e4eb899e3d5a2f60f4a3022858e2a8ba41ef183884103fc4461138c0503cc2520608f4d02fc0be03f94ee03c95e1065e04a80d8ae67f1412f161812e16f85e28604193498859217885ae78d40ff02f893603f80e1062c96a6a3412f49d858504ac0a6539411f817a03e16fa005046c55203841137ab9eb21689ea903bc5c617285d21779bd1038c0a650740cb3a8879d014c0c201440a701c823e01c807a3dc92420ba407b01c8f723d994e101ccf6e3d98072511808a51040733d98f6e001807a541835a92c807101ec07a022c4860ba407b61092523d98056001941a022a47a91b864a20c8d52518840e365a3f65308b3e09b8079022cf66015941a6108e7a0d1914a555808a19280168c894c296a9461022d252378800501ec0ee0fa40733db94c9015d8aa2928bba3db98aa49683cd012c41e00d400b2b3800a07d8bee015807a04480562fb804a9aaa10d012c07a012828e0938bd20259312022807216f89b6000407301e93122f480560028ace01c91b67529cfa7579a6e6d689860ce95d9022c00a2b3807246d9d12692930a7478986576404b0158ace01c91b62fa8a1e012807a2b38ada0a59de601e824e0258056002804a2b3819626d85a901ecace01c91b609980570158b2e312a47e2cb883d015d9b22d18b2e941400b4bb805601e8bd2285800a2cb8b463c78b2e0c383f1002c05601e92ee33d83920bb8bf22d18b4a0b587321e588e6022800a54088ae1d29b99022d2ee4048756843839901ecace01c91b62fa8a2201e80a64bb82ee0a98e4501ec0a601592ee2b3807246d8bea28882a6032840e2a7820e4048446004851e11c808a01e40cb0298ace01c91b62fa92ee1d58bf228882a623d901284382ee1118ada2d284262b083f607f847299240a701592ee0bb8b2e5e980366398605015c0564bb80a640487568438b2e5e980366a29b266859b8a0e9833a16040a701592ee40487560bb8cf62b3807246d84462fc8bee0258392092854e05b88261cc8599015d2ee0bb84462fb80a6025828e01588f639140a74bb82ee2b3807246d8bf22fb8bea28882a639188f691b8732207407b2fc8bea01e408b147853a0bb8b422d183720ee8d3901ec18a153407302980ca01e8d022b583520c2853a02280fa11a80721089cb101cc5d601c40cb2fb8b81029c2b601e80a61118bf22fb8bea2b68b422d18b4a2cb843e276811e0018b560f58a2643d827200a81b200080ca19a811a1ce87323a8882607b80e27369b4272f8242724411f2d08b2e276807a0298d021118ad62b68b460d4848e04b811e148808a0cf842e064a33e10c812910fc07a28392ed0f5cace2fa8b422cb86fe0938a250c2cb422b38b2e01e86fe0d4808a35783710adcbee265807a0c28ad61118bee0d48d5e0f5408b00082b628680890c2c30a10f412f2d08b2e2ad812d0c2c44601e8ace0d48ad62fb8b422d18b2e3d481821bf8a1a283808a2768002148851234e407301e83521a080a634084462b58ada2cb82b60c29ac2284816e014866a03e807110fcbee265442301e835236d80a634084462b58ada2cb82b60c29a9e284816e729805219a80fa3859cb90c2c30a10f9c990c2c5d217a9cb1090c0062d08b462d28b2e1f9830a6c5824269a430b1f98006487909642e907a405830a090843a708430b73c875a70d4243238850a5f9407b01e82422a68ab62fa8b422d18b2e0c28a2a33d8422275901213c808a14880020dc84333808d39108c42214e80121bb442333d808a00083723668d5e138430b01e82422ad8a160c2842214e843111add267268e1a74b430b0908a1601e8ab62d08b2e275830a10cc42e0ad430b2fb81137008f51022c08a6aa85a26a7408b16e85a6726407b2fa846a1118ada2d2802a01e811a8d7830a2fba6a901ec272000830a00182422ac8ab625c8ace2b68432779807a6ec9ba26c99a16332805e24a91124708519))) (q (q (ReplayFast.packedGroup 6 0x8bba2d6a02911241aa6e9029e04237680328b8a56608b8a36536812650f405f088a23e05786624399096426a3b63fb805e10da2d6284a2e228d9039027c4c214b8a1287d8e068b5405b8109f923e2805a0279e7e01c821e00ca64287d866e450409f3e2805a00c854201c86e9016ce1e8bb404b912a1f500cc0fa012a1360a98e0e0799e7e84d80fa016804a8bb803286d820281080ae08682a68b880b60428512188405b012a2ee00ca1b603e8502077404b00ca1b60169e7e012805f13ea2ad012c04a03e820204280320169e7e339a2d632c9f9286d806e810819e260a67e9b1405b0128ce60f180f9012c0fa07782028109d2a74980fa0dba1f600ca1b60429f92054821a133804a8be805e067404b00c810a437862100cdd2674a803233a844a012a1f500cc09e016844603ea2ee029804a87d851e9c8803207c40a7080a0420799e7e072810a7e48d028b589869b18fc2441a7f5027e2fa0799e7e0429f92080a042086809e87d804a19b8d0233aa2d60e2a2ed027c0fe01ad2f28bb405b1118342012a1f634b81d9012c0fa078810a7e481e679f805a080a04202b804a828809e07280fa08681c61ce853a8bf872e8ab83fa8bba29e0298d0a32e875a399a2d612680f641d89724588e8a46d405f02e866e4b7404b03e805e03f804a0a88e0a383404b03e805e14780fe8bb810a7e4806a072820281081520869e7e84d804a0a984568b8898a9b18fc239c81a1017c0fa067a1f603e805e078c6b2078405f87d81e679f80fa080810a29b82aa01282ce072a042086845614ea2ae8bb833a0ec805e194866e199a23e8bea2c61ff83b9079c1fe03e41e301c81ca03e820281084560be82264b141cb03e81ca077c1fe79f41cb12da2ee03f863287d40ff33a844603f419f179a2e1042c71603ee27e03e90a503fcd2207640fb03f80fa87d8d2e042819e33a81d9067c10a03ea1f689f82028bba13618a822a0ab85da95b8aae00d410b4388c0503ee1360778d16080a04289f863e02e821a08482927e485da0548da603e8fbe3fa81e628c8dfd03ec19e07782120a485da3e28cea03e9f920a79e7e016a27e1368da6080a04202e80fe086810a040897207283ca8ab833a828873a1c783b9067c2120a49f920a79e7e016a27e13682028108f8a077863e086819e042897224b9315067cfc23f28e7242b854606741df84da2ee0779e7e89f829e08541df89f8202810843a4208fee3f284de18f80ba08680ea84d822a7e482ae054926e07783320ef8aba078422b0a48217395a2e1080c20234382133cfa27d080c27a84d41ff0a6a135078c42a01cc0369f981e201c803607f94ba8bb820238087a253d41e300da7e600186ba89f81e28f098aa1459e7e02f84c207fa2ee14e852e86da1f60188202380849e8bea04238aa44a8b88cda18942038f080da1f192d208441ff4bc8e4e3808a9e8b841e300186ba89f9f9207881fe79f853600441ff001819a00d86ba89f823a087a1368b8a042106840e23d827e8b1a2fa3d7a3c243c41e315c862105bc19a18240c71ce80c611f80ee6918185031cf421ce80c6139816e05a931e008a445031cf421cea7724c7802291182be03180aa99c8065031d7ae77940bf62aa3c202f80c6078830d031e3c202f97b603141e32ea80c73d998aa8f080c5014c0820598051074c2861bb40b701880b5070ca1631141bf0cb9c41010c0429208f8906ec72a06e412b38d8e1204a4057015876906dcdc22d78ea20f0405f8aba0a28a7a1f679f882e01780b20b641130449ff616ea015065c1b606f85a206541bf808a01a2b99fc106ddffe8048ae67ef41b317c953d029ccbe02941a77b29ec27b487627af413300283d904adfae170a25903dc0b241ca80d033c0f603381e25a740f717f80cf001a7e650d86ba18da37e8f087c6103841a5a5969a583951e0bf80f606f40a726190ed019cd1a0298f6e01996b1029d6aa019c02a3a8804e04980363d58f4a2d58f3620c8462080404f00a8ea20198446013406700a8baa9428ea291b879d00ec38e387832900ac02a019826a00e812666e99b204a818e03380a60668b568f08d3e08d81a666840cf04a818e00a99b200e812603399a22ab8c3a2cda5623118abe0368d3e12ca44e8dd841246d827690885f9033c02a019826a00e812666c8abe08d8b8e66e8c1a25398369f88b965d888460bf83822b180ce39e924a45295564578f5a90c412b00a806609a99b200e812666e8132211a56206c8aba04a41b366c803a00a812666e806609a8132211a56206c8a9e66841b3019803a66c802a049826a8f08236069c22a63f413304ca3c215641330b48c0e0338e7a4929156456912a3ff8ae240f81320298a9203d91aa0958e522c84133049a7e25d883820eb40cf30381263d28f563cd8b5665a883235497629f881a604a406700e812666c8bae30e8a6e00a99ba99c80a631097628f0a5f608d99a237981d208c8c6e3fc914627490563f38f8265a403b00a8216) (ReplayFast.packedGroup 6 0x478e1e015405f001815a3d987020758d4214983ed015c11e38da061009c006009819a25f9466516887e5174053004805e00380523cda21a1118006299804606da46e39e81f613d803a0f88bda124887215580aa05b8055017c00e3e7801214ea536003800600c8039014c00e012c73291b40473e7800d009c162033400f00380120fc80065ed8dc24368001003c0060118026113800d011c07e3d5403b2f680460f880d60068306223800613da5a6411a3560e0868e2998f360008f4a11180121ce873211c83463b0813a1558bfa0e780aa0c4805613482ca750402f80785be7fd402b09480f23a58f49009c0060098ea20ed4027000801200184463d5800f06d83b5000c00e00a80020128e762a38a16070859600d8e2a393802609886da162861a83f85ae8324027012800200a800e2a381c228585962868dc2143802692c8046299a46e13d83e229281f639e837602882e22a18556021836a1018059009c4ae1438a8e07083b63a8a66e01a400f014800300a804a003847e23d808e00983b69f98001009cf9a0324003003862200a847e23d804a07b80021bd98aa610840e009802e2b781823b8806e5218c362a7803a1d3a62a034805e380838e3d7867100ec04a003802a11f862223d984262a802600b8ade060806e5218a9e3b8808a211840e02381ee00086f639e8f428ca837e380838e00e8f5e0cda40605d8fae157805e20c88de046402f00a984200398aa009840e022a3c202386220128dce37080021bd879e3a5837601b948630d8a9e380808200e802e00f81bd023c00e188802a11f88f601281ee370a4b20118a66035a46e7c4837601b94860248aba023409313d801a0288565023c04a003802a11f862223d8dc291b9f120dd806e5218f363a586f6000a4ee035804692c8a9e020d48630d847e23d81ee0008e020e3803a3d7831a0348526075805d01bce4e38a832a345838d003c02a003806e91b8f361bd804a01d8082008880223f40830038dce370802a01ba46e01280761148e7a29981f6035804692c8f3628588f60a38822141837e02098aa8f0830e2cd808e141a6ce0638e02024823e3eb85ce0378561024c11a504a0027f785ae80e408f05da375020c8f613d801a0288081021d9ea3d999ed020ca4a0f881762f6856601681ce3808dd281540771cf881623d80c501bc04a01d802a003806e0208f421e74077012802a003806e01d80833d2807f3a883f101dcade00a804a003806e2868dce3708bfe3d086fa1b1874e0ea809201d9de690f807e2cf840610988a60fd407f06b825e0a084aa03940771b1837a0fc406f28298aa9f99842103830e12b814e4bf9de6236400f00a804a3018f4e23d828e3cd8f5615b850612b806e024809a5c4a34a06a800e13a812e3d7807610381429b34077664835a5b6406f0128c060a384ae00a88f615b8f563d38f362ff97b6092800e5c4804262a9a0a0c0400f012825a301828e143802a3d58f4e3cc83763cd88f65ed81aa01b98aa8f0840e050851606480be130815a3808f6604b855e3eb8e1220c800d01bcee215b81fa3cd80360ff8f020918d221e6832636a406b1d3837a779402b00a8ea292c806628e879d018ce023c6405f15f854a16e861d016c9ea96f4003000869216e8615014c14a012c0063678029010ceb60bc4033002859d003c00e012a1b637680320168222416a23e0f9a1f6905806900cc07200c8e45003c04a86da2ae00384ee13f84ca89fa2ee905a1f5003c04a0179e7e8ab80c286d8032014a0a201d800e2ef806e9d28062119a2fe336a2d626fa66a023813e2be8542010406f0179e7e012901a87da1b6416a41e3e3885d003e1b6014a0a201d805e79f8dda3838c0601c8032003854241686ee01840538ab804a0179e7e030a1b600c808601fa2ee014905a01b8c0601c854204f86ee26f909d01bc05e79f808601280c2406833e87d82b20b0a29e1d6808289f844241d806e8fe8c55020c0c2021833e00c85420b78135014c07e8bb805e79f808601280c2907800e406833e87d80868ab804a00c80521cda29e0b784026e5854289f400f904a41e012803288f8c0601ca416150a1f61bb800d014c0c21b186fa014407f388a2e101be1b6117846601b84be7e440530cf80521884063116a1b5017c04a86d80ea018805e89f807e2efa41687da2ae4af845a86d804a416a41e3e3865d01fe2e2017a27e2ef807e74a804a7498482376803205e847a2598396081407f86d804a905a1f6133806288f86220598082195a72a4208fca02c810e2a48101012c04a01f40838ab80320ce84e6828407f38ba27d017ce328b8405b10d8625012c05a810a1b600c805e79f8082012822288f90e6425a3b641e8e2a8b8809e87d828a6bba2ee26ca2ae330a2d613f807e8c2409f4b9a705012cdda0179e7e01c805a074804a1508e0d012c05e79f805a810a1b601c8a12074a2d6130852a01f8cda012405f016a04286d8032018807201786ee13080a60278a12)) (q (ReplayFast.packedGroup 5 0x188fe00386f69dc8022241880601d8741004c8fe1bd8006009847d002c00a0018f4e0828011002c01a308802a0028006000801623f802703b817d005c01a610802a370800a00081f602298aa30880069a1802610388f611b818604880162cba62a97d8e0200b807a01a85266d2402f3809b1e6b39a7a16d9b05009cc2200189025e98b2e05f401b00a800a001800e009801a240890622880029a18bda29284f60f8819a1de401b003800a3cda46e006a21a10980021138dc23cd80061bd83761cf80c60d783560d882e623d83a22078bf20ae91b2062401b003800a0008f3637080061ff83a21bd801a7778b4a131401b003a46e00280021ff88fe299881293286f60098dc2001873600a8426061a64a0488b4a843988a03a897a29283e22f6801a29b875d00ac00a9dc8001009c026003800a3cd8f4e0018dc2000844e91b81ba2cb8b320614027001a64a0028006004802603b9a4623f817e001402700380129dc88fe2038f4d004c002002c0120178006002816a134400b017842e009800a003802a125882500ac00a3cd800d009c05e9dc800a0038006134816a0128ec1002c00a017809600980063088476241841a103842e10184d205c816a00ca3c298a81f6251802a285830e0169e2e2cb80da015819601e807100ac026001805e002890611d809600ca3c2101842e103841a055808a01c86ba01e802e805400b00a805e001800e134839e0028f9e3cd8602911405f014805e00ac47600988f6147853a11197a6311802a2a78061017c0260018052308806e62aa3c211c8906017840e3ee808a01c86ba01e9af2061811101ec1d63d9815901cd84207d808a038884a01e85625438146519406f001856a17640573d08c0100ccf922c1402723f8026001805600c804a20540573e7802700188fe11d847214e853614784d6015800e240840e009820e6b1805f97d8a9e27a8b967504027015800e009805e34f8e01017c00604a807215d8e1e7ed85ba8974027003805a00380da8f08902103841a1118006610a53600a81f646d85f601f87321ce8026017806e01a8611009c02604581a60b4810606c407f0038902103800601f80261228b1101fc05e01b815a16c81e901be056387a04d01ac11a0b480de14c405f7ca9fa67669f9e7ad9fa219b8b01016c44638088fa0c88181015c8fe00389023088446001836612881320948056285830e0168061015c00e240984294da3c21038f560558732380878a001805e) (ReplayFast.packedGroup 2 0x5803a0034003005800e000a4b213d4003001800a00580120068002003a46e370812200f80aa00780429dc80360088e7e0e980262b39a8a07d80a223d82d26ac857a5674027006800600086f606140239dc80220619a861779b2d008da821779b29006c046005e7e600240130118012))))) (ReplayFast.packedGroup 1 0x6000804d001c066000c01600080521298016003a4b2))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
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
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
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
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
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
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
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
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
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
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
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
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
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
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3331:=m.conC 7 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  intro h16 h56 h64 h78 h87 h90 h92 h94 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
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
  have good : Claims4 f s32274 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 7 5 (by decide)),(zp false [6,20,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z810,(R (zp true [59,62] [16] 1 0 (by decide)) u127 127),Z810,Z810⟩,⟨Z1504,(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),Z1504,Z1504⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [17,53] [46] 0 1 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z162,(zb 33 0 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z162⟩,⟨Z1005,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z1005,Z1005⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u127 127),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.1.2.1,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(m.conC 1 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1131,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨(R u102 Z1973 102),(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(zp false [3,17,53] [] 0 0 (by decide)),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [21,31] [16] 1 0 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.2.2⟩,⟨(R Z1276 u26 26),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2202 u110 110),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u64 Z3070 64),(zp false [5,17,23] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 14 0 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1542 u26 26) u62 62),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R (R Z2484 u110 110) u128 128),(zp false [18,54] [46] 0 1 (by decide)),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z191,(zb 38 3 (by decide)),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z191⟩,⟨Z1034,(zp true [11,14,38] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R u102 Z1774 102),(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u56 Z2645 56),(zp false [30,54] [46] 0 1 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z372,(zp true [7,31] [16] 1 0 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z372⟩,⟨Z1155,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z2020,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z2020,Z2020⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [3,23,30] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [14,26,28] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u126 Z3189 126),(zp false [5,20,39] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 18 4 (by decide)),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.2⟩,⟨Z932,(zp true [7,21,26] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1586,(zp true [21,31,38] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 47 1 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1076,(zp true [11,21,38] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1850,(zp true [28,41,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R Z2680 u120 120),(zp false [3,5,18] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z390,(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z390⟩,⟨Z1201,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87) u127 127),Z1201,Z1201⟩,⟨Z2058,(zp false [5,9] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨Z2960,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [28,41] [16] 1 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1403,(zp true [14,41,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 Z3283 64),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 26 2 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.2⟩,⟨Z989,(zp true [7,26,59] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R (R Z1624 u87 87) u127 127),(zp true [21,47,59] [] 0 0 (by decide)),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk49.1.2.1.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u102 Z292 102),(zb 53 4 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),(R u102 Z292 102)⟩,⟨Z1105,(zp true [11,28,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1880,(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),Z1880,Z1880⟩,⟨(R u126 (R u102 Z2768 102) 126),(zp false [3,9,54] [] 0 0 (by decide)),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1220 56),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2100 u120 120),(zp false [5,53] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk43.2.2.2.1.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z746 u16 16),(zp true [38,41] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1433,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1433,Z1433⟩,⟨bk45.1.2.2.2.1,(zp false [17,18] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3352,(zp false [6,9,23] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 9 3 (by decide)),(zp false [6,20,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z820,(zp true [7,11,35] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1509,(zp true [19,38,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [18,20] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z172,(zb 33 4 (by decide)),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),Z172⟩,⟨Z1009,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.1.1.1.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R Z351 u87 87),(zb 62 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R Z351 u87 87)⟩,⟨Z1140,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨(R u102 Z1982 102),(zp false [3,9] [40] 1 0 (by decide)),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [3,18,39] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [21,38] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1283 90),(zp true [14,21,35] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,30] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [5,17,39] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 14 4 (by decide)),(zp false [6,30,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,14,21] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1574,(zp true [21,26,31] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk49.1.1.1.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 2 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R Z1039 u92 92),(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1807,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1807,Z1807⟩,⟨Z2652,(zp false [39,53] [40] 1 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R Z378 u16 16),(zp true [7,41] [16] 1 0 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨Z1160,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z2032,(zp false [3,30] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [3,24,39] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1360,(zp true [14,28,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(zp false [5,20,57] [] 0 0 (by decide)),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 20 1 (by decide)),(zp false [9,20,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z958,(zp true [7,21,41] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1590,(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z249,(zb 48 2 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z249⟩,⟨Z1093,(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),Z1093,Z1093⟩,⟨Z1859,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1859,Z1859⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z394,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),(zp false [23,51,57] [] 0 0 (by decide)),Z394⟩,⟨Z1206,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z1206,Z1206⟩,⟨(R u56 Z2068 56),(zp false [5,17] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 Z2973 126),(zp false [3,39,53] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1409 u92 92),(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3319,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 27 4 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.1.1.2.1.1⟩,⟨Z993,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),Z993,Z993⟩,⟨(R u64 Z1629 64),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z309,(zb 57 0 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z309⟩,⟨Z1109,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1109,Z1109⟩,⟨Z1886,(zp true [35,47,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u126 Z2778 126),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z472,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z472⟩,⟨Z1239,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z1239,Z1239⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,9,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z750,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z750,Z750⟩,⟨Z1438,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1438,Z1438⟩,⟨bk45.1.2.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3372,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 11 2 (by decide)),(zp false [6,23,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z824 u78 78),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1516 u94 94),(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z178,(zb 35 1 (by decide)),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z178⟩,⟨Z1018,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1731,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1731,Z1731⟩,⟨bk113.2.1.2.1.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z356,(zb 62 5 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z356⟩,⟨(R Z1146 u94 94),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R u102 Z1991 102) u110 110),(zp false [3,17] [46] 0 1 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u56 Z2846 56),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,47] [16] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1290 90),(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 2 (by decide)),(zp false [6,53,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z906,(zp true [7,14,59] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1578,(zp true [21,26,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 42 2 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1044,(zp true [11,19,35] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2669,(zp false [51,54] [40] 1 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z382,(zp true [7,59] [32] 0 1 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z382⟩,⟨Z1164,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2046,(zp false [3,39] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2893,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z604,(R (R (zp true [22,62] [32] 0 1 (by decide)) u87 87) u127 127),Z604,Z604⟩,⟨Z1371,(zp true [14,31,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3237,(zp false [5,23,33] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 22 3 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z970,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z970,Z970⟩,⟨Z1601,(zp true [21,35,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.2.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z270 u38 38),(zb 51 1 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R Z270 u38 38)⟩,⟨Z1097,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1097,Z1097⟩,⟨Z1869,(zp true [31,38,59] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z398,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z398⟩,⟨(R u56 Z1210 56),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z2079 102),(zp false [5,23] [46] 0 1 (by decide)),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [31,41] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1419,(zp true [19,21,31] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3324,(zp false [5,30,51] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 29 2 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.2⟩,⟨Z997,(zp true [7,31,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1636,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1636,Z1636⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z322,(zb 57 4 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z322⟩,⟨Z1113,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1113,Z1113⟩,⟨Z1890,(zp true [38,41,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2792 56),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u90 Z495 90),(zp true [14,41] [16] 1 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u90 Z495 90)⟩,⟨(R (R Z1250 u87 87) u120 120),(zp true [14,19,21] [] 0 0 (by decide)),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2174,(zp false [6,18] [40] 1 0 (by decide)),Z2174,Z2174⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z767,(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),Z767,Z767⟩,⟨Z1468,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3378,(zp false [6,17,51] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 13 1 (by decide)),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨(R Z829 u78 78),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1527,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1527,Z1527⟩,⟨(R Z2457 u16 16),(zp false [18,30] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,(zb 36 2 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z187⟩,⟨Z1025,(zp true [11,14,19] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R Z1756 u38 38),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z363,(zp true [7,21] [16] 1 0 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z363⟩,⟨Z1151,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1996,(zp false [3,20] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2850 56),(zp false [3,20,51] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z565,(zp true [21,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u90 Z1342 90),(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,18] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 18 0 (by decide)),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.2.1.1⟩,⟨(R u90 Z923 90),(zp true [7,19,47] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1582,(zp true [21,28,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(zp false [20,51] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 44 1 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1064,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1064,Z1064⟩,⟨Z1837,(zp true [28,35,41] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R Z2676 u120 120),(zp false [53,54] [46] 0 1 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z386,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z386⟩,⟨Z1168,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1168,Z1168⟩,⟨Z2054,(zp false [3,54] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1397,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1397,Z1397⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 24 0 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨(R Z984 u87 87),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2522,(zp false [23,53] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u102 Z283 102),(zb 53 0 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u102 Z283 102)⟩,⟨Z1101,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1101,Z1101⟩,⟨Z1876,(zp true [31,47,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2731,(zp false [3,6,51] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z406,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z406⟩,⟨Z1215,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u127 127),Z1215,Z1215⟩,⟨(R u102 Z2086 102),(zp false [5,30] [40] 1 0 (by decide)),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1423,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z1423,Z1423⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3331,(zp false [5,51,57] [] 0 0 (by decide)),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z158,(zb 31 0 (by decide)),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z158⟩,⟨Z1001,(zp true [7,38,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R Z1646 u16 16),(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z333,(m.conC 8 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z333⟩,⟨Z1124,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1124,Z1124⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2807,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [14,62] [16] 1 0 (by decide)) u127 127),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z507 u78 78)⟩,⟨Z1254,(zp true [14,19,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2178,(zp false [6,23] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z3056,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z3056,Z3056⟩⟩,⟨⟨Z775,(zp true [47,59] [32] 0 0 (by decide)),Z775,Z775⟩,⟨Z1477,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1477,Z1477⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3392,(zp false [6,18,30] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 8 1 (by decide)),(zp false [6,20,51] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z811,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z811,Z811⟩,⟨Z1505,(zp true [19,35,59] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z163,(zb 33 1 (by decide)),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z163⟩,⟨Z1006,(zp true [7,47,59] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2575,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z348,(m.conC 7 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z348⟩,⟨Z1133,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1133,Z1133⟩,⟨(R u102 Z1975 102),(zp false [3,5] [40] 1 0 (by decide)),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(zp false [3,18,23] [] 0 0 (by decide)),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [21,31] [32] 0 1 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R Z1278 u26 26),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2203 u110 110),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3076,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 14 1 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1545 u26 26) u62 62),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R (R Z2485 u110 110) u128 128),(zp false [20,23] [40] 1 0 (by decide)),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z192,(zb 38 5 (by decide)),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z192⟩,⟨(R Z1036 u92 92),(zp true [11,14,47] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1781,(zp true [26,31,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u56 Z2646 56),(zp false [33,51] [40] 1 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z374 u16 16),(zp true [7,31] [32] 0 1 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z374 u16 16)⟩,⟨Z1156,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),Z1156,Z1156⟩,⟨Z2021,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2021,Z2021⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [3,23,39] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [14,26,31] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(zp false [5,20,51] [] 0 0 (by decide)),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 5 (by decide)),(zp false [9,18,23] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z936,(zp true [7,21,31] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1587,(zp true [21,31,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 47 2 (by decide)),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨(R Z1089 u87 87),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,(zp true [28,41,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2681,(zp false [3,5,20] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z391,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z391⟩,⟨Z1202,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1202,Z1202⟩,⟨(R u56 Z2059 56),(zp false [5,9] [46] 0 1 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [3,30,39] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1404,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1404,Z1404⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 27 0 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.2⟩,⟨Z990,(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),Z990,Z990⟩,⟨Z1625,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1625,Z1625⟩,⟨bk49.1.2.2.2.1,(zp false [24,30] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(m.conC 3 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨Z1106,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z1106,Z1106⟩,⟨Z1882,(zp true [35,41,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u126 Z2769 126),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,21] [16] 0 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.1⟩,⟨(R u56 Z1221 56),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.1.1,(zp false [5,9,23] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R Z747 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1434 u26 26),(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3353,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 9 4 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z821,(zp true [7,11,38] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R Z1513 u94 94),(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,23] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z173,(zb 33 5 (by decide)),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),Z173⟩,⟨Z1014,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1014,Z1014⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z352 u87 87),(zb 62 2 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨(R Z1142 u94 94),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u102 Z1985 102),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u56 Z2843 56),(zp false [3,18,51] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [21,38] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1284 90),(zp true [14,21,41] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.1.1.1,(zp false [6,51] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [5,17,51] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z35,(zb 14 5 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),Z35⟩,⟨Z883,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z883,Z883⟩,⟨Z1575,(zp true [21,26,35] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 3 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk1.2.2.1.1.2.2⟩,⟨(R Z1040 u92 92),(zp true [11,19,26] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2662,(zp false [39,54] [40] 1 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z379 u16 16),(zp true [7,41] [32] 0 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨Z1161,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2041,(zp false [3,39] [40] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2859 56),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z592,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),Z592,Z592⟩,⟨Z1361,(zp true [14,28,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 20 2 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.2⟩,⟨Z959,(zp true [7,21,47] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1591,(zp true [21,35,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.1.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z258,(zb 48 4 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z258⟩,⟨(R Z1094 u87 87),(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1862,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z1862,Z1862⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z395,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(zp false [23,53,54] [] 0 0 (by decide)),Z395⟩,⟨Z1207,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨(R u56 Z2069 56),(zp false [5,17] [46] 0 1 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1410 u92 92),(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3320,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 28 1 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z994,(zp true [7,31,35] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1630,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1630,Z1630⟩,⟨bk49.1.2.2.2.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z310,(zb 57 1 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z310⟩,⟨Z1110,(zp true [11,35,38] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1887,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1887,Z1887⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R Z480 u26 26),(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z480 u26 26)⟩,⟨Z1241,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1241,Z1241⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z752,(zp true [41,47] [16] 1 0 (by decide)),Z752,Z752⟩,⟨(R Z1439 u26 26),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3373,(zp false [6,17,20] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 11 3 (by decide)),(zp false [6,24,30] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z825 u78 78),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1517 u94 94),(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z184,(zb 35 2 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z184⟩,⟨Z1019,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1745,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u87 87) u127 127),Z1745,Z1745⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z357,(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z357⟩,⟨(R Z1147 u94 94),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R u102 Z1993 102) u110 110),(zp false [3,18] [40] 1 0 (by decide)),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u56 Z2847 56),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [21,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1293,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1293,Z1293⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3105,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 3 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨(R Z907 u26 26),(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1579,(zp true [21,26,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 42 3 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1056,(zp true [11,19,41] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨bk107.1.1.2.2.2.1,(zp true [28,31,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2670,(zp false [51,54] [46] 0 1 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z383,(R (zp true [7,62] [16] 1 0 (by decide)) u127 127),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z383⟩,⟨Z1165,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127),Z1165,Z1165⟩,⟨Z2047,(zp false [3,51] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z609,(zp true [26,31] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1383,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1383,Z1383⟩,⟨(R u107 Z2241 107),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u56 Z3269 56) 64),(zp false [5,23,39] [] 0 0 (by decide)),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 23 0 (by decide)),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z971,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z971,Z971⟩,⟨Z1604,(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),Z1604,Z1604⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,39] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z272 u38 38),(zb 51 3 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z272 u38 38)⟩,⟨Z1098,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1098,Z1098⟩,⟨Z1873,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z1873,Z1873⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z399,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z399⟩,⟨(R u56 Z1211 56),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2080,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2080,Z2080⟩,⟨Z2986,(zp false [5,6,17] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z688,(zp true [31,47] [32] 0 1 (by decide)),Z688,Z688⟩,⟨Z1420,(zp true [19,21,38] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3325,(zp false [5,30,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,(zb 29 3 (by decide)),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z139⟩,⟨Z998,(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),Z998,Z998⟩,⟨(R u64 Z1638 64),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z323,(m.conC 2 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z323⟩,⟨Z1114,(zp true [11,38,41] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R Z1913 u38 38),(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u56 Z2795 56),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u90 Z499 90),(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u90 Z499 90)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2175,(zp false [6,18] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R Z3047 u127 127),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z772,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z772,Z772⟩,⟨Z1471,(zp true [19,28,31] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.1.1.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3380,(zp false [6,17,53] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 13 2 (by decide)),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1533,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1533,Z1533⟩,⟨Z2479,(zp false [18,51] [40] 1 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z188,(zb 36 4 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z188⟩,⟨Z1027,(zp true [11,14,21] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R u102 Z1768 102),(zp true [26,28,31] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z365,(zp true [7,21] [32] 0 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z365⟩,⟨Z1152,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z2006,(zp false [3,23] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [3,20,53] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z573,(R (zp true [21,62] [16] 1 0 (by decide)) u127 127),Z573,Z573⟩,⟨(R u90 Z1343 90),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 1 (by decide)),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.2⟩,⟨(R u90 Z924 90),(zp true [7,19,59] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1583,(zp true [21,28,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.1,(zp false [20,51] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 44 5 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1065,(zp true [11,21,26] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1840,(zp true [28,35,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R Z2677 u120 120),(zp false [3,5,9] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z387,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z387⟩,⟨Z1170,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1170,Z1170⟩,⟨(R u56 Z2055 56),(zp false [3,54] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z616 u92 92),(zp true [28,31] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1398,(zp true [14,38,59] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3274 64),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 24 1 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.2.1.2.1.2.1⟩,⟨(R Z985 u87 87),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1621 u127 127),(zp true [21,41,47] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk49.1.2.1.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z285,(zb 53 1 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z285⟩,⟨Z1102,(zp true [11,28,31] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1877,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1877,Z1877⟩,⟨Z2734,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk1.2.2.2.2.1.2⟩,⟨(R u56 Z1216 56),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z2088 102),(zp false [5,30] [46] 0 1 (by decide)),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),(zp false [5,6,30] [] 0 0 (by decide)),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z695 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1430,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1430,Z1430⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3339,(zp false [5,53,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,(zb 31 1 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z159⟩,⟨Z1002,(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127),Z1002,Z1002⟩,⟨Z1659,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1659,Z1659⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z335,(zb 59 3 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z335⟩,⟨Z1125,(zp true [11,47,59] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨bk109.1.1.2.2.2.2,(zp true [41,47,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2834 u120 120) u127 127),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z512,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z512⟩,⟨Z1266,(zp true [14,19,47] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2179,(zp false [6,23] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨(R u64 Z3063 64),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z776,(zp true [47,59] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1490,(zp true [19,31,38] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.1.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3393,(zp false [6,20,23] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 9 0 (by decide)),(zp false [6,20,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z812,(zp true [7,11,19] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1506,(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),Z1506,Z1506⟩,⟨bk45.2.1.2.2.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z164,(zb 33 2 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z164⟩,⟨Z1007,(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),Z1007,Z1007⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z349 u87 87),(zb 62 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1134,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨(R u102 Z1979 102),(zp false [3,5] [46] 0 1 (by decide)),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [21,35] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1279 u26 26),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2204 u110 110),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3080,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 14 2 (by decide)),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1572,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1572,Z1572⟩,⟨(R Z2486 u128 128),(zp false [20,23] [46] 0 1 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z193,(zb 41 0 (by decide)),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z193⟩,⟨(R Z1037 u92 92),(zp true [11,14,59] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1784,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1784,Z1784⟩,⟨(R u56 Z2647 56),(zp false [33,53] [40] 1 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z375 u16 16),(zp true [7,35] [32] 0 1 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1158,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1158,Z1158⟩,⟨Z2022,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2022,Z2022⟩,⟨(R u56 Z2856 56),(zp false [3,23,51] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z589,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z589,Z589⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [14,26,47] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk107.1.2.2.1.1,(zp false [9,30] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 19 3 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z941,(zp true [7,21,35] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1588,(zp true [21,31,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z244,(m.conC 10 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z244⟩,⟨(R Z1090 u87 87),(zp true [11,21,47] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1856,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1856,Z1856⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,5,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z392,(zp true [11,47] [32] 0 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z392⟩,⟨Z1204,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨(R u56 Z2066 56),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2970 u26 26),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,47] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1407 u92 92),(zp true [14,47,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3317,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 27 1 (by decide)),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.1⟩,⟨Z991,(zp true [7,28,47] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1626,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z1626,Z1626⟩,⟨bk49.1.2.2.1.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z300,(zb 55 3 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z300⟩,⟨Z1107,(zp true [11,31,41] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1884,(zp true [35,41,59] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u102 Z2770 102),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z455,(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z455⟩,⟨Z1222,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1222,Z1222⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,54] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk43.2.2.2.2.2.2,(zp false [5,9,24] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R Z748 u16 16),(zp true [38,47] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1435 u26 26),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk45.1.2.2.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3357,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 0 (by decide)),(zp false [6,23,33] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z822,(zp true [7,11,59] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R Z1514 u94 94),(zp true [19,41,59] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [18,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z176,(zb 34 2 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z176⟩,⟨Z1015,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1015,Z1015⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [22,38,62] [] 0 0 (by decide)) u87 87) u127 127),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z353,(zb 62 3 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z353⟩,⟨(R Z1143 u94 94),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u102 Z1988 102),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u56 Z2844 56),(zp false [3,20,23] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [21,41] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1286 90),(zp true [14,21,47] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,51] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3102 u92 92),(zp false [5,17,53] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 17 0 (by decide)),(zp false [6,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z904 u26 26),(zp true [7,14,26] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1576,(zp true [21,26,38] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.1.1.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 41 5 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.1.1⟩,⟨(R Z1041 u92 92),(zp true [11,19,28] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,47,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2663,(zp false [39,57] [40] 1 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z380,(zp true [7,47] [16] 1 0 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z380⟩,⟨Z1162,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z2043,(zp false [3,39] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z596,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z596,Z596⟩,⟨Z1362,(zp true [14,28,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3218 64),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 20 4 (by decide)),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.1⟩,⟨Z960,(zp true [7,21,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1592,(zp true [21,35,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z261,(zb 48 5 (by decide)),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z261⟩,⟨Z1095,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z1095,Z1095⟩,⟨Z1863,(zp true [31,35,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.1.1,(zp false [3,5,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z396,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z396⟩,⟨(R u56 Z1208 56),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u102 Z2076 102),(zp false [5,20] [40] 1 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u126 Z2983 126),(zp false [3,39,57] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1411 u92 92),(zp true [19,21,26] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3321,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 29 0 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.1⟩,⟨Z995,(zp true [7,31,38] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u64 Z1632 64),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z320,(zb 57 2 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z320⟩,⟨Z1111,(zp true [11,35,41] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1888,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1888,Z1888⟩,⟨Z2787,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z483 u26 26),(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z483 u26 26)⟩,⟨Z1244,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u127 127),Z1244,Z1244⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z753,(zp true [41,47] [32] 0 1 (by decide)),Z753,Z753⟩,⟨Z1466,(zp true [19,26,31] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3375,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 11 5 (by decide)),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R Z826 u78 78),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1521,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1521,Z1521⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z185,(zb 35 3 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z185⟩,⟨Z1021,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨(R Z1754 u38 38),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk113.2.1.1.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z359,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z359⟩,⟨Z1149,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨(R (R u102 Z1994 102) u110 110),(zp false [3,18] [46] 0 1 (by decide)),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [3,20,30] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [21,47] [32] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1306,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨(R u43 Z2225 43),(zp false [9,17] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk45.2.2.2.2.1.2,(zp false [5,18,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 4 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨(R Z908 u26 26),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1580,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1580,Z1580⟩,⟨bk49.1.2.1.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 42 5 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.2.1⟩,⟨Z1057,(zp true [11,19,59] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨bk107.1.2.1.1.1,(zp true [28,31,59] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2674,(zp false [51,57] [40] 1 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z384,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z384⟩,⟨Z1166,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1166,Z1166⟩,⟨Z2048,(zp false [3,51] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z612 u92 92),(zp true [26,38] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1385,(zp true [14,35,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2242,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2242,Z2242⟩,⟨(R u64 Z3270 64),(zp false [5,23,53] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z88,(zb 23 1 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z88⟩,⟨Z982,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z982,Z982⟩,⟨Z1610,(zp true [21,38,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.1.1.1,(zp false [23,51] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z276,(zb 51 4 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z276⟩,⟨Z1099,(zp true [11,26,31] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1874,(zp true [31,41,59] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z401,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z401⟩,⟨Z1212,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1212,Z1212⟩,⟨Z2082,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨(R u90 Z2987 90),(zp false [5,6,20] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [31,59] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1421,(zp true [19,21,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3326,(zp false [5,51,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,(zb 29 4 (by decide)),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z141⟩,⟨Z999,(zp true [7,35,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u64 Z1640 64),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z326,(zb 59 0 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z326⟩,⟨Z1115,(zp true [11,41,47] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp true [38,47,59] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2796 56),(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [14,47] [32] 0 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u90 Z501 90)⟩,⟨(R (R Z1252 u87 87) u120 120),(zp true [14,19,26] [] 0 0 (by decide)),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2176,(zp false [6,20] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z3052,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨Z773,(zp true [47,59] [16] 0 0 (by decide)),Z773,Z773⟩,⟨Z1474,(zp true [19,28,35] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,30] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3382,(zp false [6,17,54] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 13 3 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1540 u26 26),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [18,53] [40] 1 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z189,(zb 38 0 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z189⟩,⟨Z1028,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z1028,Z1028⟩,⟨(R u102 Z1769 102),(zp true [26,28,47] [] 0 0 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2626,(zp false [30,53] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z366,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z366⟩,⟨Z1153,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z2009,(zp false [3,23] [46] 0 1 (by decide)),Z2009,Z2009⟩,⟨(R u56 Z2852 56),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z579,(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),Z579,Z579⟩,⟨(R u90 Z1353 90),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.1.1.1,(zp false [9,23] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 18 2 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk1.1.2.2.2.1.1⟩,⟨(R u90 Z926 90),(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1584,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 4 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1067,(zp true [11,21,31] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1841,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1841,Z1841⟩,⟨Z2678,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩⟩,⟨⟨Z388,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z388⟩,⟨Z1172,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1172,Z1172⟩,⟨Z2056,(zp false [5,6] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2946,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z617 u92 92),(zp true [28,35] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1399,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1399,Z1399⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 (R u56 Z3281 56) 64),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 2 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z986,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z986,Z986⟩,⟨(R (R Z1622 u87 87) u127 127),(zp true [21,41,59] [] 0 0 (by decide)),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨bk49.1.2.2.1.1,(zp false [23,54] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u102 Z286 102),(zb 53 2 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u102 Z286 102)⟩,⟨Z1103,(zp true [11,28,35] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1878,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z1878,Z1878⟩,⟨(R u56 Z2747 56),(zp false [3,9,20] [] 0 0 (by decide)),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z429,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z429⟩,⟨(R u56 Z1217 56),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u102 Z2090 102),(zp false [5,51] [40] 1 0 (by decide)),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2999,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z697 u16 16),(zp true [35,59] [32] 0 1 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1431,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1431,Z1431⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3341,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z160,(zb 31 2 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z160⟩,⟨Z1003,(zp true [7,41,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R (R Z1672 u92 92) u94 94),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨bk113.2.1.1.1.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z341,(zb 59 5 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z341⟩,⟨Z1127,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1127,Z1127⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(zp false [3,17,39] [] 0 0 (by decide)),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [19,47] [16] 1 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.1.1⟩,⟨Z1267,(zp true [14,19,59] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2195,(zp false [6,24] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨(R u64 Z3065 64),(zp false [5,17,18] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z808,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),Z808,Z808⟩,⟨Z1492,(zp true [19,31,47] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk109.1.2.1.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3394,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 1 (by decide)),(zp false [6,20,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z813,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z813,Z813⟩,⟨Z1507,(zp true [19,38,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.2.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z165,(zb 33 3 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z165⟩,⟨Z1008,(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),Z1008,Z1008⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [22,35,62] [] 0 0 (by decide)) u87 87) u127 127),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z350 u87 87),(m.conC 6 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1137,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1137,Z1137⟩,⟨(R u102 Z1981 102),(zp false [3,6] [46] 0 1 (by decide)),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u56 Z2841 56),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,35] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1281 90),(zp true [14,21,31] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2206 u110 110),(zp false [6,30] [40] 1 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3092,(zp false [5,17,30] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 14 3 (by decide)),(zp false [6,30,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,14,19] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1573,(zp true [21,26,28] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z194,(zb 41 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z194⟩,⟨Z1038,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),Z1038,Z1038⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2648,(zp false [39,51] [40] 1 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z377 u16 16),(zp true [7,38] [32] 0 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨Z1159,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z2028,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2028,Z2028⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,33] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(zp false [5,20,54] [] 0 0 (by decide)),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 0 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z957,(zp true [7,21,38] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1589,(zp true [21,31,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.2.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z247,(zb 47 5 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z247⟩,⟨(R Z1091 u87 87),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,(zp true [28,47,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.2.1.2.1,(zp false [3,5,24] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z393,(zp true [11,59] [32] 0 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),Z393⟩,⟨(R u56 Z1205 56),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2067,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2067,Z2067⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [3,39,51] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,59] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1408 u92 92),(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3318,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 27 3 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.1⟩,⟨Z992,(zp true [7,28,59] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1627,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1627,Z1627⟩,⟨bk49.1.2.2.1.2.1,(zp false [24,39] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z308,(m.conC 9 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),Z308⟩,⟨Z1108,(zp true [11,31,59] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1885,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z1885,Z1885⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z459,(zp true [14,21] [32] 0 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z459⟩,⟨Z1238,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1238,Z1238⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,9] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z749 u16 16),(zp true [38,59] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1436 u26 26),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk45.1.2.1.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3359,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 11 1 (by decide)),(zp false [6,23,53] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z823,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z823,Z823⟩,⟨(R Z1515 u94 94),(zp true [19,47,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [18,24] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z177,(zb 35 0 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z177⟩,⟨Z1016,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z354,(zb 62 4 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z354⟩,⟨(R Z1145 u94 94),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R u102 Z1990 102) u110 110),(zp false [3,17] [40] 1 0 (by decide)),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [3,20,24] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u90 Z1287 90),(zp true [14,21,59] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,54] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [5,17,54] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 17 1 (by decide)),(zp false [6,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z905 u26 26),(zp true [7,14,28] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1577,(zp true [21,26,41] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 0 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1042,(zp true [11,19,31] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2664,(zp false [51,53] [40] 1 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z381,(zp true [7,47] [32] 0 1 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z381⟩,⟨Z1163,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z2044,(zp false [3,39] [46] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2863 56),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z602,(R (R (zp true [22,62] [16] 1 0 (by decide)) u87 87) u127 127),Z602,Z602⟩,⟨Z1365,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3220 64),(zp false [5,23,30] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 5 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z962,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z962,Z962⟩,⟨Z1599,(zp true [21,35,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z268,(zb 51 0 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z268⟩,⟨Z1096,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1096,Z1096⟩,⟨Z1866,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1866,Z1866⟩,⟨bk113.2.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z397,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z397⟩,⟨Z1209,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨(R u102 Z2077 102),(zp false [5,23] [40] 1 0 (by decide)),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u126 Z2984 126),(zp false [3,51,54] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,38] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1418,(zp true [19,21,28] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3322,(zp false [5,30,33] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 1 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.1⟩,⟨Z996,(zp true [7,31,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u64 Z1634 64),(R (R (zp true [22,26,62] [] 0 0 (by decide)) u87 87) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z321,(zb 57 3 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z321⟩,⟨Z1112,(zp true [11,35,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1889,(zp true [38,41,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2789 56),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u90 Z488 90)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2155,(zp false [6,17] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z758,(zp true [41,59] [32] 0 1 (by decide)),Z758,Z758⟩,⟨Z1467,(zp true [19,26,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.2.1.1.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3376,(zp false [6,17,39] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 13 0 (by decide)),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.1⟩,⟨(R Z827 u78 78),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1522,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1522,Z1522⟩,⟨Z2435,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z186,(zb 35 5 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z186⟩,⟨Z1022,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z1022,Z1022⟩,⟨Z1755,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u127 127),Z1755,Z1755⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z360,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z360⟩,⟨Z1150,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨(R (R u102 Z1995 102) u110 110),(zp false [3,20] [40] 1 0 (by decide)),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [3,20,39] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z559,(zp true [21,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u90 Z1341 90),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,17] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [5,20,23] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 5 (by decide)),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.2.2⟩,⟨(R u90 Z920 90),(zp true [7,19,35] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1581,(zp true [21,28,31] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.2.1.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 44 0 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.2.2⟩,⟨Z1063,(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),Z1063,Z1063⟩,⟨Z1833,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1833,Z1833⟩,⟨(R Z2675 u120 120),(zp false [53,54] [40] 1 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z385,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z385⟩,⟨Z1167,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1167,Z1167⟩,⟨Z2049,(zp false [3,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z614 u92 92),(zp true [26,47] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1386,(zp true [14,35,59] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 (R u56 Z3272 56) 64),(zp false [5,23,57] [] 0 0 (by decide)),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 4 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨(R Z983 u87 87),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1619 u87 87),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2521 113),(zp false [23,51] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z277 102),(zb 51 5 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u102 Z277 102)⟩,⟨Z1100,(zp true [11,26,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1875,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1875,Z1875⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z402,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z402⟩,⟨Z1213,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z2084,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2084,Z2084⟩,⟨(R u90 Z2988 90),(zp false [5,6,23] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1422,(zp true [19,21,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3328,(zp false [5,51,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,(m.conC 5 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z146⟩,⟨Z1000,(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),Z1000,Z1000⟩,⟨(R u64 Z1643 64),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z328,(zb 59 1 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z328⟩,⟨Z1122,(zp true [11,41,59] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2797 56),(zp false [3,17,20] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [14,59] [32] 0 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u90 Z505 90)⟩,⟨(R Z1253 u120 120),(zp true [14,19,28] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2177,(zp false [6,20] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R u64 Z3053 64),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z774,(zp true [47,59] [16] 1 0 (by decide)),Z774,Z774⟩,⟨Z1475,(zp true [19,28,59] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk109.1.2.2.1.1,(zp false [17,30] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3388,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 13 5 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R Z2483 u110 110),(zp false [18,54] [40] 1 0 (by decide)),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z190,(zb 38 2 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z190⟩,⟨Z1031,(zp true [11,14,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u102 Z1770 102),(zp true [26,28,59] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2628,(zp false [30,54] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z369,(zp true [7,28] [32] 0 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z369⟩,⟨Z1154,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z2018,(zp false [3,24] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2853 56),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [22,26] [32] 0 0 (by decide)) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,24] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 3 (by decide)),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨(R u90 Z927 90),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1585,(zp true [21,31,35] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 47 0 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1068,(zp true [11,21,35] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1847,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1847,Z1847⟩,⟨(R Z2679 u120 120),(zp false [3,5,17] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z389,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z389⟩,⟨Z1173,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1173,Z1173⟩,⟨(R u56 Z2057 56),(zp false [5,6] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2949,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z618,(zp true [28,38] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1400,(zp true [14,41,47] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 (R u56 Z3282 56) 64),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 26 0 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk1.2.1.1.1.2.2⟩,⟨(R Z988 u87 87),(zp true [7,26,28] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u102 Z289 102),(zb 53 3 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),(R u102 Z289 102)⟩,⟨Z1104,(zp true [11,28,41] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1879,(zp true [35,38,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R (R Z2759 u38 38) u62 62),(zp false [3,9,39] [] 0 0 (by decide)),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.2⟩,⟨Z1218,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),Z1218,Z1218⟩,⟨Z2093,(zp false [5,51] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,9,18] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z724,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z724,Z724⟩,⟨Z1432,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1432,Z1432⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3351,(zp false [6,9,20] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,(m.conC 11 (by decide)),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z161⟩,⟨Z1004,(zp true [7,41,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z344,(m.conC 0 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z344⟩,⟨Z1128,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z1128,Z1128⟩,⟨(R u102 Z1972 102),(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [3,17,51] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [19,59] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.1⟩,⟨(R Z1275 u26 26),(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2201,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z2201,Z2201⟩,⟨Z3067,(zp false [5,17,20] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z809,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z809,Z809⟩,⟨Z1503,(zp true [19,31,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.2.1.2.1.1,(zp false [17,53] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3395,(zp false [6,20,33] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
