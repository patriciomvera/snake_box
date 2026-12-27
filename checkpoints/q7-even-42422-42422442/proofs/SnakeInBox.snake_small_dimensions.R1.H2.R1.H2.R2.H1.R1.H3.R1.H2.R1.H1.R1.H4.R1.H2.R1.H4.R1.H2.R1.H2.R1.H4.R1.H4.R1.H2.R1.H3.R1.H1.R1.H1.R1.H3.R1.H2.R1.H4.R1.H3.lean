import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s22638 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 878288798419763216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 13691617356) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710733) (lf 10738532360) (lf 59928551710733) (lf 59928551710733)) (lf 136905372803301)) (node (node (lf 110512261177481) (lf 1144024269602144328) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228259879) (lf 9371900852629469298742) (lf 4228259879) (lf 4228259879)) (node (lf 132505178595529) (lf 8560226080294565445652) (lf 132505178595529) (lf 132505178595529)) (lf 62129856946281)) (node (node (lf 44533509398541) (lf 11543969816) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282405033) (lf 139652204838996) (lf 12282405033) (lf 12282405033)) (lf 8120901717) (lf 1007723)) (node (node (lf 12282159239) (lf 8855337962174994251806) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 1826976) (lf 46734412161093) (lf 46734412161093)) (lf 123709622460577) (lf 3424585))) (node (node (node (lf 1409359877) (lf 107214464598046) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 109964049154120) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 8560226073697495678984) (lf 130305886822541) (lf 130305886822541)) (lf 7449976939)) (node (node (lf 13624500363) (lf 864774701002719248) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 1117004870659801164) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 12751994942) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1085498367919587536)) (node (node (lf 97316510998665) (lf 1080969473886650392) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711688361) (lf 1044957718224109576) (lf 16711688361) (lf 16711688361)) (lf 14564270233) (lf 1148555359906676926)) (node (node (lf 10671579283) (lf 131951999451166) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 1004410480452206634) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1990891) (lf 3539285))) (node (node (node (lf 4764803079) (lf 12081004707) (lf 4764803079) (lf 4764803079)) (node (lf 97318121808009) (lf 1080976072835465292) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532684431) (lf 104463000387596) (lf 131405532684431) (lf 131405532684431)) (lf 1639370194860933196)) (node (node (lf 918828891648401546) (lf 918833289694380048) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080969475564830864) (lf 112163608428616) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9003002018649834406084) (lf 6567833615037838524454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641205941)) (node (node (lf 12013723795) (lf 139648178307096) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 14161117196) (lf 516151) (lf 516151)) (lf 2056403) (lf 3408153)) (node (node (lf 105014031999119) (lf 1080969474960392232) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 1098994319501459506) (lf 57729259970569) (lf 57729259970569)) (lf 15638241477) (lf 3162467))) (node (node (node (lf 40134926016521) (lf 1474723) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119232770189) (lf 16644472952) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 7674701296663068655630) (lf 62127843434513) (lf 62127843434513)) (lf 7584211023)) (node (node (lf 113810124955783) (lf 131951059927056) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 8855392031758801862734) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 8781505959779352690736) (lf 1777875) (lf 1777875)) (lf 16577880247)) (node (node (lf 954862087250813074) (lf 927840489888661534) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 139650863194270) (lf 1062972117538930708) (lf 139650863194270) (lf 139650863194270)) (lf 794719) (lf 3457321)) (node (node (lf 864779649745617040) (lf 9371900844932887904296) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560262142083443753096) (lf 15570985064) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911047) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 15033794656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551661581) (lf 90169080578056) (lf 59928551661581) (lf 59928551661581)) (lf 136904835899561)) (node (node (lf 7379454313395251101828) (lf 954876383787122766) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600049) (lf 131953610063926) (lf 7449600049) (lf 7449600049)) (node (lf 132505178595473) (lf 11007164452) (lf 132505178595473) (lf 132505178595473)) (lf 62129722695729)) (node (node (lf 10035389090457605750796) (lf 918833290231250968) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953510041) (lf 136355548954736) (lf 12953510041) (lf 12953510041)) (lf 6510288921) (lf 2089087)) (node (node (lf 10330573011789929414664) (lf 112160789856286) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747322053) (lf 1044957720103157796) (lf 117111747322053) (lf 117111747322053)) (lf 1013431976714698912) (lf 3391821))) (node (node (node (lf 4630814725) (lf 918841536971112478) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 123158188687456) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 6493893502061884063756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846266603)) (node (node (lf 1140957189) (lf 810734804009205776) (lf 1140957189) (lf 1140957189)) (node (lf 62125695639569) (lf 1008919579114340430) (lf 62125695639569) (lf 62125695639569)) (node (lf 942163) (lf 13959954512) (lf 942163) (lf 942163)) (lf 1085498367650955440)) (node (node (lf 114910844559501) (lf 109961363914776) (lf 114910844559501) (lf 114910844559501)) (node (lf 1116998272919437480) (lf 1004380791624548364) (lf 1116998272919437480) (lf 1116998272919437480)) (lf 778315) (lf 3293443)) (node (node (lf 156136825323532) (lf 105565197238312) (lf 156136825323532) (lf 156136825323532)) (node (lf 6912860231) (lf 14966669354) (lf 6912860231) (lf 6912860231)) (lf 1990819) (lf 3490135))) (node (node (node (lf 13355786375) (lf 1597612) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 954876382780489806) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 6493920524759159963662) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057823917)) (node (node (lf 2080514063) (lf 12080775184) (lf 2080514063) (lf 2080514063)) (node (lf 133602945179827) (lf 9150539933640156676168) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002017000365523092) (lf 96768163708966) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1117027414004367540)) (node (node (lf 1677893637) (lf 7600815249972386922526) (lf 1677893637) (lf 1677893637)) (node (lf 1040447) (lf 1004393985898496014) (lf 1040447) (lf 1040447)) (lf 2056347) (lf 3522841)) (node (node (lf 8191210140627843072142) (lf 8265042157312772997160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 14966833214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906676901) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 139650057355331) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577765) (lf 954868686333313078) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 747685509006147604) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735783)) (node (node (lf 927828394321764490) (lf 810734804546076696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437512784544503578662) (lf 131955220676686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777815) (lf 114361155321906) (lf 1777815) (lf 1777815)) (lf 2039929)) (node (node (lf 1237015) (lf 1116991674238566430) (lf 1237015) (lf 1237015)) (node (lf 12953575585) (lf 122606956314666) (lf 12953575585) (lf 12953575585)) (lf 1843423) (lf 3244337)) (node (node (lf 1008911880453030032) (lf 9371954888128416448552) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5167996939) (lf 15839420524) (lf 5167996939) (lf 5167996939)) (lf 1908841) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 900827138058944536) (lf 1335431) (lf 1335431)) (node (lf 3691323431) (lf 105565331554358) (lf 3691323431) (lf 3691323431)) (node (lf 100344827939109294114947084) (lf 91268592222216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506789159081)) (node (node (lf 1138699) (lf 1144030866671910996) (lf 1138699) (lf 1138699)) (node (lf 4228210703) (lf 918844288031883336) (lf 4228210703) (lf 4228210703)) (node (lf 132506252353741) (lf 792727003643379754) (lf 132506252353741) (lf 132506252353741)) (lf 13577312605488510795824)) (node (node (lf 88520417992845) (lf 1116991673835913240) (lf 88520417992845) (lf 88520417992845)) (node (lf 16711606425) (lf 1004379691844468744) (lf 16711606425) (lf 16711606425)) (lf 15101272277) (lf 14093884494345342271550)) (node (node (lf 1261056275853246472) (lf 8265096195010743402526) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 117111478853765) (lf 1004399485067329574) (lf 117111478853765) (lf 117111478853765)) (lf 1925349) (lf 3408207))) (node (node (node (lf 13221568645) (lf 1144021518340046878) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 918844287226576968) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 747685508469276684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040943819)) (node (node (lf 112711552835723) (lf 7822176171160722800656) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833321) (lf 1080980471687282772) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 7674593222366639472676) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138)) (node (node (lf 6493974569610265067656) (lf 8855392002071987912728) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1116998272785121432) (lf 950350790235832332) (lf 1116998272785121432) (lf 1116998272785121432)) (lf 12765696389844770111562) (lf 3178761)) (node (node (lf 1288081174635470862) (lf 8264961092519480180776) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 13490512007) (lf 950373882396278832) (lf 13490512007) (lf 13490512007)) (lf 7852597349) (lf 3318163))) (node (node (node (lf 11208417415) (lf 109964250480712) (lf 11208417415) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 1144027567130394702) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412365) (lf 792721504877281294) (lf 53331750412365) (lf 53331750412365)) (lf 1067481769849749676)) (node (node (lf 43432789794823) (lf 918839886764146704) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089971177395601554) (lf 136352864600136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 127554489745446) (lf 729111) (lf 729111)) (lf 8523817079)) (node (node (lf 117108257235091) (lf 92369580261406) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216672799) (lf 1004417075643023374) (lf 69823216672799) (lf 69823216672799)) (lf 794717) (lf 3359007)) (node (node (lf 123705863954585) (lf 9371864816135868874792) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 1062965524495695952) (lf 114912455598217) (lf 114912455598217)) (lf 9003074085041038983332) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 1572899) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707655931444491223180) (lf 109963377180726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 882793497827508244) (lf 53331750363153) (lf 53331750363153)) (lf 140203773452495)) (node (node (lf 9346855575561) (lf 7379454317788934766616) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292339) (lf 9150593983432754987092) (lf 12819292339) (lf 12819292339)) (node (lf 1827015) (lf 127556100358206) (lf 1827015) (lf 1827015)) (lf 1693419988264484952)) (node (node (lf 10268893331) (lf 9150404802561591132190) (lf 10268893331) (lf 10268893331)) (node (lf 1597507) (lf 116011631378500) (lf 1597507) (lf 1597507)) (lf 1843297) (lf 3506487)) (node (node (lf 1351843) (lf 139649252048936) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 5239505895649074839560) (lf 15772262603) (lf 15772262603)) (lf 66528037642281) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (node (lf 1035927981128999074) (lf 1080963978207559734) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912724082829) (lf 7231979435594699227144) (lf 114912724082829) (lf 114912724082829)) (lf 8855486620552901755048)) (node (node (lf 13624254603) (lf 16644333688) (lf 13624254603) (lf 13624254603)) (node (lf 7449403407) (lf 1080973874617516104) (lf 7449403407) (lf 7449403407)) (node (lf 123709085524113) (lf 936845490254381104) (lf 123709085524113) (lf 123709085524113)) (lf 132507192074417)) (node (node (lf 97316511015049) (lf 900825488791502872) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148088985) (lf 1004396184519131144) (lf 12148088985) (lf 12148088985)) (lf 15101272265) (lf 140204578824383)) (node (node (lf 10805780617) (lf 9371900839435329765406) (lf 10805780617) (lf 10805780617)) (node (lf 125908377182341) (lf 1044957720237375526) (lf 125908377182341) (lf 125908377182341)) (lf 1925351) (lf 3375445))) (node (node (node (lf 11074183301) (lf 11274616867) (lf 11074183301) (lf 11074183301)) (node (lf 11342766245) (lf 1117002670831239240) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 7674593209172499939340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9224444023324234301610)) (node (node (lf 112711552835717) (lf 98967590404112) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751733905) (lf 1144037463540351072) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726248130400632900) (lf 96768029491236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1675403390463279188)) (node (node (lf 7674638256168252850312) (lf 9150593950447406153752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1007667) (lf 1044951121422778380) (lf 1007667) (lf 1007667)) (lf 2056413) (lf 3457297)) (node (node (lf 88521357582479) (lf 918839888374759464) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 1071979318672736304) (lf 1646665) (lf 1646665)) (lf 7852564517) (lf 3473761))) (node (node (node (lf 13745036271623) (lf 123158390014048) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053936882281627786) (lf 14228553812) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 7674611224670521081870) (lf 62127843434569) (lf 62127843434569)) (lf 62129856897103)) (node (node (lf 87420906365063) (lf 109960827043856) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 116561923440716) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 104465013653546) (lf 974919) (lf 974919)) (lf 17114800375)) (node (node (lf 117110136316053) (lf 819754098831573022) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200686117023) (lf 116009215361044) (lf 140200686117023) (lf 140200686117023)) (lf 15101305045) (lf 3490079)) (node (node (lf 106113677861009) (lf 9371873823335123632168) (lf 106113677861009) (lf 106113677861009)) (node (lf 7969930299079227113608) (lf 13959323728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577798375) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 918844288233209928) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288686631) (lf 113261912113206) (lf 3288686631) (lf 3288686631)) (node (lf 123709085573325) (lf 6494019607249497178132) (lf 123709085573325) (lf 123709085573325)) (lf 1144046262788374734)) (node (node (lf 44531361898505) (lf 819749700382408728) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282290327) (lf 131955623329876) (lf 12282290327) (lf 12282290327)) (node (lf 2023575) (lf 129755526299716) (lf 2023575) (lf 2023575)) (lf 1121531563521933528)) (node (node (lf 10671546515) (lf 954868684722700318) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 130856850292846) (lf 1614019) (lf 1614019)) (lf 1585320401457348688) (lf 3162439)) (node (node (lf 1351717) (lf 954863188104085558) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 6493893499862860808200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132506789404873) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 13825835086) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162629) (lf 6125057697579801018376) (lf 59928820162629) (lf 59928820162629)) (lf 132506789388489)) (node (node (lf 110512261243017) (lf 1008918479804039244) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288653839) (lf 9150593966940080570422) (lf 3288653839) (lf 3288653839)) (node (lf 114912858284177) (lf 114359142055956) (lf 114912858284177) (lf 114912858284177)) (lf 62129856946225)) (node (node (lf 44533509398537) (lf 819754098428919832) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282405017) (lf 131956428636256) (lf 12282405017) (lf 12282405017)) (lf 5973385241) (lf 17114816755)) (node (node (lf 6715326495144419672198) (lf 9150485867354883948574) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55530505183301) (lf 1004393987374891044) (lf 55530505183301) (lf 55530505183301)) (lf 1013431976714764496) (lf 3457353))) (node (node (node (lf 2483101701) (lf 819744752982736926) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 112163072409676) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132676) (lf 114358336749576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315742795)) (node (node (lf 7453250302387237781643) (lf 7822104113566684741648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288670225) (lf 13691781196) (lf 3288670225) (lf 3288670225)) (node (lf 8855446076609906933904) (lf 936856485370658884) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1085498367919587504)) (node (node (lf 114908697043081) (lf 1116998270905679896) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711688345) (lf 1062972116733624328) (lf 16711688345) (lf 16711688345)) (lf 16711884953) (lf 1148553160883421374)) (node (node (lf 10671579275) (lf 136350046027806) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172895966150788) (lf 1071979318270083114) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925315) (lf 3359063))) (node (node (node (lf 9597689991) (lf 1409059) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 1117004869854494796) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297862) (lf 107761535320076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057873069)) (node (node (lf 918828891447050372) (lf 927840488949137424) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 9150512912042392404040) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 7010555472807673069606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641074869)) (node (node (lf 7748434236364146507923) (lf 864783498035396638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 14966423564) (lf 4228309023) (lf 4228309023)) (lf 1728667) (lf 3424537)) (node (node (lf 8191075032088930599054) (lf 12886278184) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874249) (lf 950373883335802942) (lf 57729796874249) (lf 57729796874249)) (lf 15638241445) (lf 3309923))) (node (node (node (lf 40134926082057) (lf 1597620) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 1144050656874578040) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 104463134605326) (lf 53331750395977) (lf 53331750395977)) (lf 8523735119)) (node (node (lf 711647915559436422) (lf 136349106503696) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1098977826827436180) (lf 116562057658446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827033) (lf 104465416306736) (lf 1827033) (lf 1827033)) (lf 17114783975)) (node (node (lf 7822230218758660702340) (lf 954862087652933662) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1144019871287656606) (lf 1098994317488193556) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 778319) (lf 3359023)) (node (node (lf 1008894837821472912) (lf 8855446054063609479208) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663051) (lf 1071986467847127148) (lf 1663051) (lf 1663051)) (lf 16040911015) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 16107536496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947140) (lf 6494001586253917896712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 128108474212521)) (node (node (lf 7379454317793297612932) (lf 13826023502) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449485327) (lf 136351656640566) (lf 7449485327) (lf 7449485327)) (node (lf 123709085556937) (lf 792724804620124198) (lf 123709085556937) (lf 123709085556937)) (lf 62129722499121)) (node (node (lf 10035389090457605750792) (lf 927840489486008344) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16711688375) (lf 139654083887216) (lf 16711688375) (lf 16711688375)) (lf 8120901705) (lf 14093884496544902529118)) (node (node (lf 1261056275853262868) (lf 8855364983772758523934) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125907840344261) (lf 1071979317867429924) (lf 125907840344261) (lf 125907840344261)) (lf 1013431976446263456) (lf 3440973))) (node (node (node (lf 9463472261) (lf 954870333990141982) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 131954281709680) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 7674485122781442850828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726091)) (node (node (lf 5167521805) (lf 9150296708473952649232) (lf 5167521805) (lf 5167521805)) (node (lf 1369155862660448272) (lf 13825998926) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 679955) (lf 15570567272) (lf 679955) (lf 679955)) (lf 1085497268139327664)) (node (node (lf 97317584773257) (lf 112160387203096) (lf 97317584773257) (lf 97317584773257)) (node (lf 1116998272919437464) (lf 950340894631034892) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 680011) (lf 3326211)) (node (node (lf 1302559) (lf 1116991674909655080) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 950357389721616432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8929278100447367282850) (lf 3539287))) (node (node (node (lf 10134610055) (lf 100067639058486) (lf 10134610055) (lf 10134610055)) (node (lf 11879653513) (lf 1080977172347093070) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092016033906830) (lf 81373390077966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057627309)) (node (node (lf 43432789811215) (lf 864791193677381648) (lf 43432789811215) (lf 43432789811215)) (node (lf 819754100241744018) (lf 116561655005256) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 729171) (lf 97867675353126) (lf 729171) (lf 729171)) (lf 1103514964915290292)) (node (node (lf 5704458261) (lf 8264898036627138740254) (lf 5704458261) (lf 5704458261)) (node (lf 8523341855) (lf 1004396184921784334) (lf 8523341855) (lf 8523341855)) (lf 9224371956932425629850) (lf 3375389)) (node (node (lf 8191210140077751713934) (lf 109962437656616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485861384) (lf 1062972120760156228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443547845) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 1008913531129298998) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 12886392886) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 792721505279934484) (lf 53331750395921) (lf 53331750395921)) (lf 132507192058063)) (node (node (lf 927828394321764486) (lf 864778000074522648) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544503578646) (lf 136353267253326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728711) (lf 7674728344649111994430) (lf 1728711) (lf 1728711)) (lf 13872496543863466164312)) (node (node (lf 2080579607) (lf 12080889886) (lf 2080579607) (lf 2080579607)) (node (lf 106115691323553) (lf 116010289201200) (lf 106115691323553) (lf 106115691323553)) (lf 1827023) (lf 3359031)) (node (node (lf 303139) (lf 131952670539816) (lf 303139) (lf 303139)) (node (lf 7181295691) (lf 15839518828) (lf 7181295691) (lf 7181295691)) (lf 66528037642343) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 918841536568459288) (lf 1597575) (lf 1597575)) (node (lf 6912663591) (lf 900819993112412214) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939107644646129676) (lf 7010555456314998652936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 136904835670185)) (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (node (lf 7449600043) (lf 927851487286640712) (lf 7449600043) (lf 7449600043)) (node (lf 123709085556881) (lf 855777398426681386) (lf 123709085556881) (lf 123709085556881)) (lf 13577312605488242360368)) (node (node (lf 97316511015053) (lf 12080840728) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953493673) (lf 950340894362599432) (lf 12953493673) (lf 12953493673)) (lf 14564368585) (lf 115457101795695841518534718)) (node (node (lf 10805780631) (lf 8855392005370522796062) (lf 10805780631) (lf 10805780631)) (node (lf 125907571875973) (lf 1004400584578973734) (lf 125907571875973) (lf 125907571875973)) (lf 1990885) (lf 3457359))) (node (node (node (lf 10000375941) (lf 98967322124328) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 927851486481334344) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 792721504743063564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040943787)) (node (node (lf 95117487743109) (lf 8264898028930557345808) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 1117009268706312276) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 8560036937906308562980) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 7674566190327676371080) (lf 9150539907251877609496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 516147) (lf 1004393985764278284) (lf 516147) (lf 516147)) (lf 1827037) (lf 3211529)) (node (node (lf 10551960982613777367054) (lf 100066832859176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503843527) (lf 1044951123838697520) (lf 15503843527) (lf 15503843527)) (lf 7047258149) (lf 3375457))) (node (node (node (lf 13356032135) (lf 112162266964044) (lf 13356032135) (lf 13356032135)) (node (lf 129204227498123) (lf 1008922876843917396) (lf 129204227498123) (lf 129204227498123)) (node (lf 62127843434573) (lf 936836692953399310) (lf 62127843434573) (lf 62127843434573)) (lf 1957999)) (node (node (lf 5301854223) (lf 1080969473349779472) (lf 5301854223) (lf 5301854223)) (node (lf 12148170917) (lf 9372062992111659581512) (lf 12148170917) (lf 12148170917)) (node (lf 680007) (lf 7010555475006696325162) (lf 680007) (lf 680007)) (lf 8121147447)) (node (node (lf 117110136283283) (lf 9371702681051725103134) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341855) (lf 1071979316391034894) (lf 8523341855) (lf 8523341855)) (lf 6241820749) (lf 3408159)) (node (node (lf 106113677910161) (lf 8265069178910537269288) (lf 106113677910161) (lf 106113677910161)) (node (lf 128106595131529) (lf 1062972121565462608) (lf 128106595131529) (lf 128106595131529)) (lf 7449944167) (lf 3506545))) (node (node (node (lf 92918464454789) (lf 1573027) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062946280693907596) (lf 9150503894947532996662) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843385361) (lf 1044923084413141012) (lf 62127843385361) (lf 62127843385361)) (lf 9372026984762366017742)) (node (node (lf 26939175854093) (lf 7822176175558769311768) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282388631) (lf 123159530176596) (lf 12282388631) (lf 12282388631)) (node (lf 2023647) (lf 130854635290686) (lf 2023647) (lf 2023647)) (lf 1693419988130267224)) (node (node (lf 10671562903) (lf 100066161770526) (lf 10671562903) (lf 10671562903)) (node (lf 565315) (lf 116012436684880) (lf 565315) (lf 565315)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 1368227) (lf 100067639132214) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 720652915320127496) (lf 13758980235) (lf 13758980235)) (lf 62129453998121) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 1116992775226589238) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 8560145008904202862600) (lf 130306155323589) (lf 130306155323589)) (lf 9150634525732254580904)) (node (node (lf 10403045515) (lf 16644595832) (lf 10403045515) (lf 10403045515)) (node (lf 7449600015) (lf 13423345736) (lf 7449600015) (lf 7449600015)) (node (lf 132505178546321) (lf 11812470832) (lf 132505178546321) (lf 132505178546321)) (lf 132507191877809)) (node (node (lf 97317584773263) (lf 918839887301017624) (lf 97317584773263) (lf 97317584773263)) (node (lf 16711590057) (lf 1004399483054063624) (lf 16711590057) (lf 16711590057)) (lf 16711950553) (lf 140204310388927)) (node (node (lf 14563942553) (lf 9150593953745941037086) (lf 14563942553) (lf 14563942553)) (node (lf 8412670172896167502018) (lf 1071979318001647654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1990887) (lf 3391829))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 13423247432) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967751) (lf 7674638245168773726220) (lf 131405666967751) (lf 131405666967751)) (lf 1941613)) (node (node (lf 774698310208405636) (lf 11543904272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607913) (lf 16107700336) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762089264516544363790356) (lf 8560226089090658467876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641320661)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1007659) (lf 1071972719187050508) (lf 1007659) (lf 1007659)) (lf 1810587) (lf 3490065)) (node (node (lf 105014166282391) (lf 927847087629516840) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729259986953) (lf 1098994319367241776) (lf 57729259986953) (lf 57729259986953)) (lf 6778560549) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 136351522775160) (lf 13745036271621) (lf 13745036271621)) (node (lf 128654337392778) (lf 1144030865665278036) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523123217) (lf 7010555459613533536270) (lf 44535523123217) (lf 44535523123217)) (lf 7584211047)) (node (node (lf 113809185431687) (lf 113259361976336) (lf 113809185431687) (lf 113809185431687)) (node (lf 12148056213) (lf 131955086458956) (lf 12148056213) (lf 12148056213)) (node (lf 581655) (lf 8781587021274110623786) (lf 581655) (lf 581655)) (lf 16712130791)) (node (node (lf 117110136283269) (lf 105565197156382) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200551833759) (lf 950350790772703252) (lf 140200551833759) (lf 140200551833759)) (lf 15101305037) (lf 3522847)) (node (node (lf 123705863905425) (lf 8265096200508301541416) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560226109437932765320) (lf 1062977069569114216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638257863) (lf 3375481))) (node (node (node (lf 110512261111941) (lf 954873085252239432) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228259883) (lf 8265096208204882935862) (lf 4228259883) (lf 4228259883)) (node (lf 132505178595533) (lf 7674638249566820237332) (lf 132505178595533) (lf 132505178595533)) (lf 1144046262788341966)) (node (node (lf 44533509398543) (lf 954857689203769368) (lf 44533509398543) (lf 44533509398543)) (node (lf 16577388711) (lf 9372026969911710318676) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002143725928598) (lf 129756331606096) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056315)) (node (node (lf 12282159251) (lf 1080969474289303582) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 134154579869812) (lf 1630403) (lf 1630403)) (lf 1585320401457315920) (lf 3293511)) (node (node (lf 1315073083908046852) (lf 12215222326) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1679437) (lf 720657313366704136) (lf 1679437) (lf 1679437)) (lf 136904835915977) (lf 3539327))))) (node (node (node (node (node (lf 1138821) (lf 918841536031588368) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 1008922876307046484) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 6493992579054663139336) (lf 44535388872717) (lf 44535388872717)) (lf 132506789388457)) (node (node (lf 6198790635083801870468) (lf 13691543628) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449485351) (lf 123157516910646) (lf 7449485351) (lf 7449485351)) (node (lf 132506252353743) (lf 130851816718356) (lf 132506252353743) (lf 132506252353743)) (lf 62129856716849)) (node (node (lf 10035244958226898321416) (lf 105565197107224) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16711606453) (lf 136354475212896) (lf 16711606453) (lf 16711606453)) (lf 6510288969) (lf 17114816747)) (node (node (lf 1253401) (lf 109961766567966) (lf 1253401) (lf 1253401)) (node (lf 42336097181701) (lf 1004399484933111844) (lf 42336097181701) (lf 42336097181701)) (lf 8302034753247350751392) (lf 3539273))) (node (node (node (lf 2483134469) (lf 878301993499017246) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 113262584037454) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 127552476479496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960523)) (node (node (lf 1155085) (lf 83572547584016) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 1144026468424073292) (lf 7583703081) (lf 7583703081)) (node (lf 8855446076609772716176) (lf 13154648132) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8892402629997261095088)) (node (node (lf 97317584773261) (lf 12886147096) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711491737) (lf 1071979315988381704) (lf 16711491737) (lf 16711491737)) (lf 761931) (lf 9408965512754617893054)) (node (node (lf 86871821664394) (lf 139648580960286) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630279) (lf 1099000916034355242) (lf 1630279) (lf 1630279)) (lf 1925283) (lf 3424599))) (node (node (node (lf 10134560903) (lf 1409187) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 13691682892) (lf 11342749833) (lf 11342749833)) (node (lf 8191291231262545068174) (lf 114358605185036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 130307900154029)) (node (node (lf 918828891648401540) (lf 1080962876280012816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7717969971) (lf 113263120072776) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406036) (lf 7674638259462424887334) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134705544077493)) (node (node (lf 1220629) (lf 7379454321087469649950) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 950340894765252622) (lf 8523341879) (lf 8523341879)) (lf 2056395) (lf 3473689)) (node (node (lf 8191210140627843104918) (lf 1144019869743693864) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877828) (lf 1044957721847988286) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16443613413) (lf 3211625))) (node (node (node (lf 79791760605864921497911300) (lf 139650057355299) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 17047126142) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 114358739402766) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735787)) (node (node (lf 7600770206283894702214) (lf 139647641436176) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499191) (lf 9371900865823608832078) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 8560172052492199690288) (lf 1777863) (lf 1777863)) (lf 17114783927)) (node (node (lf 954862087049461892) (lf 1008905283181477918) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139650796011678) (lf 14161182740) (lf 139650796011678) (lf 139650796011678)) (lf 1040479) (lf 3457327)) (node (node (lf 1008911880453079192) (lf 9150593959243499175976) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302231115) (lf 1071986468652433516) (lf 5302231115) (lf 5302231115)) (lf 16577781927) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 878288798956634136) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 16644407416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344237589254090412032012) (lf 7674593206973476683784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 136905372803273)) (node (node (lf 7379454317793767399558) (lf 14228414548) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2886000655) (lf 9372062982216054931510) (lf 2886000655) (lf 2886000655)) (node (lf 132505178579145) (lf 855775199403425830) (lf 132505178579145) (lf 132505178579145)) (lf 62129454063665)) (node (node (lf 10035389090457605734408) (lf 954862087250280472) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12282306713) (lf 139654620758136) (lf 12282306713) (lf 12282306713)) (lf 5973286937) (lf 14093884496544902398014)) (node (node (lf 10330573011789929414664) (lf 9150512888952648220702) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 112713432342661) (lf 14966620196) (lf 112713432342661) (lf 112713432342661)) (lf 106994141370981130044981282) (lf 3457357))) (node (node (node (lf 10000343173) (lf 1008913529518686238) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 1573044) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 720657313635139596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726059)) (node (node (lf 95117487743115) (lf 86871082516496) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766697) (lf 1144027567935701070) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 15973220462) (lf 1745107) (lf 1745107)) (lf 1990771)) (node (node (lf 114909770817673) (lf 113259898847256) (lf 114909770817673) (lf 114909770817673)) (node (lf 1116992775226982552) (lf 116009215295500) (lf 1116992775226982552) (lf 1116992775226982552)) (lf 1007699) (lf 3514795)) (node (node (lf 1288081172555022350) (lf 12080971816) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 13893181639) (lf 1004400585250062384) (lf 13893181639) (lf 13893181639)) (lf 1876069) (lf 3359067))) (node (node (node (lf 11208351879) (lf 107214598996022) (lf 11208351879) (lf 11208351879)) (node (lf 15637815465) (lf 1117005969366122574) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 747685508603494414) (lf 1712209) (lf 1712209)) (lf 130307497500845)) (node (node (lf 5301739535) (lf 100065222246416) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177462849698) (lf 9371900862525073948744) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 729159) (lf 104464745218086) (lf 729159) (lf 729159)) (lf 1117027413064843444)) (node (node (lf 5704425477) (lf 8855193846986918133790) (lf 5704425477) (lf 5704425477)) (node (lf 4228309023) (lf 1004399483456716814) (lf 4228309023) (lf 4228309023)) (lf 6510321749) (lf 3391773)) (node (node (lf 88521357598865) (lf 8265060171711282511912) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107132035271) (lf 14161576004) (lf 128107132035271) (lf 128107132035271)) (lf 16443547813) (lf 3375473))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (node (lf 792728653582860428) (lf 1144019870683217974) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418129) (lf 801728704534691860) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735759)) (node (node (lf 927828394254614662) (lf 86871619387416) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437512780695877238806) (lf 9372062995410194464846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023635) (lf 8560172060188781084734) (lf 2023635) (lf 2023635)) (lf 1693419988264583256)) (node (node (lf 3691192343) (lf 1144013272002838558) (lf 3691192343) (lf 3691192343)) (node (lf 12953460897) (lf 122607358967856) (lf 12953460897) (lf 12953460897)) (lf 2089183) (lf 3408183)) (node (node (lf 319523) (lf 136350717116456) (lf 319523) (lf 319523)) (node (lf 5302214667) (lf 15973736558) (lf 5302214667) (lf 5302214667)) (lf 66528037642341) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 927848735823216664) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 918834391621926966) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114897932) (lf 8560081958509419560968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9150666052579048063176)) (node (node (lf 10403029131) (lf 1144037463741677664) (lf 10403029131) (lf 10403029131)) (node (lf 7449436175) (lf 954873085050912840) (lf 7449436175) (lf 7449436175)) (node (lf 132505178579089) (lf 11409817642) (lf 132505178579089) (lf 132505178579089)) (lf 132507192107241)) (node (node (lf 114908697059469) (lf 7822239225953552613400) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953493657) (lf 1004392885984198664) (lf 12953493657) (lf 12953493657)) (lf 16711885013) (lf 140204578889967)) (node (node (lf 10805780629) (lf 9150539910550412492830) (lf 10805780629) (lf 10805780629)) (node (lf 125908377247941) (lf 1004407181648838694) (lf 125908377247941) (lf 125908377247941)) (lf 1876163) (lf 3490127))) (node (node (node (lf 11074117765) (lf 900827139132686376) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 954873084245606472) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 936836692819181580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846250155)) (node (node (lf 112709673787525) (lf 92368640737296) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607917) (lf 14228652116) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 91270471270436) (lf 1744981) (lf 1744981)) (lf 66528306159701)) (node (node (lf 7674638247921714299016) (lf 116558433779736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 516139) (lf 1004399483322499084) (lf 516139) (lf 516139)) (lf 1810643) (lf 3375377)) (node (node (lf 88521357615247) (lf 9371765736944066543656) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 1044957720908464176) (lf 13893165191) (lf 13893165191)) (lf 7315693637) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 113261778591822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 94569476931722) (lf 1080980470881976404) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535523155985) (lf 1071944681774759950) (lf 44535523155985) (lf 44535523155985)) (lf 62129856929871)) (node (node (lf 87420906365067) (lf 12886081552) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443154611) (lf 139651399532616) (lf 16443154611) (lf 16443154611)) (node (lf 974931) (lf 7674638261661448142890) (lf 974931) (lf 974931)) (lf 8523800631)) (node (node (lf 99516071190661) (lf 1116987276192055326) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115691372703) (lf 9530138638) (lf 106115691372703) (lf 106115691372703)) (lf 761941) (lf 3440927)) (node (node (lf 123705863954577) (lf 9150512894450206359592) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035209) (lf 1071972723750453328) (lf 128107132035209) (lf 128107132035209)) (lf 7047274567) (lf 3195253))) (node (node (node (lf 110510650499205) (lf 1572931) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 10738630676) (lf 62128917192721) (lf 62128917192721)) (lf 1144046262788374758)) (node (node (lf 44531361898509) (lf 92369177608216) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819292327) (lf 9371954912317672259668) (lf 12819292327) (lf 12819292327)) (node (lf 2023623) (lf 114362363281476) (lf 2023623) (lf 2023623)) (lf 16712114409)) (node (node (lf 10268893319) (lf 900825489194156062) (lf 10268893319) (lf 10268893319)) (node (lf 581699) (lf 127557510103144) (lf 581699) (lf 581699)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 1400995) (lf 112162267037772) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 6493884492663606050824) (lf 15772278987) (lf 15772278987)) (lf 66527500509225) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 1144021517937393688) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 12215287862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 104462731952136) (lf 114912724033677) (lf 114912724033677)) (lf 9150666052579047833768)) (node (node (lf 11476787339) (lf 17047249022) (lf 11476787339) (lf 11476787339)) (node (lf 11142112670088564097038) (lf 927853686309896268) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 132506252353681) (lf 855781796473192498) (lf 132506252353681) (lf 132506252353681)) (lf 132507057856721)) (node (node (lf 114909770817679) (lf 927847086555775000) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711590041) (lf 1004407179635572744) (lf 16711590041) (lf 16711590041)) (lf 15101272217) (lf 1148555360443678942)) (node (node (lf 14563877001) (lf 123155906297886) (lf 14563877001) (lf 14563877001)) (node (lf 7822338331541218279556) (lf 14966636582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892547) (lf 3424597))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 1144024268595511368) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858267791) (lf 96766418878476) (lf 114912858267791) (lf 114912858267791)) (lf 62129722662989)) (node (node (lf 918813498284261508) (lf 819754097892048912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030800529) (lf 16644571256) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762974726248130400632852) (lf 6494019617145101828134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641320629)) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 4228276267) (lf 1071979316256817164) (lf 4228276267) (lf 4228276267)) (lf 2056415) (lf 3522833)) (node (node (lf 105014166282383) (lf 954868685393788968) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874309) (lf 14161412144) (lf 57729796874309) (lf 57729796874309)) (lf 15906709733) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 136352529547384) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292621) (lf 15033860192) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 7674638246268285353998) (lf 62128917192783) (lf 62128917192783)) (lf 69826572574799)) (node (node (lf 113810124972175) (lf 116557896908816) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154597) (lf 136353133035596) (lf 16443154597) (lf 16443154597)) (node (lf 974871) (lf 114360618450986) (lf 974871) (lf 974871)) (lf 16712130743)) (node (node (lf 810731505810817156) (lf 900818892124389406) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565935550622) (lf 1004396185324437524) (lf 105565935550622) (lf 105565935550622)) (lf 14832804045) (lf 3195173)) (node (node (lf 123708011454617) (lf 9150539916047970631720) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262138234951729288) (lf 1062977070374420584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638257831) (lf 3408249))) (node (node (node (lf 92919001391241) (lf 1008916280780783688) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288686607) (lf 9150539923744552026166) (lf 3288686607) (lf 3288686607)) (node (lf 114912858316945) (lf 96766955749396) (lf 114912858316945) (lf 114912858316945)) (lf 1144045712696983758)) (node (node (lf 26939175837705) (lf 1008900884732313624) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 136353669906516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288981) (lf 8523833459)) (node (node (lf 10671546503) (lf 12886196254) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 1310803) (lf 1663171) (lf 1663171)) (lf 123709890961569) (lf 3342663)) (node (node (lf 1315106069458231330) (lf 1573036) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59928820162635) (lf 792721504474628104) (lf 59928820162635) (lf 59928820162635)) (lf 136904835915945) (lf 1597475))))) (node (node (node (node (node (lf 1204357) (lf 954870333050617872) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 14228488276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162573) (lf 8560027915313891016712) (lf 59928820162573) (lf 59928820162573)) (lf 136904835899593)) (node (node (lf 7379382255801213173892) (lf 13691805772) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228259855) (lf 9371954895824997842998) (lf 4228259855) (lf 4228259855)) (node (lf 123709085573265) (lf 936838893184614436) (lf 123709085573265) (lf 123709085573265)) (lf 62129722695761)) (node (node (lf 10035389073414974177288) (lf 900818891721736216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953510057) (lf 139653010145376) (lf 12953510057) (lf 12953510057)) (lf 8120967257) (lf 139654823035114)) (node (node (lf 1261021641035644936) (lf 9150503881753393463326) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926681079912863791333380) (lf 1004407181514620964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1013431976714764448) (lf 3375437))) (node (node (node (lf 2483200005) (lf 900827138461597726) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 116561118920788) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707800064226900869260) (lf 720654015100207116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040960235)) (node (node (lf 5167489035) (lf 6198817656675055681552) (lf 5167489035) (lf 5167489035)) (node (lf 7583703057) (lf 954876383585796174) (lf 7583703057) (lf 7583703057)) (node (lf 696403) (lf 1071971071261786192) (lf 696403) (lf 696403)) (lf 1085498367919390896)) (node (node (lf 114909770817677) (lf 7822320290746845429784) (lf 114909770817677) (lf 114909770817677)) (node (lf 864791196094234776) (lf 14161084424) (lf 864791196094234776) (lf 864791196094234776)) (lf 1007709) (lf 3162371)) (node (node (lf 172045) (lf 11544100904) (lf 172045) (lf 172045)) (node (lf 5302198343) (lf 14161362986) (lf 5302198343) (lf 5302198343)) (lf 1990851) (lf 3473751))) (node (node (node (lf 11208302727) (lf 1409091) (lf 11208302727) (lf 11208302727)) (node (lf 15637749925) (lf 1144026467618766924) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297806) (lf 129751768203276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057823949)) (node (node (lf 1171471) (lf 1116991673299042320) (lf 1171471) (lf 1171471)) (node (lf 100617462112403) (lf 8855392028460266979400) (lf 100617462112403) (lf 100617462112403)) (node (lf 9002984002601856041108) (lf 8560081975002093977638) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1117027414004498612)) (node (node (lf 1677893651) (lf 7527028273677414498334) (lf 1677893651) (lf 1677893651)) (node (lf 516127) (lf 122606285078542) (lf 516127) (lf 516127)) (lf 1663131) (lf 3490073)) (node (node (lf 8191210140627843104910) (lf 7822320299542938452008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135164195684672269221896) (lf 1071979319612260414) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906676933) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 139650057658494) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390243469) (lf 918839889314283574) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388905489) (lf 738678309751390228) (lf 44535388905489) (lf 44535388905489)) (lf 132507192090831)) (node (node (lf 927820697673220230) (lf 774706007527112728) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437260579116744491030) (lf 123159127523406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023641) (lf 114361021104176) (lf 2023641) (lf 2023641)) (lf 9372063017957968363702)) (node (node (lf 954862087250813060) (lf 1080962877219536926) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575601) (lf 122606687879206) (lf 12953575601) (lf 12953575601)) (lf 778271) (lf 3211569)) (node (node (lf 1008911880453079184) (lf 123156577386536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7181279307) (lf 1099008066416705644) (lf 7181279307) (lf 7181279307)) (lf 15503777959) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 878294296514854936) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 17047060606) (lf 1368103) (lf 1368103)) (node (lf 100344827885064449117683724) (lf 8560036922513145774088) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 136905372803241)) (node (node (lf 7379454317793767399556) (lf 14228676692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7449436199) (lf 139650191573046) (lf 7449436199) (lf 7449436199)) (node (lf 114912724066449) (lf 11141382182) (lf 114912724066449) (lf 114912724066449)) (lf 13577312605488510992464)) (node (node (lf 79724190736521) (lf 1080962876816883736) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711606441) (lf 950336496316022792) (lf 16711606441) (lf 16711606441)) (lf 8120901657) (lf 14093884496544365527102)) (node (node (lf 1261056275853262856) (lf 113260301500446) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125908377215173) (lf 1004396186532397094) (lf 125908377215173) (lf 125908377215173)) (lf 1892581) (lf 3359055))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 139650863104126) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 738678309214519308) (lf 1695823) (lf 1695823)) (lf 16846282987)) (node (node (lf 112709673787531) (lf 864783497095872528) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390276241) (lf 1008922877649223764) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728707) (lf 6494001601647080685604) (lf 1728707) (lf 1728707)) (lf 16443662515)) (node (node (lf 114910844690577) (lf 8265096191712208519192) (lf 114910844690577) (lf 114910844690577)) (node (lf 1116998272919339160) (lf 122606285062156) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 1007691) (lf 3547567)) (node (node (lf 1288081174635470870) (lf 7600878305864728363048) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 15503794375) (lf 950367285326413872) (lf 15503794375) (lf 15503794375)) (lf 7315726437) (lf 3391835))) (node (node (node (lf 13355835527) (lf 12886376611) (lf 13355835527) (lf 13355835527)) (node (lf 15637749897) (lf 13825900622) (lf 15637749897) (lf 15637749897)) (node (lf 44535523156041) (lf 765699907113009166) (lf 44535523156041) (lf 44535523156041)) (lf 1080994218402152652)) (node (node (lf 43432789794827) (lf 900825488254631952) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089970077883973778) (lf 131954818023496) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974937) (lf 8560226090190170095654) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 99516071190675) (lf 9150341752166807830558) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341879) (lf 950367283044712462) (lf 8523341879) (lf 8523341879)) (lf 6510321741) (lf 3440925)) (node (node (lf 106113677910169) (lf 112161460944936) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 1044951125986181200) (lf 128107132035269) (lf 128107132035269)) (lf 15369543845) (lf 3457393))) (node (node (node (lf 110512261111943) (lf 13087719478) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062946280693907620) (lf 9150485880549023481910) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 855771900063236116) (lf 62128917192777) (lf 62128917192777)) (lf 140203773485263)) (node (node (lf 1187857) (lf 864783497632743448) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 139651802185806) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728663) (lf 8560226103384309628990) (lf 1728663) (lf 1728663)) (lf 13872496543863466164312)) (node (node (lf 3691241495) (lf 7822239229252087496734) (lf 3691241495) (lf 3691241495)) (node (lf 106115624206496) (lf 122608298491966) (lf 106115624206496) (lf 106115624206496)) (lf 1826975) (lf 3424567)) (node (node (lf 417827) (lf 9372062974519473537064) (lf 417827) (lf 417827)) (node (lf 13893214411) (lf 16376291444) (lf 13893214411) (lf 13893214411)) (lf 66528037642313) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 954870333587488792) (lf 1335435) (lf 1335435)) (node (lf 819747502366670982) (lf 927841590876684342) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306155323595) (lf 96766150443016) (lf 130306155323595) (lf 130306155323595)) (lf 9150666052579048063144)) (node (node (lf 11476770955) (lf 16107724912) (lf 11476770955) (lf 11476770955)) (node (lf 7449600039) (lf 1008916280579457096) (lf 7449600039) (lf 7449600039)) (node (lf 132506252353737) (lf 801737501433020464) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107185)) (node (node (lf 88520417992841) (lf 100065759117336) (lf 88520417992841) (lf 88520417992841)) (node (lf 16711688373) (lf 1004393985495842824) (lf 16711688373) (lf 16711688373)) (lf 14564368537) (lf 140204578889919)) (node (node (lf 10268876937) (lf 116558836432926) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289221) (lf 950367284655325222) (lf 117111747289221) (lf 117111747289221)) (lf 1876131) (lf 3539279))) (node (node (node (lf 13221601413) (lf 954870334661230632) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929608) (lf 1080973873812209736) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 100949364644900102929432590) (lf 10738565132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15772246187)) (node (node (lf 112711552868493) (lf 9371702673355143708688) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 15033958496) (lf 132503030833297) (lf 132503030833297)) (node (lf 64327135043605) (lf 8560081973902582349860) (lf 64327135043605) (lf 64327135043605)) (lf 66528306045013)) (node (node (lf 7674638256168252850316) (lf 9371900836136794882072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 417835) (lf 950367282910494732) (lf 417835) (lf 417835)) (lf 1810635) (lf 3440913)) (node (node (lf 105014166282395) (lf 900825489865244712) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 1062965522348212272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315693605) (lf 3440993))) (node (node (node (lf 1122313) (lf 123157383241824) (lf 1122313) (lf 1122313)) (node (lf 128654404575394) (lf 1117009267901005908) (lf 128654404575394) (lf 128654404575394)) (node (lf 53331750412361) (lf 10738581518) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574823)) (node (node (lf 113809185431691) (lf 7822320286348798918672) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573477) (lf 113263388508236) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 97867943788586) (lf 679959) (lf 679959)) (lf 16712130803)) (node (node (lf 117108257235077) (lf 11544018974) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117047) (lf 14966439950) (lf 140200686117047) (lf 140200686117047)) (lf 761933) (lf 3473695)) (node (node (lf 123708011454623) (lf 113260972589096) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262142083443769540) (lf 1071979320820219984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040927463) (lf 3228021))) (node (node (node (lf 92919001325701) (lf 1597632) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693858444) (lf 9150512902146787754038) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858317001) (lf 6494001592850987663380) (lf 114912858317001) (lf 114912858317001)) (lf 1080995317913796814)) (node (node (lf 26939175854089) (lf 9371702677753190219800) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292311) (lf 9150666041026793046100) (lf 12819292311) (lf 12819292311)) (node (lf 1630359) (lf 127556503011396) (lf 1630359) (lf 1630359)) (lf 16712016089)) (node (node (lf 12282175639) (lf 918839887703670814) (lf 12282175639) (lf 12282175639)) (node (lf 614467) (lf 129756533358700) (lf 614467) (lf 614467)) (lf 1585320401457348696) (lf 3293509)) (node (node (lf 1466531) (lf 1474732) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 720654014831771656) (lf 13893197963) (lf 13893197963)) (lf 108807456308923179341512744) (lf 3473791)))) (node (node (node (node (lf 7158066364012550996100) (lf 98966986539038) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1144014372990861366) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 7674728314962298044424) (lf 130306155323533) (lf 130306155323533)) (lf 9150666052578913616040)) (node (node (lf 11476885643) (lf 810731505474273296) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567661928462) (lf 1080976073640771660) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8855446076609906966728) (lf 11946688562) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507057856689)) (node (node (lf 88520417976457) (lf 954868684320047128) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953395353) (lf 950367282642059272) (lf 12953395353) (lf 12953395353)) (lf 16711885001) (lf 1148555360443547838)) (node (node (lf 7969714099905612644488) (lf 9150666011339979096094) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412634141899923931268) (lf 1004407181917274154) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892515) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 1144021519011135528) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879653541) (lf 1008918478797406284) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967695) (lf 7674701295563557027852) (lf 131405666967695) (lf 131405666967695)) (lf 1639371844329750628)) (node (node (lf 7527046280383705464964) (lf 105565197041680) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 17047224446) (lf 132504104607889) (lf 132504104607889)) (node (lf 134704470204565) (lf 93469628776486) (lf 134704470204565) (lf 134704470204565)) (lf 136905641205973)) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1098994316951322636) (lf 1564735) (lf 1564735)) (lf 1728715) (lf 3375385)) (node (node (lf 105014032031887) (lf 1008911880922333224) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120437257) (lf 14966718512) (lf 44535120437257) (lf 44535120437257)) (lf 16443580645) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 1474595) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577771) (lf 16107602032) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412305) (lf 97866064740366) (lf 53331750412305) (lf 53331750412305)) (lf 8523751535)) (node (node (lf 113810124955787) (lf 123154966773776) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443154581) (lf 139651667968076) (lf 16443154581) (lf 16443154581)) (node (lf 103367511432038938879508502) (lf 7674647272159237783600) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783987)) (node (node (lf 954846693886673028) (lf 918833290633904158) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650863194294) (lf 950356288330924052) (lf 139650863194294) (lf 139650863194294)) (lf 123160135106764) (lf 3227941)) (node (node (lf 123708011454609) (lf 116559507521576) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262142083443769480) (lf 1071984269629177960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16577847527) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 13423370312) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485355) (lf 116560447045686) (lf 7449485355) (lf 7449485355)) (node (lf 123709085573321) (lf 7674728321559367811092) (lf 123709085573321) (lf 123709085573321)) (lf 1974385)) (node (node (lf 44531361882121) (lf 1116987275789402136) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953510069) (lf 9372062998708729348180) (lf 12953510069) (lf 12953510069)) (lf 5973385289) (lf 1040507)) (node (node (lf 12282224791) (lf 1144019869072605214) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 1728672) (lf 1613893) (lf 1613893)) (lf 123709890896033) (lf 3408201)) (node (node (lf 10773348921001831055364) (lf 13423181896) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 936836692550746120) (lf 42336231399437) (lf 42336231399437)) (lf 128108608430249) (lf 878285499884830736))))))
set_option maxRecDepth 524288 in
private def p22638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38446e74e2180c2388271fc5070dfe0d2c6c44db78ade0eb42418db69c7b1b4c3784c8b854608446454e3b8bea01841c083ca9aef15bc1ad8d769c171bfc2b28e0a8977129c25d4e39893a078271bc5551b1b052c6c64e358a7e13ea719c4dd0de11dbe3aa87e10ede386a710ce2102161e043f087369c630e9c1e44e2f8f1e1cd2704c5571c111ca600087b10e5137362a885671b9938b603f849b027138ae02e818e9a0b159c1a88d049bcf159c6f34dbf875a36fa714c52100fe04ec09c8093018600dc01983d91c4b13dc0cf47758f061d1239ec7750e791e3e3f8878e832315943688e24830f064426881869c4f0d3c70d4da38ad207446d14e258cbe1a4c3888d9d0f99130625684c09c4702ac22a81089af712b46bd4e218bea142c03083a708b60f223e7c7d10f9d387e0b68dc49c3b08446614ded8a0637b270dc21105dd38662408d209c2f1fdc3b2c7d10ec9131625684c49c2b05ac709c6ff069634462b28d109c0b143c702474f8aae02ac3a1874f035138463d98e0f8fe21fbc705415382b6054c00f4e0d8a0e15842a885770f661fc43f786d10dfe382e1a4870c9c1302ac0d44e0787de152a702c18b1aea1bb2701c555029605ac6c64dd99bb21baa688cd11035d38062b48da29bff10fc0744da38a3a161a299c53b0a66368a6f0c5691bc137f60388067003d1dae3f8876a9bf736743ed4df9874e1e8e3f887a309bd37de36f86e30b5537d635986ec9be715a424b85190b0537c63fb87938fa21e4a6f7c05f031d37a62b38de89bdb052c0c54deb815630da6f4c5510aee1ecc3f887511bcf0d346824de58a0e15442bb4dc98aca37226f1c5610da61bfc1a2870d1b3e15da6f0c49d0b1113160ac84c49bbf142c2f786f08ae7141423785729bbb19e45bc4ddb891211226ecc4d90791375e2ad84910b05375602f81889ba7159436a8dc89ba3141423885749b9f15446cc4d6b895a35aa6e6cd9902d61efc0d7875b8eea1d6a6e5c55b092616126e4c34f0e19371e3f0876e9b8b15442848d991b87062c6e0c7b70fb31f843a146d78db61b5c2d547d78fb21f5a6dfc66d088536f62b68359038a152438f4da58ac215d43d987f102d60d1c6d24da79b4e1d426ddc7050e0616aa6dcc4b10e061ac26dbc0dd088936d6256855d098936ce25684c489830e242604db1895a13026d7c7bd0f7536b63a687409a2f345c0c5408f82fa0ec427d408d811a000c0474d5d8bae16f46ae4dab8ace03240d946c1860a0d7235ec6bd0d8216aa6d4c567068e06ba332c6650cd216aa6c4c5651b11369e3f887b29b4b1d440d74da382fe07126c4c5770f661fc43a887ef1b11365e2b48d969b43068c06a81c29b1b140c2538d8c9b3f1ecc6cec7f10fdd366e30686aa9b3314242bb4d978a2a15642c34d958cbe1c3a6c9c3ad07bd3646055805f17e5363e1e5879b8f361dfe3f6877e9b1b12f40c58d8b8f361fb43a04d89835e13743864d878f361fb43a94d858bae1c726c1c0cb0215360625686bf0c5e16aa3acc7bd0eb11d363f6874c9aff1eec3de87e49afb15b436c871e9a8b1d443f8874a83ff15a46a24029805207fa6bdc55d0712130a6bcc3f71a3d179e2f385e509f535de372871e8f8f07cc2f387c69aeb1f943a3c7bd0e8d35ce2de861684b318b404b826504b1031604f854a8183030400280c49ae3147c27d42d983ee0b626b7c5cb0d8d35b6071804b09f5251627284e71289351e2eb867485b304fc16c8d469ad715642624d698006038a3bbc7b10eed359e1d783de9acb0d9c16045d38d02174a6b1c3b1003d35860f585b903f9357e28984fa9abb1a5430c47c780a608723e0c5a10ce91c9e39380008383070407143a386f210841d14749831e1cbe39787488ba718842e9863f0b1a1f1c3f487c09ab70de41d14d5980a613ea6abc5d70c3135562eb86169aa7013410d4d51842e0864006859904b5353e0f8803d0b9e082a6a6c37b009e11042f083b69a970de401e85cf073d10b61bc803d0b9e0e82213c42d0a6e109a6a4c1f1007a173c104475f8fb21d7a6a3c6af059d35162ac85110b09350e39a8d418fe21d42075c4df0eaa1f843d240e981d200340754d3f918e244402f8a389a7b0274316825a9303178c313867c928b15a42c0871d0a8a110a30fc61f128a260c2f889809a771f8c3c1c7d10f05253e2b48519093216124a6c95d12d217bc4b3461f8c3e253c2f7894c8c3f17cc2fa899e8c3b187c2c7861c9a7315a4256851109f5301e1158223180d34de2b4851b0b0d34d62b4847907de1112690c56b1a4134ce31986769a6334340e58d2f8346007a1f0c3af0762087a1edc3e109ca0f6a317c6310c5e152a696c7ed0f3534ae0d180a28f3b155425d81a90f3a1d3e3f0874e9a5315440d485751a4f1d343f687b48f2b0f9420647178ada13ec38b854a8e5b1cb43ca4d258a3215a423f8d1f0a6e160a691c56b075a0fbc23b84449a430eb42244d1f875a15a423f84449a3b15a4245855b0b05346e191831f129d19ee319825a8cf319ec2cc86789a33063c68bc7510fe21cfa68ac6e506c1344e2b386ff036234463868d0f8eb21ef43fc4d0d82f206840e54d0b90ba216c2d54d098a1e1bb2683c56109fa15342bb4d0582de06ba681c56108ea14242bd4d018a9e15842358cff8a1215ca04cc0950132152a67ec0330179) (ReplayFast.packedGroup 6 0x136c2194d818a223602779c519092e162a778c55b1a6d3b3e0558ece9d7f017c75f4eef86b60712776c37f0819363e1c085531b1e12ea775c34b1ca93ba62188df10e153b9e0b580cb03123b963ec8ec49dc713e40e24ec389023ae21e3c50d0d6613241bf8ec3078d3b8601880869beb05ac28783e501961eac3aa87570f4e1f643c9818b0866051426c8df51b653b563688ed49dbf05ac0d6c0cb03593b76286838102961e7276dc00f02b93b6638f871d067e194c0d984351daf1e4c3ab4ed58cba1c2a769c0310056109a768c423006e0e82767c5570e9a06a2370c3f10b550b2637082c90d613b36297870a9d9735046824ec987ea199c2214d759d6a35d471e4ec7802a05723cdc72f0ff512e60158424858f1e6c25c417b82f60b1a762c75503593b0e26d818e9d83136c1e34ebf8a1217bc1e583c909b613640c484b70dd53af637f870d8da21c3275dc6630e2139463598e509d730eb42224eb787e6109275ac16d031d3ace018839c9bb317bc6ec4d29854e042a0c0c1811a513ac63ac81b29d5f146c2c14ead89ca160a755c3531b993aa60b587aa9d4f35043d985769d4b052c25d4ea38aa215dc750c7b31d3f35043d54d459a8a1eaa3cfcdf108611e361c084bb08161e343cf4e9d841e094274dc4bb1a5a1ed42ba47bb8aa60e043dd84ba8e5b1cb43e94e9982f2007a163c2c702853a5e2e5839e8d9b198421b46c98d9a164c3644e958a36162a688c6ff06863442749c17902853a463cd83c69d1f178c10f4ddb8aae052c6ed47298e521632746ce550eb21fe4745c65f0e213a26372871e9d0f14642c14da99a8236a2742c3bb0f451a0634084309c671f643d3850f1c6637b26c5cd8b03113a0e74186ea9d03156428885829cfb1e9c73e8e8106fe1acc2644e8389b20f12740c5ef0de539fe6a087b30af539f63c087a70bde0f1426c86f09cf70f942184e3b8aa239e2713cdb11b66056c1cf4e2180760e7a6f2c7d90315378e32f834f0e21376e1c084bb0f421cbc6f64dd182da37b26e2c16b1b5136fe2ad85829b4b17041cd4d818ab2161a6a8c02d0062130a1cac3951b6134c63598145098d34a60bd801e9a271aec6c041ad8ac606b2603c45b1c411fc62b08dc48fdb15bc698479d894e1e723f5c5611a511fa627f8e3a8fc31b5471347df8a1236923eac5071bc51f461a58d128f8712046df47bd8ad6376a2ddc5611ba100a62dd80288f6315846f2408f8ade023a3d7c1f51aa11eb61148c068363159c0d8457b8ac215ea1c3c373070d07f60f581fc8867158c21944bd894e12f225cc4a7097115e62b085788e1b159438647ab8ace06b20d9c56703651c3e2b2870e8e17159438547138aca1c4a21cc563087110de2b184368863158c21844358ac610d20fdc1eb03f51de63de87788e771ef439d47a98fd61f523aec7eb0eb91e363e8878c8e731f4439c47618fa21d823bec7e10ef91e9e3f087de8f131fb43d347738fda1e22298c7f10a611d8e3f887628e571dcc395477b8f621dea1d5c7e907551c9e3f487268b1b1f0c2c645318f5a14c23d3c7af0a61137e3d384de8f4b1eac26f477d8f4a137a3bcc7a909bd0eae3bc83aa8ef71dec1d5472b8efa0eaa000c72b0001384e3688e128ae715842b941af8ace06ba73cc5090aeb15842ba44c18a26157426047118aca1c42684c6d31a1136162b68d849b9715a46e54e4d8a4239326f0c1df1bc1354e0f98d529a7b07d469e43e183e60f8273bc5e31a6519ee0fa867a841b07c4106420b83e2082a1cdc37907350e861bc83a08d6312c435841438966050a104c1f10411081e0f88206843b07cc10e421f83e6087a12ac1f504a916262b485888b0f15a42c345858ad216122c1c5690b05086e0f9821a843307cc10c421783e6085a264c4ad0991130e25684c2898f12b426343f986fa0fe21cec37907390e7e1bc839e888b15ac222458b8ad2162a1dbc37b076d096e0fa825a84af07d412b44478ad6111a221c56b088511262b58448889715ac22547258ada1c9238ec56d0e391c862b68720859f07dc16742d183ee0b42165c1f705950b360fb82cc839315bc0e441c38ade070a0e2c56f0389071e2b781c68e3f15b438f47238ada1c8a72fc5191cbd36e636f8db884b307d412c4d1d8a323472686c56f1a1939d60b8819e9c77119c71d41cb8ade072a739c3af09f539c61d6848307bd39be0b68cff8a1215840c78dc119fd39b61f784289cd7183437c4e699b42007a096c12d0119399e1ad85329ccb05b41774d858dc63612731c56b075a13ea6d0c56f1b41398602b837f07b10f8e1f180a508512eee25b8bba9cbf15a42ad848b0b09387e2b4851f092e162a6ebc5611c3d36662b48dd68eff0e9c3ca83c70efe1e223ddc79b07891d0e2b08d990f761edc3de87e10fca1d0c7274dcf8ac2373a06ac0d51cbb036400f4e4f8a1e018c2fa8e4e9cb71f6c3a8c7f10ea2379a2bbc5610aed396636986ec9caf143c03185f5031e35d43784e558ace05ac0d74e53828a061a728c1451b651e063f087809c9f38cc0c74e4d82e6073403f819e9c971bc43ed87ef8fe215943f7870c9c9335fc3784e478e7e39163f887ef1ba5390e3d98e418fe21fbc6cac6ff069215946ca4dd38dfe374a6c4c5510dfe0d2c6c484d1099e3442707c5650dfe1b443788e0f0fb538462b086ff0da2)) (q (ReplayFast.packedGroup 6 0x1634020877a992f14242bb46258c4a2872648cc97066e32427e6c54508453f2e04e867a9f9313a427b83dc9f8f34246bf8dce9f8b0ed406d84449f87257c22889609d3b05b43ec8dc7031e0bbc02b8e9c9f1f02047c74fc18baa00027dfc1a102f207127dec49b02753a4e0d08e929d633ac43b84fbb83a60dba7dcc0971f6f00ac05e4fb587ca10d27d2c26f1f2b09dc7b6c09704b53d462a887d498f70c4c18f891306263e9418381d718fa31ec52c4c7d82da05ac4ac4c7b829615541838313063e0c847ca8fa506da31ec28781d703161cfc3a08d410e9a25ac1898f951f4a0db40ef87ab035223240798c7c98f7077c0eb891114ae3d444b488c71d3215540a5873f0e8235043a687ab0352032c07a80ab01e62934521847918f53a660b68f6c8f1b05f474c468188ca0f94340878c9f3f156c7cf4fb3890e16227d8c5010a16249a7d7cee30b0e139c7d6c4e91b791de63bc86f09f57146424c83de9dc714ec29c83591dc63ea61ac871e9bf3158c6fc4fa7863e0c4c4894f678ab63d9a7d2cf9d1f2a0c7c1898fa112253e8e28c84990b153e860a58c749b1b15540b68d8c9f3f124c2c44f9d862629627cdc50f00be3ad2636c2cb18d93e661fc854a9f2f1d643b84f95863e0c4c0b04f938e0a1c927c8c26d1a7a09da7c7c61109360f6a7c6c6d30da22a3a7c5c4e90b0d06462f781909f07141c7c14d1782d6345c72a4f898076356a7c3c05f19fd3b9e02f8ee69f0b149c2bb4f838a02143c4974f818bb6176427d4f7f88ca363a7bec9330a122bc20c3c1870ae908362e4826b04193dee0b5816d143e0d644ac4f798ade15b41b24dc39b8634027bbc38109753dd63768f739afe15d27b8c50f0f4e1f6437884dd03153dbe0658f4c9edb05ac4b84f6b890a16227b4c2ad04ed38160b68e049ecf12442c44f658a32161a7b0c4e903893d766fd8dd29ea324446e88a1a9e9b309c5fb80fd18a13b761d6848107bd281623a85788fdf141c3f54387870e281a347cf5107ad0e1e1c389008c8f05bc79d438793fa191c0eb81df070e1a3c505475181563b72347c9fd0d1e255c0b585030296155445d83531caa1d4c3aa874d0fb206a40c480ab00be1d42347c9570d1e22ec50786e506ae1c8c33680e901923d320c3c7ef0f65059e02e818682c3059c00381608c8f27f4323890114123afc4fd830b141a1b4468388fd8f6636747054647920223f42aa838713fa052c5028a0b141221144248a0f0ac21b941ab871f0e4614e437d85450e0619b43328a030c8e15d4226845708a227fc500838b1eb9191e2aa84a70f661ed4298874d1a5a0f940d484bb140202941bf864708553d7632384229d7f05b4746c14b0fe228221c3c387140d37961a98e8c91f7001404347018da203243e84387920227f41c3870103ae077c6f2895702d6384c47d87009bcb255c4fe816b0ace140c0a585551bca22ec50786e506ae1c7c39185390df6194c75f89ff08e6017c2f781890e7e1d043a28d410e9a1f3c3d581a901e61a4a75fc555094e146468e8583140211fc0558a0303520f94298874a9bcb27f447dc30b14191f2e27f878c8eef140c0a58dd31bca1fd2380c70112011d465008d1d13fd1c060eb81df0d1f22ec4ab816b13f63d5c6e8465b806a02ea32bc16b1c2519063a88dd08c4b341c3db87d91ba1188e68b8de6870f23f447d8f61140e3d745048555094e27f42b08d070f661ed43db87b91b3a34b43d387810fb21f3c4808843108e28344ab814b03a60d5425e84bb11761ad435b84751d7e1fac05480ab070e1ddc3118a0f0da21bfc38585310c4a195c2c646238f961b9431186fb0e021c942c686410ca617ac34746238f9614c4153865b0d22188c320465b8c4a196c2c64f5d9412341c3db87d91eba24027b0ca07120223ec5028a0913fa052c6e787b70fb2255c0e988bb030e017418789a6940b28240a58dd713f523ee7b088fb140a3d8e1a38dcc9ec32404504816b1ebf052c3f84f5d9ba227ea7adca091eb3379c6a087b31b9d3d5e39f8d411e753d5629b85829ea71dac39f447b88f6111a7a8c0311ab53d3e1be854a9e9b0d1c6314f4b81a61eaa7a4c3531b5515362a685749e8f19b42214f459a821ecc2dd47518ea21cfa7a1cf031bcd3d0615380c902153cfe2eb8dba9d7f11d475f4f3d80be17bc6ba4f3b869a36aa79cc34703613cde3b887591a091cae01a820c8c171b44705406f80de01ec00f45ff8bfe182c2d540018e56000279ac6270b553cce2c68777070d3cae37286711e551bce2f886f28f371e6c0c74f318196041a797c7b31e5b35046e24f2b86ae36ec38f48fd91fa23ec2848a0491fb140c27e88fc9e5301747374f278ce219bc2d54f1f8e3a1c7c329833f1e3e10da792c78f08653c8e1db84fa9a2305bc6884f218a621e1a78fc7970eb606c23bcc7790fc93bd677a87aa9e3b1eac3ab86610f2610da78dce230d06104278cc0c903613c5e2cd86c68fcf1d6c3f34d279a4e15da78ac7e51b5e15da789c3ad08853a0e3d387811d053c46336871c9e1f0f942984f0d806e0e72785c0cb03613c261d38e7a9d37153427e846307023a6a783c3a10b8e10a2782c5f51c793c0e6d385749e031b6438e4efd8ade13d42758efc9dff10dc07b86929dfb1c940db854a9df718242d546cd874e1b3277cc5cf1ab53bde3c987b89deb) (q (ReplayFast.packedGroup 6 0x1940b484dd02da31f47bd81c50392286c426884b0a76152406e80d901aa373c0f680730f6e1e9c37686f10d6617a412880a700721322032c02107960e7c7d3858d06420c4c18380650d9e0e5c1ac83bb10ba216c1cc43bb80ca1b3c010830706260c841e5839706b20e7c7d3858d0da62134425839981aa1fc40a28fad07310e5e4b486d312b101961cf8fa70a120f2c2b0858d06420c4c032839712d215447e38dcf0fe21acc3da87b7028a1dcc3d387d90de23ad42f480570776144c73884c1098e25847e1895f06fe069c3ca43bb92ba0eec3c543ab807200f4261439780420ae47c343758b2219da0f6c21f0dc6178c39240a7857216341838073007a0e5c01b839104a204ec10f849f0cd21c82032c02105720e7c7d38509079616341908313060e286c426884b12b20d646e787f101aa1edc0a2800300e61e9c37686f10d6617a405381c50a7615246d984c909ce00f403240a7800613a427c84c71b6600f429c806584a23a3c3924021873e3e9c1908313060e008450d8e11143d00861cf8fa706420c4c0108a6300831bbc6e74021873e3e9c284858d0442029c02080211c8e3ad2020c16d1c8e3f72010c0ef096a0084369816d0a1215842a88fc71b9e051c3d987b50f6e1dac6ce87a703da1bc42d8852d0efa0dd42ea804107760194398873307561c9c3d483ed0f121bf435c452d8a5a3722053c6d302da0e7c7d38509079615842c68313044225b40e985511f8e1fc46e781470d6605140a487b50f6e1dcc3d387d90de2063c053878b96fa1df2053c0570bd2219443480ef074a01041dd8a3d00ca144c0f78e710e62131c1ef8a4714a21c9c1bf844d014e1e521e5c313073e3e9c1e5831f1eb2244a377ce450f650f2e1e581ab073e3e9c2c6831f06260c1c4818c7d0f16284c44f86ef1429227e0d58c7d0a9e141c2bb8da90f651e2e2c6830706261e2c50a839f1f4e0c7c48181ab18fa0f2c28387f11b9e05143d987b71a821f643d5818f018e015c02f88bd0572227c09a80b713e5227e2ae8507089a125473e8a188f170e7c7d3831f060e0c4c48181ab18fa0f2c283854f08c615dc67f87b30f6e017c6a087d9117a3f7415c878b1b9a1eac1b781a7050e339c0938c3c8f170cfc6e646ef8a2635ec0a287f08c471e9c3ec8e5083df144c2608d7b0d66051470241ed83da07bc17643cb86260c8418f8911079639546a087b306420c4c18f8911073e373c7d343cb86260c84183834d14350e7e2c68321063e0c4c18385590a223f6c0eb81df1d020e7c4888a1b12d23a6446386231a3a11fc1e58a43149a0dfc06584c30f5605147674623918e25a44888a391a7e14347ab818e8797113468e847f14862934055855707ca10340658e9f0f0d0e7e2c68fdb1d0211340ef81d70ab2144418f8313060e188c0a284c31b660dfc359839f12b222a4474816d0a1e1bbc4b383cb12ba347423f895f12c202ac2ab83e50f151bbe2268df31b3212144ae895f1bea25821cfc58d0ab2144431181451b661acc261837f1fb63a040ef81d7063e0c4c183894d0da60e7c44f88c10c8e1d4c3aa87730f4e230c483850b0bde1bba461c44d1a3a11fc4848a17121523062ac8511028a130c1bf81df1b66075c4a686b31a12156428884c306fe077c0eb8e5b1299227e359889f1173396c684439f860e0c4c18f858d1fb6075c0ef85590a22188c0a284c306fe25346d985cb1d0211346f387530ee6243c4628df31b3212144608d4b073e230c2ab83e5081600dc31d8f691171243e3aa87d90ea61dcc0b786d3089a28cc518850b146e37bc4878485121528de3ab87930eaa159c7f04a33889a34746f9847f1482285c5254a31889a28dc6cc8485146228cc50bc0ab0aae1e524a6ce81089a14442ac8903117a143c63e894d143237cc6cc84851426285450b8df580be02ac2ab877e929b3a0422685110ab20f2c5098d1d08fe28546fa8a168797143c2f7805f031e1dd41e546238b1a3f6c74081df03ae0c8418f8313060e3b14311890312b222f463e8fdd0e7e1d046a0874d0f5638240658a1508f2285a311c67f1d0211340ef81d70c4622a4474816d0a1e3f743a087450e9a1e0c704895f1a3a11e44ae894d12c2017c71846239d02077c79d8623113d3cee0b786d31e761d543ec8fdd0eae1e4c3a9874d0eaa159c2268e091212347423c89071216142c7f0c0cb074e1df47efc52b08653b1674085111d8a3f7c311890f113e36644848ecf0c8d188e0b7850f0c453f7e4b388a911d236640b6850f12be1d3c0c54ecf9d9e1d4a762c9031432256445e850f18fa12140c58a170fb2032c7624fdd8a1e062a7edcd810b193cf62878f3c9ca3143c6848e5103151e2e2068d090f4e1e2a702c6d31c093f5e6d88fd71b653f666d98db1027e3f5e01d815c9bf7126c30883de8e171bb46fd870a9a1b02ac23381068fdb34347ea81cb0fda151c1da84449fab13dc0be84451fa70fdc00f4fd18892111c27b854703953f3e2898d7a9f4f0c4c52e4f9d812619ea7c3c35906dd3b8e019803709851e7e33183a707ca1e7c38940d59f7e035469743999dc63ea42618db30e060e643634d2f9f7e07240e3817d1a5d37de6fb872298f701cc034801e841b00d4106458d98f60c4c2c68a5c8ef711c47c346258cda293a2c6c3131f4e3e74183862487cf14ac1f283e70f46) (ReplayFast.packedGroup 6 0x7ec5c081fd055e03bc5df8b8d004a1d743b382ab0cfe1984013423d9b1215bc4be41fd8ad215bc0f341fb840207ae2b489bf0ada27142b78d891285048e06981b082270d1c1a4897e8053178c10d40278cf22fb2011c113004e15ac2b7802301de03dc4a540238226009c47b802303f61d743b3856b0ada00a433c867f055500a60148bec804f00a408982a109c615ac2b7802704de09b40f58093024603b458c804d04f22c5a0f5c56b0ada07ac4c081fd169609e45a441fd84fa25a20f5cba304fa2d4a091c56b0ade097a013c0290226009c1328b3d162215ac2b6856f13022ccc1418b29013a07aa013c02902260a8447b84e30ad615a413b8097004e1d743b38869164a2f940fe8b53047a19fc344868b17be2f5c1ea8123094508f61418b9b054215ac2b782ab019203344a4823d0d46262a0fec56b0ade07ae02180ec8053044c47b825d052e09fa013c1eb005207ec0fe8d61004e16cc2db8290852f099414b856b0ade0a2c5ab80e901de045415586850d062f4a13fc11304ba15ac2b7827f050a0a2c5c78b4b009a024c076429783d61da43af802903f607f401180270b5a16cc2dc85b70522099413f8ba116ba2e9421084bf1f110a461488bdc84bb044c15084e304da0a141458b3305d22ca2089cbbf022609745a14113977e044c5e4856b0ada15bc14982b3056a0dac0748ddd17520a545ab42938ada15bc1b0425f821e03a2089c4e302260a4c12f825d069215b41a3856f12a63da44bf429382262cd404b867b17720a5c5c882e905362d32089cbbf02260a4c5d4429196462d845f38bcb097e0f4a089c11317520a442b5856d0ade19e415b894b81d22d5a089c56b0ade2cf45d1829116a6044c074490f8ad615b434a867891ef138c5c648b78c8a16aa459c56b0ada18cc4b648a78ad615b431985d70cf9138e271826116851f462a881a889c72d0c13384e317520b4c19b8bac89c7258450988f709c608043e88d89114d1f462b5856d13b222dc09380b702221f444e848a78ad615bc4a488a7024e02dc08889470fa311445a844e391ee284c4b082010ad613c42b6856909c627a44e988b3023e049c05b8111139a2d4422784531392278c1ef860d13ca1b442b78569129615b43e889e891ef284c5d482010ad227cc47b834b03621d6c3fd890f1ba626c43e886d1060a2792487c34b03621d6c3fd890f1ba60d2c0d88d410f6615ac4d78a170fa1243e1a581b11a821ecc2b587d10da2285c18289d491ef15ac2b6856913d2276422f88f7136a243c3d98d41066a06c2487c56d0ad227a42bd8507060a27ba47bc56d0ad227a41a1890f0a0e14244f7831d11ed243e2b6856913d215ac48789d88a9b13f42a64a17899e117c2bd49f3975215bc100856d12a61bfc2b4894b0ad6252422f85510af21ecc13d827f13e5284e13e8ba893e73674387496d8bc619f24b4c283171d25861008b2f04c2099c5b48b6d04fe2de45b6827d04f22d1c5b3895d8bc6354a012c02503f50ba62b5856f05d10a1e2b5856f04f60a1c5d18b5305d3027402680ec85cf0ba426e82e6929b014c0268444922314740ed8dca921f032c22f8e7f0361242e331870e921300ac0878396920f189c32749038cd60ecc22143d387a6170401883a091d3115479848c78b7a171437c48c58a0a230e22b857485330a2c14c8cc48ba714142bd45af8b5e174a460c5751b4e06ba444c17f06aa074c0e448378fee1fe43c98daf086213342ba48158a2e01c40ab819e84af3e5412b40c384c200d4061470b8da21c2a403c8371056201c43d88c11111203e407880d102a20443ff88c18196301a37ec6fd046208ac11a8c028dfb1bf4119822718151bf637e8c04917b025c6b480bc915300b4045409b836a026c071489f8032002c06148698c663db2432c73d0f7d21760e781c48f1702ac086477d88f2160a399c58d06591cc6010832c8e4f3c0c3d5433d867a3252384cf730de11bf61168cae8ddf141c2f88e490aed1bb61a082111919081e12082068bb300540b245d580660592296c5d90dcd0086189831f0042244a24fc5070aed0f2e3778576877710d41cfc5250ae90e663088edc860f153c2ba42b986b20352032c54f08d215d2010c02106262324190831300ca2982156c0e101be007a032c39f1f4e14246e787b70fb20ae40b6818f00be1fc40a28065079616341898fc70d6625ac15684c709d20c1a156c39f1f4e0ae47e386b302da1fc40a285091b9e1edc3ec818f00ca1634189839909d236d41dd80ab01fa27d41568c9a87770e7c7d382b91f8e1acc2c6816d0fe205141cc84e91b6a01942848dcf0f6e1f640c7802107750fb601b8396877730dc0608037055a02f464d809301ee315a1ccc3130b1a0e7c7d38065057214246e787b70fb205b40c7805f0f4e38f42f48fc70d661b4c3f8814500420c1c6da8db30a7607140e1833f06ce3a7401e81a7186e0e5e04980bc860f154427385130faa36f451e42b986260c1c50e406586260c1c0328a1c83db025c05e40a78a1211c402f857b1b823ad2032c321062629841cf8fa70a121b4c189836906da00846e787b30f6e1dac3ec80651d6901ce0f981f104a101960b688c906820bbc67180f701fa0a1413c8c63188233cc7ce8cd880430f2c189802103a625aa010c0210e120ae41cf8fa70a1216341908313060e)))) (q (q (ReplayFast.packedGroup 6 0x1dac70d4c03828a3dc25f3c51d16511cb6330872c97cb01340714bdf9dc602f201fc3911aa23b8c1d5803e928b251433684850a6e14e422184f50e392f762278f0897af02dc09d4bd3893207fa5e5c51d0b092f262838f748e5b1a4c3968436887710ec27d4bc7898635bc6d94b29893a162a3d0c5ef16510e6639e87a08107020c1cc40bf84c202fa5e2c5c707352ee61ae871e976b0adc4794bad875a120c4ea4ba9890a3a025d2c51908fe160a5d1c63707f12e8622a8794973f0dfc02b8b98973b17bc4a54b9b8a2235aa5ccc519075a11fc1ec4b9584020cba5c9c37b1ac52e46233810c971f275401b83d8971b154c2f78f770f7634b426c87dd1bbd2e2e3cb875b0f551a3e23f83ad0a321a3c50d4b8980ae286a5c3cd430211251633684851ed625142c14b818ace2e02269c4d30f112e16332871c97071b9438e4b8187ca032c22a8a190f56134c3c4875296f3121c7e2406980d2007a371c6e30e49085622980d3146101a60c0821500d2036c5b7c3b500a92db622980d303663b5c518453187ca1e3c2988b6989a639ea5b3c063031d2d8601a8a4c96bb179c10e45998b1e1662373c59d0b4e1b9c50946158b2a167430a45b78b3a0dec2d1837d0b6d2d5e02180e291e701fc7de48a391e601844514b53807a3be25a8c05f18012d360468c0096970b6c5a4c03904152d1e79b835105d52d0e2c885930e0d2cf67c08d72966b085c10c80510bcd2cce2888d6b1d2e0a4a597c0a104b50ec61d88766882b07c40fa826c881f103c292841492db01742f8896c965317c44e34b2584023da2591c5c904152c86316864e963b16fc78b86168b3316643274b1b8c5a096a58cc0cb08652c5e0218084962b0d5c74449b58da61b444da4b118dca1c8a41bc3e508a2198c41b87109573198c0668fb4955b11441834a6d81b604e205fc097017d298e6a08daa94a3353c1ed4a4d8b9a082a525c56b075a1d9a523c349030d290e32185aa948305b46e14a3d84620f6a51cc3ad01ad1296223844b075a1292519c54f192d28c63308fb4943f000c00280e29437146423f8d9294330f9406587ab1dae10ca50bc6d30da229b2509c37b095e13ea4f9c0ad0166007a4f7c51702a239d24f4c171028527960ba805493c70e042fa8cf693b3139471246fd876201522d9c07f0dfa16ca4eac3df07b217046ad463d99ba0cdc674440b894e154c3c442c7858e0f121c1c4650c7a0e0c20548258e2237c47da48239046209400f49d382ea01b40cf49d1838e072429d8f8a939b120c75c49c98da21bfc32e8ee8938b146423f858489d3121c2c284e509d211144dfc547038526c62a98f7691e317c42f788f093171b4c37749818a1e38aa4bfc4ff1efd1bce28786f292db143c6ba496989fe363a3ddc4ff0f75258636a8de292a73e0c7be494b8a1e38f2487c50f1d691df62ad877c90bb05cc42e40c3812e030a103c02f040d23de2878fb0916705fc77747c38ada1f0a149c5110525229e0eb8fae8f5b34e4740843d1a9a178424b86768ed3112422383b51fa51b7e37186df1b7619943904767895a357a218c457074e10c23afc05f1a511d7607681368dfb16742ca861b097e185a340c5110ab236c231cc37906f616742ca851909320f5c1ec80810c2d16e61bc85a70b2a145c2618db102b21b1a2dbc675089508261208208897f126c25f44a38dfa128c3d68cb3045e303a2d9c37906f614841ee45ad89ba06ba271c56d095e0dec1eac6e507a912fe1bc837b00fe14841ec44bb89120df41bd8f4689471bf460a8cb7044a331a210c51509850f560bb84fa81af035c1fb84448747241c32786290e390aae1d385570a1a0e040a584bb0f761e643c78680852f194c2f486a28527156426142898bfa3bea143c16f0f550a0e3ad87fb1d75097e287825d9eba38f212ac1fb004d08c601b85c70745008e01189fc84570dac1b040478c7216aa013c047004d089e04b825483fb046c07441fb8bba08620f2c07d03c9011e0238b21045e2e22023c231052d009e5c28b1b04662ed2011c02304420a4c0fe80270432085c11385dd008e3de4141402783f60b4c0fe8293004615b42b7802704ba2e54115828504f22f145e388a7173d097614083331725089e144829b050d009e013836283fb0bfc181825f170107ee14982a1004607f4113825d044607ea12ec02305262e74113c221044e086410b85dd008e09745c48297846a2c5212ec221046208bc12e422784420bfc17a82ab170e08c4117822685270a5c14983d4844f2f141138b1c87ab0a5c1558bc885d32afc3318aaa855715b42b78112852f15ac2b68297177e0ad41b68ddc8537178c10c4297977e15ac2b782b306ce0db40748b4705362dba148c04d042d0a0e58e8235178909fe13f8b91163608945c2427f84fe088c1148b1484ff2c5c1178b8284bf15a42b781e484bb086410b85dd008e2c8211ec047042d089e02385dd043507f6113826f114e22cc0fe42278ad615b4487898103fb07f41138b8304622e62113c22b04462e220fecb85176a089c5c84023804615b42b4856f12a2279c6c489f083f72e0c1428b8a80470c4c01141eb9a1e1c4a013c3691701009636a8d10804707ac0fd80230ad615b42b48b8103fa03bc157823d15722aa45df8b8d004a1d743b382ab0cfe1974013423d8ada15ac11e8aad0046) (q (ReplayFast.packedGroup 6 0x27bc0ab89f30c6e056405980ad17260c7c58e82b30706009a1d8c5510fa21d343da8578804f0764184831f095a01fc290899b12e20ec459a82190bba009c4f643b182ea01fc37e80c7022a036c0ff89ed150609fc1d889e4950729cc5418a7708a2321c64c822f17fd27960b7834d1d6233724cdc56f01b22cd44f2497183b205d4184831f095a01fc2908d1b12e2261c108899b04ab095459a499b8dfa045406d81ff131a266c2288599981a32c41178cc482af076403f89ef05660e0c2908bb502620c5418f81571c9602745c98b1d04ee18b4327838f0b3235cc1ee4b1d9a9e082c2e183dc82af01fc2908391102a055c2638b1d1f911c9e28385510e4d3a8e2838ea29ad735ac4e94b3d84fe2cf42514f1783aa253a78acecb10ca04226dec1cf02e615bc1ac81c50a860c246de84e7004226b450e8b351e093c2e1528cc29b7b073c0b98dbc9e1300bc783c5c304153c16108834119990a7619b829c9e0712cc25681649dff05cc6d081c3027206846fe4b4985c22d22125c24b0332021277dcf9100722c8c10582730b223be604e825a8793134426d83c89def01842338c229deb075477944c58a2e131201fc513007d3bbe1a28c888af7141c2bd4e9d8f1e367474e43c5828a0f1214fc211053d3bb62218447076a038a363c6cb08421b1a76ec2dd14993b3e2f38f229d97153c23585789d8b158c2a78f0e9d730f9422a80cd086a38bc7114eb5827a0572753c4ad09621b2a3afc4730ebd3a7e2358f030c8d1cc6398832a8e4b1b943924e9d886e10d426c8ecc89d3037427481d50a6e14ec2228e9b89ee070a6f8c7111be210e2292c45f165e1ecc2924b8b87ca1154065855701561eac5c587530eae1dcc39c8f1a9d2f127474a4e898296345a73ac5510aed372630385fb1b752cbe3c78d411b9114962bc857b0a4a39d20d6c0cb1a821e3c70d833f035a1c8a1cac6bf0a2a0e52518c7330655274e2298a3089d3075427449b189fe26c231bc52113a514a631b8b2e87cf14a41f34e8388c23bfa51bc45b146d1e7e227879e9cff05e47ea4e7d8a163a0a6edc5031bb51dfe227877e8557114c15546af89b21c4a16bc2d70d5e1b2a737c7b316330d4c6a08f18899b032c22f8e6f0af6149426681b11dae2c62576caed1d9629da5f2c09d17c939d62688b8b81962e2c21a41ad8ca606b22e9c4710ba539be22f85791c361eca72dc64b091a10a2728c05f184516b66a08d9d0b5a1c42725c273164609b262ec7b30af1271e6d38578916322c402f89c68b8b17143654c2b985603f462e4e4988ea3ca26dac5151b69391e30683da9c8b018c7374e2586a6242a70dcd411e15381e6a08da89473120c51c4a558c06295205fc035017d38162a78ea71b5129562fc85aa87e7292422e8a5481470fcc0514df5895e3d3a367c66d08f50ec636783b09bd3178433b4de387de111a6eec61107ad11ee1f7847a9bb315ac7034ce98f1e35042978ef491b7034c46d4c038a0e17bc674846f0f6e300c73e4dc9819606b223bc05f1bb106b60d684db086d10ce1f784771e250e7e3ab8d410f261ecc1cf84329b87117c2a785750f6636ae6a0878f1b55370637283570e4536ae1f280cb1de936a60648f389b1f0fbc3e14d7b89123d1a667c3b30f7932ee4d985f1151128463db87a7142130866108cbb044a333a693c5511a4e1f426bac5071bd135be01d83d8906f153c41b4d6b9dee15d26b4cdb90cc9358e2f88e3c9ac31b4c66e4123868e048a25ec14b097912ae05284aa9abf052c5134d538012006c0ae4d3f82963a6a1ffc3ff081513266d984c90a26352a36fc6df0e3d171e2e38d5a9a7300e40b24c9788de325a674c46f0af532be2728444992f1ecc2e94c8f89863a5c6d945278da2322437885271e2932263688e4a97af30046448225191d1966098813b090603b232ac52102ae00fa2b3c1f703e60bf2255c1310276031c2268432878b1acc5cd4385840609b21c1c48f17ad033e6578925145a033c068c3191385033e0688abb1a7229ac36980cf156a14042f88ce881a332bc4928c9717ce2ada067ccaf124a21c443a85671a7e24440ff8aa3089a126424e848715362aec555850b0bde0e9c1f285571a7229ac0b786d31aa61acc37587db0fba1f8c3c787a30ee61e0c5ee8433095212ac1c183c50cb2195406780d10709354e28b8d6b02b228b269dcd3b1bbd354629c871e9a7f2adc64bc5510a0e15dc3d98d41192e34e66578925060628b2694c6791959344632582b704ed33de1a981b099d338f43ed876b19bb05bc1a68e1a996f171c2e28db0942328844d48c4114211dbe0b7834d0ede379a3bac18d0eea38c2657cf63156e3e7c6574cb38066057a657cf63156e2a8c6598ab5029632bc55d850f02d637b45c6873f153635043c7894f0f5614dc0638d1f042a2aaa659ccaf15763d8c55b8aa302d607fc2438aab068e2db2657cf63156e2a8c0b5849d03fe2ad40a58ded0aae1cfc3a08d410e9a1eac0d480c7014a04dc64fc2b713f91ca622c83a701a63c721c2c3850e511de628786d30ef12ee629c8bb8992f379c535433d867a327a64ac3e51dd932360b58d190f552e362328b8c98fb010c00f4c5789360f62620c50b1e0930f60b5816f122d1e7605583810f3930567798a70981f3c1c2124c0b883a3c32603c49303fd2e1e5c381b0980b) (ReplayFast.packedGroup 6 0x32467b49679f0218624b2cdab0e95257e2e086f892b3163c2eb86cb0df1252628f8e62928f0d2475d49278b9a2d22119c6d91aa234da0fcc1f9196208b461041f983f208cc61046e384320a6c37148d785460a7a458c26d13f9228e0788188812b025405e42cf89620b3a42ac17303851cb6066872c906f1b4c0b783430a16032c51b81b2903f30cc0788bfc87ab15b41ea47ef89f618bc6f446178c32185c36e8d708fa3037444447c780ba140c68c8e548f57068c0e1472580c625fa38bc6671e251c1e29186d902e615bc0e88e010a6a14e429d84fb1e0235340e146fd83a213c20fec1bd03f9066e0cd819309f519662fa84570e1119565aa80ea80a7014c10d462b8cbe16b2314c16d031516ce37f879e8b3f198c7744599816202e400f459788a20c1c76287b286e70dcc799455f8db21c8a023c4af096214fc2a080468a5b14b4458806300ba235a296c8a3124d0e862e083a089e314742c544e986660cdc64940518bba014210ec64b084d01463e3821d00a213ea268c00d000a0222241c48318d6319c1118c688907120c0d38c2e8907069c619822318610fb607a8c32879b0034002808487630fb448483d8875f05fc39283838a92072a19ec1d51f45009e15f81d9004e38a213fc4991d0d09960ed8e00845f14346f7422581de017c5a641758342070a0b8c1dd1c01059624384e882af05d40e680d9038502be03f85210aba0e247e7848f0caa0f640a88b93015e3ada09fc6d5168d04f619e8ca0826308941178cc8822b000c00781650c6d00e618a802703b23e8c52e4027804e16340ab802703b201fc15983830b6600e40b4817302e205d44f98bb5026204ec063844d0906154409e8115133e261c4c6899509fa35aa08ac13b089a04c40638114827b141c0ec807f05660e0c0ab85b3007205d40b889f30aa204ec241844d0262031c5da817702e605a42ba87b30f6e1e3c3d38727027a0c544b3413d827a358c18a8958827b031c4a389d31291045675085788073076403f82b30a42067c08a80b3007209dc03f852103b2067c08a8039056602cc0028b1b04d9045603f81d9004e14840cf8315027e164413f8165022a0acc00a858f0612003c10e8145027a128c6a783db089a0994278413d80fe07641598383004e04fc13f8521175a164418a819f02ca00541fc8115075e15b409e84b3028a0c242b883b11a9e0f6c2af844d0a96166437d80a50262031c4a885510ac215e43d987b51a821eac26b816f0f1228541f289ae876301fc0ec82b3004e04fc2c88fa50b1e0c2418a8521033e0594007821d09662c8c3248b3d1359045609e82b303860f3477d811514790ebe0ec831500fe14840cf802702ca003c00a82b3028a0ebc28382651a4d0ebe09f858f03b20c2418a807f0a42067c0138165001e087413f82b3070605141d780c7027204c422680a507610ebe2a8807f0a422eb40ec819f028a0c241d784d1014a04ec22685790f6635045768ce90f56135c0b78ec514e50f3609e80150566070c77d825b022a294413743af862a14844c3898d1a3626541f284510946153458e87b3074a3c9213fc1d9062a0c2403f8521033e04fc2c985910b1e0acc1c18027175a16cc0ab85c30c0616f40b2800f002a12cc09e821d07f209fc1d783cd0a59134669384d10fa114b609c83f90ae2157c2a58707057203b2278c7ef103e2bf21d7c521033e04f4259830909f614b425985710abe1c5c1b7427f8ada09fc3398bbf17da2fac34189ea827f076418a807f0a42067c01382b307063e24105813f075e0f741ec844d0bba17a418a83090aa205942598f810ada09fc4d589b50e1109960528658827f076418a820b0566099413785b302ae01fc290819f004e059409e813f07063e2400a84b30b2e02945d681450ae2157c364836f067e167c24d864313aa0f6c1fc85ab09e217a42a58db90df618a42838c8914c918a640f8a568b3f185c32783dd0c5618a4278854a84cb076418a807f056614840cf802702ca00542cb8309001e087410582650b3e126c37e481f89fa349a37ec67b0d4d167e05281d900fe0acc1c18521033e009c7c481450c2e128c1ed844d0b331fbc4f645978416076403f82b307062ed413b8b211c95055e01381d900fe0acc1c185210b2e167c004801b063e356c18a815702ca067a0abc07f0a4213dc7e48c570c2d009e2cc82b303b2055c716807f004e0c7c1c1831506121bf441b881f109620cc429c6d30edd20de2d485a50b3e165c68546fd862a16a42d2859f0b2e342c06e8309062a212c42988551b7a0d04369883710cd16660ec802717a60c5442b4157804e07c40f9859f0b2e01fc1598315063e185c2518832804f009c18f85b2804f076403f8157014a27bc4f98637028a009c2cc86fd0fde076431b815917a601fc1598383147e07641848637028a02945e9855703521d2c6a08de715091c2628387088dfb1664013807f03b20acc4f7815713e618dc18f8309028a02945e9844d0272031c37e85071a4d1f466a287d08dfb2a144f3834d1ac205bc7584599804e01fc0ec82b313de055c4f9895f0a4218dc0ac80b3015a2e4c18f8b1d06122f4c2568383133616647e189648b3301fc37e849b1c5a01344b98951042216624afc48314d91bf64b2895f0a0e25cc4d089510da617c43788d7f060d009e290807f03b2))) (q (ReplayFast.packedGroup 6 0x3d9c0d5888b06f20064009875d01ca021c7b787ff100a200c46e8381029631c23aec89f03560064009849d0eb9227e0058d811de63d9c0d58019113e02f424e8877056a002c00c80130b1a022c07681388f8f05ac3e34b4d86f2002c1bd80130a322d3424b8b8a87ab14841ea477982da1de25f9c1730dcd2f5e443882f179307547cf421d892a02dc10e45b98aba16e25c5c08507b12d1e2878b468b3f0e9c22783e50b3d291e36886ff0a0e291a5c3c49d03aa07fa1d7c35b075d22ee230850b0bde0e9c45d4b819e42266a5a6c37906f6146424b8ddc81770de4005837d0032156c6cc8d1d0922144460784230c9602ea531c0cd17e1290e1ad8d7702fe0e0a520c877062e218a274c4e919391abe06586ff08c21aba519c343068a20c2265c0190026073c0b980e7039110062a783e50ac6032c2008dc309961e22509c80b01963322507c16b17011abe3ad87fb0eae1e4c32e834b0d5e10da506c6ff1139282628d8d98940f15642dc48fd8da223f2501c51714c528061248f0893ff15bc0bf8a128a7b150429e84fa93f7032c39a8e2293ef192452149b18a361be24abc5510dde13743f842d78b9a0b5a480c2451db922ee7418e30908f13fc6c589b0908b03cc5f948438aa2127e37f870d1b3e127a3d2c2110f491f8e1088cd08f4b332c19b8cbe8f07367c6e7474186be0352384c1c30a8e36da266c7f70f262f721f4c58d04490f262368b86878b0f7c1ed838d1725078e02f85ef08e6377c3f187e50f061d1c1e4415b9a1e25c2060c0c113f627dc17f89fc81831d0448080c11412056c7ac89568183078c0ad89570e8224040b680c1078a354450680cf0da6395c4d3858d1b02078e0f183e903be27f21f4c15b12ae1d047ad890083c7056c3a081e3078b22ec0ad89570e8224040b680c1141a384c6f38343141e1d5426687d9045d056e4fb805b80b6056c0e989fc82b7016c3a0890102b61c245048dcf0f6636741f489fc82b727f41e2870902b62822384cd810789056e0ad87411202154438489ff0a260e4426386b30d863f1c50647098e82240418b8a0d0e8634ba295c16d0da6252c742890e878b1d04480816d140e129c1e28e8c87d3212442282b914650f1602d81651aa2280c1d385630789016e02d8a0d0e8224045a68a091176373c3db87d917fe0c6c4d3405b8e8224045a68a090a12158445d816d108e210c36980a713fe1e9450381ef0a2628042a78d0108d629043d987b50e1233fc5e481450ee6016c02c86b3098e0dfc055899b028e103429583e91f821e8a3d2c74112022d3475f472f96a609421e2c74112020304506850f0da605b43d287a30e5e1f6c6f68fdd1a120f145034b4d93fa1d0448080c1141a1b4c0b681d71aa2395c6974a6382b2131a519cdd3141d282e70387b291cf2f5c4d3474193fa0c544fb428b851616b2060c9fd0182075c0ef81dd12ae0e1c45d890111ce3a04505874113fe30845c547418a1a342c773874114061d3423c8d448183146c0608d511d2e146c6e58a01077227f46cb858b090e0c8c68c40c19176161c2ad80c0941705140a589f7140e1b0c5cd44cd82d622ec53188bb13fe1ecc6ac8a091a0628cc2668a0b169a28026acc8bb13fe35440b58185070e30847408b8b9a3a282c23f8b8b140135464ff8fa31176397c7d180c1818237ac50048e988aa23a24e4c17306be0712269c9c909a61fca6a6c55b08f216225c5cb8b140535167048a009a5f00844d34d278aaa14347488ea49a37075474b48e782d60c2c4734d199202282c50389ff0556280a4b2c9651c11342e2868dd499fb0d6c5884ce9819605ac772822e8ebf05ac6ed41b382d603243af81b299bb156c0b84cc98156309a662c487131933066ac8ece858f13fc1c0844f074e0b1a1ccc14b00be26c41cc878a970f03245c34cbd803a002c0ae8b328fc305b43f04cb1812633f23afcd430ebd32862a78e9e992715447a14c8d9b5a37b2643cb6d08a6136c78f4b87854e02ac5c34c6b80be0e9c066845b021638bc21b4c698db2157c79f871e98cf35340e5477f87021dfa62bc2bf06dd30ce65e8337198130be17a829a807700ec1ce4c219de637cc2ac8386981b140c7444bff8a122fb60b68e2a97d705b43f08f971e91009e24d80268bcb086414d85e50e4513e60e481c709f215247d44bbf84320a4410b859d000634ba0d2c019003a06946fa4bb589023c4a473c8f902de239a4b4c063029625a25aac46b1e512d366c78a029693077c7d94b4780ba32323dcc1d311650eee284805d0546117c066810b0e6a1ce43c787b907752cf66c08e391d012c8e3318a36963b125c7404b1b8cc63ae2576ceed01d12a0e222867c841300bc1044a7383b6033a1e4c3c9045d188e0b6862294db146423f8f551e2510063a981b087fb0ff42008108946f28dc4d84a5180be116c083478d8f1a13ea51fc4731e82032439a87371a821e041e481b289570e9c1f284ab0f2928f61d3845b086d23163688431918a198c3d9878f1b3a3b3421848fd91fa127a51bc7990f1e2f7250ac1df1a6d257e2ac85110d861a044af8e2693df077c6c044bd8aaa12f2474c0ab1b561cd447449e58d8636d24e9c02b010e26be00680bc935715540a581a89337155c0558ba0878f394c1e3415382a636ca4c6c1db09e125fe1dc838108ce30d47868ca292e3) (q (ReplayFast.packedGroup 6 0x6f41b58655037a0dac1ae81bd06d6046c0f081fd0336079c28e843d1bfe05dc29e86ea83370dac08d81bd03c2066c1154105971204120cdc1bd023607f42b5836b03ce19cc28e85830a6e14e4203871d0882066a203c4f50e36110a202c5370885100e2018c4319ea101c67c4403880633ec2028c468807100c2048c448e2f1e9c3ec8e4e8e17119c60f422b837a08aa375c35d17060d82373ca9b07022ad2339c54109da14d41b5811b037a07840f3851d0e3a37fc2c146559a2a0d72327c55b120d18fe06488da8573074c15c45278a0e149a314c50f0c510b1e2a982c68c7b143477346398a9e2d52310c5031d49092e095824a8c2b1b644d844bd8a0612f22dbc3f50e2d142e2db800a897700bc48040a181422e8a1cac55d07290f9e25d800a86ef0ddc1f344778a1611da2dac50d0ee916be2808b8c8a63158c29845a788aa28622d1cf2b1b8104fe0b7813e8b3b154c3e54595816e344227cc0811bf5138e2468d9a89af154446044cb88d63c52254c173102a0352218c2471db9108629d8f6080f3148403c819e83532a2410889ea829b076c5f340a98aaa02a40a681a8882314740f0440b85260b7c340439f8da605b43d143719b620b84261433b9a1234c431442ed80ae041a16ccbdd0f220b461f2856308150a3e0ef8fa283d70d4436a81eb1a090a1e2ad81d51a6d06b674e8c5c833b034c67b415f8296320a076c5f31c61039e2ae842081cb05ac7a5405b85860bb200ec1df1f3d002e520889b01ca002c2a8888b10ee141c00e845d0aea1edc3ec805b1036223c6e881ad10c5016e445800b10ee016c00e80e501ce03b440d855108ba218c2ca85a30c9e0de4424815f0a2606740a284c70d663f1c0d6c2ff10dd067628387eb014a2c944ab883c81db1544283845d0aea1ecc6a0837906fa157440d886301da1fac052842502be144c0f7848f10de202c3728edf13fe20ba0afc87f0e860c4c41e40ed8aba0674601887e81cf1544283845d0aea1ecc6ce80bb1139039643b831510c502ee37f8ed4803b016c44b400b9126016c44b888b10ee002c520805b003a206c2d1859d017619cc07288910da2197470a8cad03ae20aa072c0bb1116002c520801d1036143c1bc86810d662274506865d0e1502ee44588770016290400e881b06f2006400988a7105e223c14986811b020b6435981df1172202c072886f01960d5c631833318bd0076503888e8017002c25a801d0176057c02d88771482222c40d814b01ce18e430a887f0bde11641558c810926221a073c88b0032004c40580e7114e20bc07280cb1895039e44585a30b3a19cc44e865d190902ee2aa887703ba129c445856301762274506865d1daa1fcc3fa87f70f121e043c987cf07ca221c72f891110fe22ec40540bb8a3a229c271882f02e221bc0b783430ab62db4443405b8176224c02d88771116039c40d80ed1b9d06760a2814b1f9e223a076c19d110e1144076419d86f2087442440ed8aa21ed43a687b70f4e1dcc3d985070cfe158c1b883e50ffa218c0768795082216d40ce85970a62135425486210b5e18fc37587c90fae26ac35c419d8b46169c00e801906720cec17f82d104b6335a076c50710c61edc3ec87a70f66158c2d185a7003a006407682ff05a221bc12d863d0a56126c43f40ed89ae069c3f840e79016016c43b888b0aa2117c40d886306260bfc41e8f2910dd016e02d80e7097e21dc44580ed033a06b426e86d11062220422b80d30e4d06b625f8507035a20c444083a708ae0d1c069839f036106b62a88d890862209a0cec8770612039c43b81730ade222c520805b01da154415f84bf033a1b9a0c3c6ff068a061a0cec0130b3a087c0058595063e0c540ce861b0416128c41a883f136a10c2076c309035612fc18a884d104215442838de71a8221443d988c280b721dc07384bf0176222c43e83a70a16016c0d6886b105a05bc369888b0ac6006400980ed01a6195414341ad861221da02dc30900b606ae18a8dbc80b721ac1a086d3097e21f41bc88950dfe1e7c4418859043a016a073c0bb112621dc445880b01ce06ac22f85070aa215d43d9828f105e0d0c0d686e510dd0a3e22f85070aa215d43d98d41035628cc6d4800b003a00640098309104506ae22f85070aa215d43d98e1b105d039e4058877039e06ac2658877039e222c2d180190b3a004c1aa80cd043e096c073867d189a313c1478c548997132c43b41ab8032004c0d542bb86b221720d5c35901ce13e205dc8770016006405d81dd09e23d9c24e80bd110e21dc0ee851d0ad2290418481ab105e229c5f941ab9116006400981ab01ca284a05dc8771116002c00e82bb0176077c7d1849d1b02057c40d8bd7111e21fc1bc844f0702052c63f40bb857621dc4458563169a02ec3ae880d102620443ff8557114e075c1f2881d1b021bfc40b84a707022e023aecb4d0016004c04380bb003202f415d887711161d743af81d710020394413805f0156298a3afc00b0026021c00e8d8102be1d7c46e8d9110f51d7e1bc814b18e230b41c080ab10051d764148879100a075c5a842bb90ee222c15d81df169a02ec3ae881b110e201c3af887e900f237443d805f11d11d761bc82930d020b7c65e42bb835621dc005801d1de636040af875d05420afc15d88071f42203a3aec89f001600746c0815f1de6) (ReplayFast.packedGroup 6 0x151c33d87d700e20fe442787d1063e07cc0fb884b0f4a20ca2eac2b7108101c60388815026617544ec4811827200ac09b480f84f60af463d8138901b037409a80b313e639fc5b748078012004418783110115200606e8489088e1ef42a38e9a87f3037400f8e7f137e3f12005c54b07f219b4244800b06be0afc09c802b10c2007a005c00b0ad637d2140c21105cd0696005827b0ad603740d2427b86fa200213cc279199a09ec65f427984f20a0466c437b86f60df4221800a900b001476e48038d4e175c355480186f61f5c00547ff82d632344d544bd897a361c72a44d788c6135a3fec1350fe33f2c35347eb86822a1a3ebc48908891f3e04f81c28f87189c34a8d468f833e0430d45d9800a17621d0c03707411ee6150810301ee30aa1f5c3eb1d6a3e623ccc6ed151515ee23a83470af51d9e0b5850909ad1d3e00c8d550e6719e400c868e8e4f198475c471593d617bc4e5470382de2db2363c59b0f8115ee06481b11b4e15ea362c03916291ade36c80390e3d1ad661b81a718e91a6e18a802101191a062ae85151b6108ae325821d016e12542ca8273085a14a4115447d82961d3c6f640b58a8e14ec05a847d01ba109401881328ccb146c3be462f8bde11cc34946258a3e1b6473545d389da18bc36b45c18d0238845cd45bf890a3a522d1c5a31846314c07b8c988b47168c07d810317ed168e5fe80f918a109a634c869b07bd08262e482690412106c134842d1a92090c1ef44e98df2126e18d8ea68383145427d404b89f6012c0e0448d8d8a36ca237c9531f0613f4281893888971c0c38286651bed10fe0018eda886f03245a34401924e1b1a1f5c0051d8d055e0ab8e6885b3145416c401386f6002c1f380130cda112a16cc2d90d7e1be21d4c35903a6315a1b9cf2d0f310b662e085bf1b610b361a18a8a82bf14142378c9281531ecc73a40398a921bec2b6885f145a100401c896b10ba229c4898a5d0aa20b6446482cd0dca05fc0e580c7091a194c24d8a3b061629840af8a4f08be38ec3d987b50f1e14c43a68d2d086e10d41d283a907d61d9c52c80a9097a188435a86b706e5057e5168401007225ac16c82cd0a92217448988a714ba23240bf81cb091a126c51d86e50a8a1f0c21f8a4b14be058452c847502bd126e32980c710c2218c29c805f0ba611c43d987bf0f1e1cf40608a3d1a1a041c5278a45014a168c21f864d1cd912366e082cd9192152442e8913114e29742a887030a7228740b682cd0abe12343bd87d914761edc6808e79148a117c2198a4e891b29847cd86291ba2123451d42cd943a23241a08a1d0a92217448988a714ba15442a282cd039613dc24d8f290f9d126e226845f088a293a166c8a714ba15442a4885d059a1c542a081b9122628740b680210e621dec4d68a3b1e52147c22f849a859b152438182cd038e3f2c27442d9880228b42a4803912d61c0c38281d30f72071c50e82cd1df20d042744039880228b42a28539007228ec39387d7122605ac28682d9143a0d0c3998a5d09ae11bc22b8a5f149e35ec33684f50e450b6637d85391622194c3128a5d13de077c5a48f9f14b2293c16c8a448c4b2c443f5846f08ae189452f47eb8aa21f7a3ebca2d00420c2419189ad143a214c5304727807228ec516853911921c9c0b88a5d0f97282c2e947c9800e0222393c913119200e451d872714ba154423887de8e4f00e451d891311921c9c6748a4e8e4f244c46480391476251452f81b3868e06ca292c347079100e651686fb0a7200e468e851904fe05c452285831192244c2ab8a0f08fe293a246c14514b2144c5e34039868e29742a88401145a151401c88c91b5235043d980c9091a194c38a8525149e1f0c52f84750e4e1f7c48947278a821484731832302d21c9c530448d8abe123201cc0c110c2218c38185390072244c72a816b0a12345c60687551a82135c0a28a590fb21ecc2268fcf0a26063c5228bc700ae2ab46e48d93149d00e619180388937398c5274401880228b2246c7b114c110061ac896b06ae287438c886110c61c0c38285390f92297c20082bf1bc229742a88de71a821ecc060848d1476126c52a86a8891b14142ba844d08c61a9c3258a4488031f2452f835912d60d5c50e816f0e320cfc29c88c91b5203241b387550eae35043ec87390f66100451d85d314ba05c44a28913149e342c0d38a508803218443187030e0a151437d85391be62ed452a8a5d149e1aa4200848d14891f261ac896b06ae287438c833f0a721f244648da907921d5c52287650f961f3e01089ac8f97032446b8661149e10cc51d85f300c228fa3e4c7c9056603023e4c7c91226373452e873393de285439947c983b2008464d82a513591dd60dd835c8ebf37f40cf475d8bc20eda0e2c17303a207122dac0630be616d2363cd4f0b9a1b1a167c4b3059d1a1623c83ef1da239b2341c6850d061a2c5ea468597c61a145e847438a7e12b429a8b53085a0f3c214471b834e2d9211cc239185d1bae13e8b448d3b045c58b4673848e3c1a32ac4ad09d613841ee83df083a2d4a2e3c4ad096634e20b1c02f095a12cc16d819702c512be01885c6887b16f434e8618880f175c2034409825e160a203c4b1095e16f479a436b805612bc259809318f908ae2ae842883fb352c4938db08033163c2c886748027004c00c80e28337))))) (q (q (q (ReplayFast.packedGroup 6 0x34744538491128a03a4565899715c618fc22d8c6487e334742ad85891f3e3d9c23c88dd1262264c5638ce915c10e863558423074210a20fec44b0dbd01c60388cdd03f90f4e2f782bf874e0a9c39641fd80e20fec05a831514a501c603881fd057e078c4538d1d0b1a28c41e98f9f0d3614b460043d38cfe163430e8a3103be0da434d852d183a309430f87a1068629f215fc07103c63bc418b83690d6d07f61ab807187f602d41f883f300e224dc5408af515fe1b4c287858d13c2358c3f28747057e397c6a68acd03fa2b9215fc3d317da2372038c3f307e201c433f83fb016a134c2858e5f0b1a0afc37f8933122a23c447b8eee857f19fc30e82bf14fa2b244ee816d1ba61434031879a8a170f4c0eb858d06d2347434d852d0c3a309460e834b0c3d134e4978af114f6097c2f8858d13b50fce18b807087e30bfc03843d383be074c4978af115ea195c4c841e387f602d4579407183c60fec05a8a5314b624342ad8071142a258c32b8a5683c723741fd80b514a6296c486855b07a6258c0eb8e5f1a6e28d452b86d103c50f4e1a5816b1caa384c3578a570cca292218fcb011c262bf217dc2fb1165084e24a82b7016e073409d8197042509c62a88a048427192c24a82b7043a07347268212816b02d455a421384e204ec09b83d31f961a920d5c3f10cf902d610981ab01690afe3d08caa835706ac184832315fa0afc3d842c5862a296215fc7b31a8209ea05acad904260c8c15f84d3016a237418f830915fe2bec2a882c515010c7e2a888fd0aa22bdc23a85790f6636742bb40b5839e05cc2a8830907e62bec5408aff0a0e02d42ba87b70f4e358c18f89e0816b2bec226845d016a2b921f9c1cf02e6154436685070aee1fe46d78575089a02d418a83f2816b36841f780dd1f8a142c0e184451bc6068405a85e10cea169400f44d3861216c215fc21306460afc46e85f7039e2c0418485510dde29f424f833f09a627e2377c5510faa1b3618a8a568bef17dc4cc8aff0d73282c3d845f78aa2362447e89948b6316c44cc8a811aea2bfa2d8c5511b1225bc3ea8994857f084c1848ad904260c8c2a882bf150223f453e42bf864616c458082bf092a076435c85f684e310b413846b982e63684446888f14b23bfc0aa814f1cb917de6e987f50f4e0c7c7268afd159631044ef45b1932e3624580427b84f629fa2d4c2ff14b115de6ca8e0b0da22bda10fc6ff1601084e109821f156913261ad844b1aed087e185821f06af1b941ab871f05fe00e210fc2ff0aa2296c47e8a568427084c55a8a7f043e154457c8afd131616344ef42c593161b3210fca7f0b5224d436c8dcf0f6635046f3831700721322109cab50cfe2b6410f862b14fe15c4237855111ba15dc3db87d90f4e1ecc3b5893502da2ffc57e8fc7014e1b4c4a585b106820bac17782c5042617dc3e287a90d711b362c689e08c570c5c52c44d3856a0dba10fc571043e11bc2ea84d3122a373c1d487b31e5a25ba269c2bf0aa215dc3d98d4109a609ea2eaca7f0b5324d40208b0089a70d647dd421f843e0302264cfa912c5100e01c8f0087f3034c3664385862e1ada1b8cf4512e10cc60648ea2865710b42ca40b981720e12190c98109ba1bba17dc5491aed0be620e827684f7379c4cb421f857e0874325859509c610b2106c3530c55081e0e88e671b4507f622c8d3b017502ce09980b283ef1c544f641c784ee09b465b8b208267352c1b840ed85f60be466040bb8a1a018c07640b3875607f452684c880e702ec1f284d280e3074c7cf40698a3a07440b9819e8017122406e827b0266071c15e82070016074c038816500d2215c059811f00e617a434a860f1fa20c8442d833f0a4e219a059c1f504da2102034c48901ba09ec09981c7057a081c038800b0392074c63d80690656183c12881f701ba072413d84890cda087c001835f0fd901a60e382bd01ba122413d8c7b026a002c0e980b300d1081e0f8820d18f604d2059c0b313f907de3de83b5043d07263358cce838f002c0e989fd00e2002c0e983310266071c06e848902ca192c0fb84471c321ef4354853709ca1bd47eb81c883ef037400581d3038e09ec244867b03ee04d4458802f1c9507de0e980dd023e02cc427880d185e1fb20e3c1d3193d04ce00581d3026607dc64f84890d4e081c06e8489026a071c11dc0351e0d071e33381d3038e27f2103c1d30256047c500827713f907de099800b01ba09ec15e8207140207da103c2bd040e07c40fa826f1081081e15e80dd091204d4099860504f6081c11d880d0e550c8606e866d075e0caa103c0dd04f60af424481350016074c4fe826f016619ec3b441f7823e31ec13b8840839324145118a29144234fc51341c7856e3e920aecd5f120904ce00581d30912327c355400b81ba1224400866b0016000c0048811101e0adc34b821b02ba20441038035026505760ae813300623b4c20189f482bb00ac473400b891203740ae84f70fae151413d83f90a8e05fc400866d038e0d7c15f813707de14dc27780110cce15bc005415d8912037413d83f9002220043368071038607242a3815d1b6e1f5c27281f706420d7c40385d502710c8615f8321011604e20fbc1c30a7607242d481f70fa20d7c5e3858c8fa3222442741f78022022c09c82bf066101c606e827b091207340b988010386) (q (ReplayFast.packedGroup 6 0x28dc4c2482d86220d72415c381089e328a414cda5178a1aaa2a9c71b161d13fe27f8552904f12142df851b0c1a06646c9482580be2e421fcc3f91dae3ce2411c2a70cc231aa410c3a700be116c693481f9aee29aa25ccee1097101260248d34903b3b7c6a1881c8313140c0a58188903b11846c144cd8dfe133240bc063108d0d464be835114d50d2e1a588ec8eff1b4c73245538aa61dfa31fc0fb02022fc207fc0ff1851153e2a7863e8ca317241358650901f203c23184511525204e2b68719013d05060a082ca902301241eb417582f205d2006c00d11f5203e54b844f155109863198256844f0984113465b812e098432d44d78a0a135a04fc54b013e19ea406c8d500c22a6a403c36d05810e6e2e18d5684371e346b64003873a0e6c001821a838312b40e040b38a2202ca2bcc4870af1200e0f886d70d7a0b4c35847f38b36177c18d89588fdb270415188d28fcf166c4ac478d8ade1e323e8c5d70b86186a3e7cfcb0c6614a454143278df21b7419347c589da150438e458583a216120cbc19711511eee0cc81e88437163c10d427b8a3209ea210c58b084216222c2c1730b0918d631a8ef88c5b228448c806111dd03163168529018a096a3d4c55715451e8655e80cf12f91da602f850d0f021f643b4479d845232d2141c353050606723cdca23070228823c4c6571609026625680988f0b1e144578063119d1e1602f805d136d01ce22980728ed33b04685475f88fe0eb469283b1188913361a484cc8e93374c31187f4853f0a9414f472f8cc6115406688248e5b075c1b745658aca374a395cd8100e104f62d0813c8e4f080415882508e3f39340a88b928e2b15542ab8ad88bff34b41bf85b687a733d47868c4480773acc01d8068878b11841e9406f8bfe122c03783c48ddf051402b80688b0b16146d146e1992a0a4a36fc7931cf512a60e684a88d9b11544b2437b86f61da2310c4551b5516de2aa8620890312042db452b8a1e14aa255c44f09550cee287833a896b12d44bf42258772089223bc47308ed0e7e287839e8d7f07cc5df41f980ae07e2357cf4d103e03dc42246938ab2144413b826f012e2f7a04cc09917bd1a160f789848cfb19845ee466d8a2214f2225c66308950b5628b8159098a19b416a8e92835b117c33181ac8153350428280a88cdb05cc0e68da10ebd199649f8dcd1345131e36c84c70d861aec36c80391709193e17b89668c031b6428d88c70c9d131e28a86bf0c021be21c8c469138d054e28a86c302a5035e1c884c68017035c00544cd8cc61334485463f88c639121c7c38f098d184637f863e8657087472f832a8733119c1cc437d80fa0af427c8f8f0c220df2326c5631e1d109e0ba800a810714840414033996600cc00a80bc87171754213842907161b822f3c55b0d09014e27d85e700a518fe485856585a21fca075c6d50aca34140b780ea8c5700e46bb450b8e3e0cfc28546038cda38622fbc4ff0f39175632688b68b630e9c22787ba8b53075417d43f988b20fe22d2c55b08f239b2268c1e905f50a366248c79051a31da015c02b09a202f22d0c67b1f961f3a1f0c26f16c209ca1bec3e10e5d004e1be80128aef166c2bb459f9b763c022c6c5430385161629d81c28b0336142a08f808af30dd430c45778b4219da2bac5f30d2514f62498dbe8a5b0f940698f1f09b63b62285c0d3190d134e6d1853b0389132e066846f8ac6143c7cd845b074e1cfc3c78fdf073d078e1f284530aae197c2b28d950dfe078a225c0cd147910d62ad8da287c714743be40d98ab60b142c2405581b20152074c35301d10856153872680e71bfc2b280728213198423080cd0d2210d4084863b07c5039610a8ed701c90fce0388ab4858b0bec1ad817f0dca122c2c08d7719fa1524633853c817702ec03187490f0907660ec8be6846b08d471e41ed83da09ba038c2c500e10fc67378eca87d3192430186aa8747000c4d7431f86a60f2213dc47f0b15087e1a683c883c71fcc3fb87890f262da2038c31f00e22b6413d88a703ae078c779893516022b2c10f83e91d2e059457e83a315c50fa656c88dd0156017c61b89d31801078e49a862b063e09ec45385a915fa29fc580850f1ba629643fa87a703c50e8e368859e84f724d4315827a85d71b6446383a284f70fcc0388ad90aae0c7c1f483f108962374580899715fa29fc13d894502d60d0c369875515c6371c507833905d5112e18f83f100e22b640ef849d1f4632a4580894515c6113c56543f187d201c456c83f1063e077c7d18af915fa29fc565827b0da61f9c6ef43e987d20fce4cb865715f90fc646e8af90a4a265a1f4c35716010e8605584ca863f18ac18f438797da3d4c3f0431f94b22bcc18f82ff0ba90c7e18f8af305fe223c44689351b9e1ecc6a0827b06b203040fe82b5040b164432482051f490c7e49a8af31b9e1edc3d3846f05fe078e57e8af914fe358c18989de835719b440040cb81960e9c22d8f1e82b7200c35383a107de06aa074c15b1d1501c60f1855b02e2078c03880e91ece24c472f8ac71f3e0fa446e40e983c601c40eb80e9063e12441c3864b056a1a9c32989970dfe0d2c38787f90eb23bac49a431f9262264c0b580251c262a241858af681d3078c0eb80e900e22bec49b8999141205ac18f40e980e2078c453855b02e20fc40ef8af911ba) (ReplayFast.packedGroup 6 0xc0c0be41cf80b200040c5821313f9062e0c5818f80b228b20c5c0591576000418c80d702f201642a889c3131629aa0bec11d00a905e61818000829307b413b4055803e2e4c02a4147839a272209ec0dd0e11035e0008059157a0c7451640598002073c0b980d706b20aec0d0854900b20c54165813d0e41035e02c80d700020c8c2a88a61143a1f5453241398f661edc6ce87a71ba62c344f88c4115a904762b782910b1a2cd206bc3150001023e36d8e7280b30c24000c08f000201641ac86b70e6200043628058812300d405e40598002299400080590a1215441e58349143a127c1858a6080b70eb402d8ec2811f0004516400b8912023c27b81790015023e06e8da1084d016e28f8e3480b300044894041972a0b8a000c18b1b9e1edc3ec87a70f661dac047804102fa04e42b8811d07e6063c0f48abd000229ac0b686290da63f1c4a5890f028a1acc2f4805700b60cba000cdcf0f6e1f643d387b30ae215845be887110ea29ac46a8abb0c523f1c4a5890f1f360e7c23a85eb028a051c0a481a70d66016454d8ca9186e07bc06b84a1017a10bc0488000831f010409c808f0316373c3db87d90f4e1ecc3b5817d157a08b4535405b8e4e0804107805b05c504766e787b70fb2052c53586291579023e0c580410272023c0c7811c842f08741c4822a831f05f409c857109a221dc372817f06b6159c15b82050991047609c80410316023c1ad857119fa35dc17d8a430e0a18d40f480dd023a046c55d86771556178c22e827919cd023e6e787b31b3a2af43058abe8083062c04783050272373c3db87d90a12085c361831b14d6270c020816d031e2afc03186251535023e09c818b060a29ac55d8551042e023c46a8e490636270a047cdcf14d6010455f86d90f661dac11a8aa3063614542568a6b068205b443b88730a12270c108854f05de0b9c54d84d50672023c2cb883f155508d63618a6b1b6a05146eb421794d605b47af8ab4831704e4492417d93fa04e6189821702fa030415a8551040a08d40c5833f06aa0d644f88a8f02da084409c88e517fe18e43bd873f15be2b543b5864b09c61dfc586413982da15440e98317161a1dfc3b88daf0e8e39e46e8890f0c522114226807100ae051456a8fcf02722b7c06e845115dd062e15a820505720bfc190833b031627c441e883b03f9062e2a8805d0546062c1088bff1e521d142268761046e17a4355864b15be221444381fc867721b443781fd151d0c86472880b101207f215cc1d305fe0ea435f8a8f0dda27c211ac9411032206c1ac81fc842f0ae42a88217067e0d541908509093e0c5c11a4321862e0c8210bc2b902fa030418b8321056a38441908dcf0f6636744f688e30dfe0d24151821700ba1c3c575818b1826194c56e843301190c862a888fd127d0ae617f81d302fa154415c833f06420c5c24f8a8b13da1bfc36a87e11b8e1fd438989470ca62004575432185720cfc06082ff03a605f415a8551122e23d436a8211062e24fc2838ebd148e383c3fa844d0bd2371c35482e705de0a6c16181690b421e9215cc2ff03a6154418b86bf11fa0e0a138c211069e333211aca8b11c60e1c4f6418b9a0221940c542178cc60eea083c0ab08d6141c1d08235020d062e235878a82fb09c40be893d062e008417f8b09151227ac0d4818b068223843bf8f5317fd062e1ac81d305fe1afc3768a8882fb09c40be831708ea03bc2a8857100420bfc10b85091c761ecc3da87b70f7e1dcc3d387d90e7a0c840b68bff031e062c6f6877b13da20f441c883b028a0fcc4e5894b0da63f1c2898fcf0bda17ac35986230676273c1c7853706fe02ac206840f0f2a0ddc34483fd13ae1ab40638f270949085e425891682fb0c4c138817d042e0c5c2a882ff11c623344c588b4842f0d6418982ff070a0d640e986bf1b9e1edc3ec87a70aa20e0c15c898b1ba218a47e38b9d107620f41f981450d66085c4e542b99b9e1edc3d389b3197621b443789570e2e1bcc71982b9028a29c435980d707e50e0e3cc89ec842f035c15c417d84e213b417f831306b21e0c10b82910dc605f41c14783914a23d41598359122e0a941a08e1c89db0bfc18b855106261e0a274c4ed09d102ce2ac80b28ba701c44bc4109854e04221f5cf0307d50df6186837c8177143405d422b856e08aa274c4e109d113ce27985d2896b0fec25a4225830a0892195cc0706550afe23982be841308245a9432195160c844d9484b927e262c47a478391fe269c4c588f884e309c449e8b0b05fe0104544427190960bfc4288271054e1e0c4264851854215440e9836f062e008419f82a513da127c4f8484b90a224f458585090aa2212c6e787b31b3a0c2c3058b0890a3030442882711b9e1edc3ec87b31b3a154418b83131b2a2c34472832113e121460e982b3193509c64a0827111490a7e70b829e909b23344b088e487f3034c1fc484b87962a22424c66318d5210e1a486ff0e26251c329880115cd0d2e1a58843127d211e0a588ec908b143c5b342719c8609c2420c5f104bd20fe6db8a390a6e054a41aca9b1882270a116c6d30682243c0b6894b00ae0bbc2f4820f045a270c10082af04a1035e28980d688ef26844b98b9d13090e3e289838e878f11cc02f87a70f021f641e38476858f17cc163483391d6142e285891c906314e4065482f931e))) (q (ReplayFast.packedGroup 6 0xbfc4b980af13460d044768dcf0f661dac3bf8313034100460328011014e02c408c80d70a0e291400d80dd0106232200dc0110162029c5228065015e009c09e834302de006a09ec0b1143a046605885510d8a046471f8a64823302c436280af1b122c3206ece05119902c618a80a7815e029c0a386c502321ec406e40a785fe029c2838e750f6635046f38dc5122d029e05782ff01b9019600080af014e268c28380b1134200444c480650f6e1e9c0d2831300f9029e05880a701ae04643d840d7815e2982053c315016200441a380a6816302c417f807c816302c42a88e3f01ae1b1453240d786060bfc2a880b11c7e035c362894081af3cbc3d840b1815e02c41818a60816302bc584801115ba11a42a887df127d02be000831712d60c8c0a886d9062e00e40578f11002202c45228451149d02c60a883170d6e0cfc3b38912815f054418b86b7067e00e458a80110646029e6e68551187a24f44958391035d006e26b8a3a8023029c00d8011015e02c406b8039162a298450e87cb0a0e28ec6498d8f08be293a06bc0af014e00446c486b9161902c605780a70036004452f857b14c102be19180a71b12006c09e8a64814f01f400dc01b01ae029c0ac8fcf00220c5c35c87cb15a1006e06b80a702b2157428b84c306fe3f3c26286b30002004400d8317134626143d884710f6e39f406085e90bea0ad4325895104023da413780b1083a19ec35240a780220c5c05382ff187a0cc406e40a78002035c008831711da268c17f8973014e1a12054cd61127d006e18a8011003602bc05440dd800207b2057c6b9039d02a600080d70aba23b44d189a11b9e1edc1e3898503de0bfc4b9401b8022035c0008551027a1b0c4f284c10d0205141bf80a9031e36242dd847100362502054c8ed130a055c238801b8ed21eda008c011003602a42838e750f6635046f3831506122872054c01b00020c544b5401b8152373c3d98d411b8a02a46e787b70fb21e9c3d9801b0022035c000856100fa22b424a82ff12e607bc487894b130a0f0c5ec852a8153006c00886e9000223b41a587b112821ecc6a08f39018e034c367892c80370044283801b1cea1ecc6a08dc50036004448985071cea1ecc6a08de701b9006e00880d7000223b403e87b10f6e1e9c17f897303de11da008c1ab0002035c0d6815f0022006c4718899061202bc5458ad10152379a00dc00101ae06b40af80111156085c4aa40118db20c5c00980391e222c5419184030cd21b641ca856d0aba070c008801b1aa6060c7e783b70381070e2018515098e3f646b4415f835a070c0d580d70002238c44c89a3161202bc1848ad102be2a2a0d5c1ad038606aa0f6c2cd0cc906ae0d581cf80020d1c33241c3864604f618b86b7067e04f46e68912835b054458681511b1206ae00089a28317003c3e440838192191c649834d19421d5c238845f148a1d9451d8a4f010610cc0c589ac834b26844b989a31ac625420d0c21112a1063e6c48ad48317194c46b41878f6e1f643da874d0f6635040a5816b1d52228c4d54179934623b40bc897302da1cfc3698c0482f3059c4764157934215cc4c24139922e1dbc47a40d782ae035c038814700722c5409c415780fa035e18a80d700e20bfc68387b31a82379c61e8f5f122d035e038831501ad054618b813d028f3624532413d862e01f209ccd0702331ecc6a08de71439041e65d8a8a81bb0bfc48b40d780020bfc42388ed1bae25ca03ec00112d5019e14f896080b305cc0e6815680ab03340d6400b946e0a5c2d84001831e01f4033800102b23f3c18c80d70a0e062c02c800b0f621ed43db87bf0ee61e9c39e817900aa2a8c53589c31cb2041c35980c71406180c1bf899b155501f60c780d70a0e019c0c580590002002c3d887b30f6a1edc3df87630ed61d343b987a70e7a05e455a8a6b00aa01f45518e090632270c72c8107096e031c4cd8603155501f60688d8f15560d0410882a3019a0a741404067831e0164000831d157a0c0c3d887b70f4e2a6c5358c4101a101565358f51157d002e005805911a9002e0c580590002002c0338e4d02b2213c726815100fe12fc0b981cd102a145c6d0805480cf063c0008173039a002c40a8517095a035c6d0818b00b215bc18c830302b2067c0338b5d00fa323c29d814703860f9c08c810f01ba3a4c6fe81f103ea22c206ec2d30906270a03ec6e90aba16e443982d48017035c3748001039a062c02c81730016148409e807d039e0df4194862b0aa2288c5128a2f08a2291a03ec0010016062c02c8873097e05f2005c1cf0316037406b8059027218ac5138001039a002c28380590aa228945118aad0f661ed4508878f0ee601f4510879b057a12aa09cc0dd000207340c5800b01ae01642a8813915222a744628aa48273288451284cd145d037602c88730002073418c818b01ba06ac0e7817901ae141c02c85510ae204e440783070f6e1e9c41a8a6a82732a4453389b903da2a7206ec1cf02f200040b981cd1b42062c02c81470a7615240d081a51bfa03740aa874081bb000402c8179028e151c06b8a170a0e07340c585510632276406e81870ae2203c28383070dd204e453541879522299c54e8aa508ae061a06ec0dd0fad07b6369865880ab12a438f805509f20bd408e417d80fe39342908173039a368418c8155029e) (q (ReplayFast.packedGroup 6 0x59456e80a7151a29bc53b86ff00c902be74c8983102e261a053c16d102e2b4c0588ac280e7006c281814b00060bfc18a81df05660a3c057807306de0cfc6068a8b161a1b5405340738296229c1b7833f181a260c4c3861f0e4a267a00dc003062a24fa001c50105fe077c4f782b30006052c00d8de1003a1274779836f0a7220a42c5833f09ce30340398f8d014e29c453a89731056059453c40a7894e05b4053881715aa261437f8165158a1f84168876c814f2b044c4806302ca063456b8df90e7d01ce0a588a7128a1c74329882f1311006e001814b05fe0c540ef82b3003601cc05780a7151229c42d78a74814f05b4053881715aa210456740af892602dc09b813b0086065c04582030522120a039c55503be27bc28c8499129e397c29b8f8d01ae02bc5448a8f14ea01cc53c40af815e029a06bc4990e9e3c4a057c0af0be22c2c57480b18dfe1592057c16d02961404253825f0de22bbc3ed87dd0fca158c3d18d2d0e8e0e942db8e610319029e56f884115b5006e0a581df114e0a3c7cf836f067e30344b98989130a05b440b400385fe0c540ef89ef0566000c6f0801d093a3bcc1b785391052162c273801b125624a4415892d02ca0d9200dc8290e3a0814334861b1256278c494400383be27bc1478f9f0c3a245c495893d12520e042f88211054a331c0018ce48027002400882b3002627bc196807103be244c0a3836f067e30344b54013801200444f78071056629840ec83090026297c28085f1143a0974532401383b2244418481df114e33141b7833f14be2874522896b0e06293a008c01113ce006c0088009160e029c0e98013062a0bfc18b893b150a2c1436a88410fc22c0c6e387f51085029e0088b07133a004c18a83170f1224ea032c063089e14341a486630f3e14c426e873f0319006e00889e700220024159801305fe01941ac83a902622a1400d8b0280cb004c18b82ff00222a1458288531339006e10882a502790026010801b0012029c17f89b28037008400d800900ca26b418a8317015e01c42888559002e27b43a489f0815f23d40b6877713e1019600d8009114e25440538317001227b400d80af068630340388d8106da0da4053840b06f23a042ac85110012379c3aa8dc70fb20b94314877f028a12345cd82dd00ca20ec45a89cf03fa0f240d440af8012005c053c009135901761f0825b100a095a00dc0090022004c18989e6802f0c5447a401380222972004c221014e00241508367056a0db46c0807100260c5417f83170036229c4e886bf002e031c057814b00ba059c3a287390216113421040af928209c448b401b844202c40a580af003605e41a0897280370d1c00d40af919a02bc45640b1922e23b4057c3410035004e6c08071015e004c185832302c2244c0a580b118de3efc1998c6c8163140c0a580d701620462009cd81015e01c4110801306120584489814b020e14cc7b2808d119201745fd410794ca04e453040139462134c00940af8442229c1c28151002733740ab4009814e15a41108009062e0c2c28d80131192041c50e896b03ae02bc6454107862e0c2c19188c9122629945f58a1c80270c8c18b88a7070a0cfc1b48d9700e2232448987c712d50026053800900260bfc53082ff028e041c53281398cae25aa083c2ff0612244a009c009014e056418a80170272004c545893f068a05b40838b0902b6075c4d18d05181a1d5403887d90ab208bc6f98ad082b736047b3807108fa2b72083c315127e01740b683450dfe0aa4083836903ae304c4d1869b03d620743298a6d15d5041e18a893f1b022ff4038869b08fa397c56e4013862a04e411081070026143c32b838712e6075c1128c148027245c6e987f50ff21e9c3ac8c411a0a24a400988ec820f088408386ff122e24f41a282a90be2338c64483690a021caa09ccb0d151e25040b689810e7e35043b58de7134a075c1b7833f04221dfa083c50f070e041c707401791ca23344718017114902a60a58816802f097c32b85f10bea22b447088d90027075c779400986ae029c453822102b20c5400b8013040a00240fe833f06d236047b38071003625cc47688ad131205b423e4017914e005c4d0897311da22b44b689a2802f08841a3801706d23604038801b981a04e448b4017868e30f40d787551b8e005c00d8a8b086e245a00dcc3d035e1d546e387d90ad208840548071095a144459a81391302006a09cc93f0da604e2054cc0d0151005e4668d6111c5002600b800903e207d420a80bd0c9609ba0acc0a70ad2088419681dd0a3a05c429a8b351192322c50e41579192297c522852512d50546362832c828f0d5439640a7828e0d9c15a836d002205441108a5d05fe2c1409880a7160617c40fd8cf0828f051c00882ff14b9054618b8a5c828f00440a3836902ae326a0a3c011028e2a14110821102a204f40abc2a311bd05461a787ea828f08842f28f05150904f666187af05360a446698ce1052a316a098c3411509029e3768a848107029c04181310f390466456897300ba05b43f08f530319037628c89d481af2a3c32089a481630d4c60640af843207ec59a858f0db63a9c37c40a7810630241118c108107305c0988cb880fb3474248864b0ab6056a032c41b05f1009e11e825480372c241a682111e15004600d801100f9006e18a80010022) (ReplayFast.packedGroup 6 0x65600081e6822b1c6c5a0401d83e212b425984eb09c200d40df823500da0f7408a8195086200741f941158c6e0b6c08a4235814e08bc245848f03d22dfa117c53f0a6a108c107842480e301c448f4223965a069c5ac41418dee13ec179814084432dc45ac84b716f5086616784fa80e701cc72a405b8ad6016a0fac2570279075e4f78a72835b029c539404d83e60132043c1f5010d062e2c981ac80df146403740bb88b202ea080c5df0fcd02c606980b081f715640108b3280fb062c7b3821900fa08841508d1d020203ec0eb843515562afc54d88491249088669a84e51b31086610c81ef00f90866080849101f6075c21a81ed044206d42ad8e810b0634742708219044637645a185e68447308c555845b153501f607d84911d0201f2110ced30d39086607780d083af075c7b34101814e03bc080404987de156c0244217814e25f209cc0a7155504c605381e081f703ec50480f081f7062c09884911d020fcc07d855b1be6251405381ed046a2a6c5558821019a0dfc2378139103d062e07d813f814e2352098cd990a3a041605389248203366428e81e11ecd03ee2ad8df309223a0410c842d042d03e6095808c81a31e1431640c99546119c54d40bf814e28b2027c485009e156c0538234809f029c0688ab5014e25f405388d5014e1ea44a280bf1546013c55f80c901561b4458c897106a61cd43a587870eb638243fd81450e1a1c44149852f0ca60dfc209840d0c76119c3518a9b05420412068c0d1017f02fc0538485128a25f455e8abf1546235441380ab01920d4c1888a9b06c6119c63088bd187d034607c80bf014e013c4a2897d157e2a8c46a8971145a1d543c080fb15361fa406840fb8332286a07cc0a711aa03e4053894512fa1c0455f40f98b7e03c60538abc817f029c0f08485009e235405f80f1046a162c079c537195d03c60f081ff013a287c5ab8a1b073a03d205fc1ef017e02745f28b57044628b205fc5a31f7203cc05f8c270202314205fc0fb07d9013e0538485009e1a640818235013a14dc576404f890a251402780bf013a287c0a487c3047902fe24280bf046e111205fc04f017e0884242894503ea139427a83ad076604c431985830b1614e40f080f90c0a183c07840f9809e02fc0a4800503d63edc24283ad006e088407aca9b15461b9c46a89c3101a1c2a078c15b0c360c6418686c90d620b0c517895b027e29aa05fc485128a1f0c081404f809e02fc24281f501e203e40178a0101ea062c69287d0831734840c5837a81f302fc24280e311a903d62df831d03c103c612481fb117e038e0788c2301f203d2027c485013a038c027822e847b2bb411bc537046b160c2088588845f3b2477c40f581ea2fe2098c485020503fe33587ce81e303c407f41038892111c2728f54809b024c026801e81f303e43dc8c2281f31ee431f40878bae04c2024c0490972021a024c043009103d607d80f517e903c607c80f081ff30ac08180fe834b15b417882f71b7216040d240b5814e12dc05a8aae845b15ac21d40f3993230d40798c5280170f942ce863b001503c63dc8c2b01e230ea0e0c1110236041a0cbc197038100060008ab683cb0b8416b8e92826f04dc0f281348183029c49040218042030202ec05d0181070e0e180c08457396c06042259f2203020dfc1bf018101f603e80c082930524060404180820302111c7270181088634980c0834b0694060421d87c2030210dc3e9018102e605c80c0831306240604219843a030210bc595018105e60bc80c084271914060420f84d60302101c2030181081613380c08403098c06041fd84a603020fdc201018107e632180c083ef0adc06041ef856203020f6c64b018107ae13b80c083bb192406041d984da03020e9c2af018102b605680c0838f071c06040b7816e03020e7c0a7157507363d5801e826318cc0ad4059826201620e1c131071506fe0988598836304c4156417d826205f20d7c131043506b60988802835704c42cf406f826201ba0d4c131098d069609885d482a704c40a941a1826235a20cbc1310dad063e09884f2831b04c40fe4189826227da0c1c13118d106060988dc882f304c44f94171826206020b7c1310511059e09886bc82bf04c4689415b826216aa00fc131003d000e0608003156d056609884fb0f1a06e46954157975e2eec5af402d805a35ba0a8c0a7109d051e20a80c0827b09bc060413b8b1e0dd209cc5391f9904c6053887682333f2c083407380e61d4a085c3bd1835041e13980c081af107c6df40d584ea0302058ce251a1e06c202cc1cd00b206fc06a40af83f2308a053c0030181023e152857480e734b43a689ab07fe16da033c4650be625a2032c20d192d004e0098e5480430eac7718276803b2fbc5e684b716c9006e28f808e802f35041a9828b19ed004e0b587550fb20622008c34f0cbe019a004cd791f6d000e0108009002227bc0ef8003062e0a3c4d68e95089a0c8c18b8ef100e2244c0a58a451476018c40b838109b6349a001c00313da002400880030566004c4f7807103be005c147836f067e30344e789cb12a2229c0b2814713e2275c4da85b2802f052c1958493016e397c30e81370276010c0fb819718e5004e00b89ac8007002400889ef00e2077c159801305fe1554001801b029601cc00e8ef306de0cfc60680af114e)))) (q (q (ReplayFast.packedGroup 6 0xbac00a800f1afa1adc38282dd03e90076187835c802b146c29e806d05d6003c036851b003a3a0474a858303be046c0ea85370a7235f47808015139a15dc09d86c10d95005628d801d0b0614e46be833f1e023a540ea812b03be2634740853d001e1acc07b806d002a02a416e823f016a01cc61180bb120a05ac03385d281772a6c4828e3700c626f200ac6d91d02146c29e85830a723c046be833f0a6a3a540ea81df131a01b42b687f30bc219c427d8169002a01cc05a40a99d2a049406a86330dea0cfc28d81d50256077c4c68e810a7a059c0e98c2f016a01cc05789a880e701cc033891b08ca2462039cad908ca2a5200ec00f00da121c0978d370a723c042bb8d8102761b2c29a8233093204a422686d90a3615b41b382dd01aa34cc2f084fb02d20c6c00ac00f00da15dc09d86cb063a01b400786b30a3614f400a801d153e2ac44e080a915310076036800f0d66146c29e8015003a2b644dc8a91153a052c2da401d956a052c00e8a93102e26ea00ec2ab15350056060807111de246c48c82c71239003e07b806d0a361854007853d05d6005403985391e02361400e858b1f4615e200ec0730a7200746be8367067e18542ac853701ee003c28d806d0a7a0bac00a86d903b6046c0ea80bb139a02d408a88331235045608a8ad9181a25da08ac97d01fb30340728aa681871e4c21c40bb816a249455a8067981a25dc4ba8067128501ce00e800f0a36102469b401d81ee1854007851b00da14f417580150db215b400e87231e021f1419f85390df6060405b80391a6e160c50a895f03aa049c24381eb0b8618647c0816915562a6c03980b592f602560608c0d156101ce4928563017626e44a180731379007607b8615001e146c036853d05d6005400e813d020e0e6c2e180a7016a0cf43608182803b18542eb80f7001e146c036853d05d6005400e80950735007628d806d001e14f41758260802b091c12685fd0c1207ac09e88690355003e30a80f700da1b6428d856d003a030c07e831b048e17f4304830f035605440b784b11b720b2c0a0800f002a0edc33d877d02290546319862702790456175813c81fb030c00e861502ae030c00e861500da1c1407e851b0a72160c69b87050a82030c00e861501ee01b42b6871906d2058c08a815082c70da42b682eb087a06943ba8f8082af01b47808d571aba0e6c2c881f482a307d41ae85c30c9d04562b681bb03ea3e042e181aa81fb157c6ae839b03e9030e30a806d049a030c29c88071a6d030e6b28d7c816f0c7401c401d8c2a03dc03686070c26060c6b2806d0c2a181c2fd80f703560254309851b1a3a0bac09e8107016a029c00e82d311aa2aec4e182a919210256699867b013a35e200ec06d0c2a03dc0c086130c0e060c1b482c10bf606ac617851b1a3a0bac2b68869027a02d401a801d060a0b4c6dc815b0c6202542a5857f1576011c61980b7154611b466a833719bd02de4658211115d01b605f806d060a0c5c46a86d9093a346c5dc8eae816b2d8411d861480db02d403e89450db202dc0368039014e25f40648aab0a5a2a8a036c0b7016a01b44a2831d018503de053887281870c5c4be8ab515562a6c492814b0c7902de05a806d00fa229c3838925156a2a6c3a88aa2816b03bc3128df31c3e2c7435985391afa0da405181e11aee24945358d8d1569028e18e80be80db01f436c855905b2257c2e08151035101ae0538aa2809b1734753404791aa0a9c55d401d808e00742e782dd1d4d011e00e803d00d60f3c33982db05a6055c0268047016a2eaa023c4ad003a2d4c035803d0b9e029c33982db05a603dc02680b704620f3c2f481f1008e01b403e860d03422af455f8001156e044c293406d848e029c0614047808e1a0c2fc8aba809b007407b8ba7079e055c2568b5303e212c429a87430386101c2ee804d0e362cc41428b3a80d700742568b5301fa0f440ab806b03da1aaa035c01d095a2d4c07e83d102ae058c05381f1157601b40358bb3179e1c6c3458b3904622f6a035c4ad003a2d4c122803d07a2029c55d81150d3a055c0f88543096605e411882010146007c0358d1d0f7505e60bc86890d1a2f420bccbb10d0e2eda0abc4ad16a614fc275853509c208241028428822b12b427584e116e62dd4346868716d608245bb406d8966066403681bf0d6903f600e85cf014e12b45a9853f09d613bc29a84e10caa0f7c115848f091603f45a58115032a067a08ac1e9044503f600e84ad16a613ac27083df091e106c32a823f17c22fa45de8b2716821a2407e88e081ef089c1008742818703dc3f640b5844e02d200ec0bf05b6007205ac337174d013619b8baa803b02fc16e80c3009a02d400e80bf05a62e9c19b8bc08187081405a404d809a055c08a404d816a00745d38035017e07c406180a703f609f40268b4e81ef235415489c2809b12cc1b5804d163e05e45cb40c3816a00745d38035017e07c405381fb022a12dc06180f706d61baa07bc4b31626235407b8b45009a2d6c0bcc2291385030e25984eb09c205e41ec81270441007600e80c282f301ac0bc4115814e12b455a40b5814e12b405a8ab50e362cac25b8b36816b2d8c0d38b3e803b04542e3853f0a6a007421584ad096204542e281e7045e122c1fd84ad16e22dec05a8b58822b007416d811483cf08bc24780a70916) (q (ReplayFast.packedGroup 6 0x14641d6807507b200f401b838d072639c429b8f131aaa241c056402d805a00fa024c47901de02a40248e5080e734740544063804237cc29c8d7680c318844fd4039814e00844be80a70042018459e814d027e01f400280a900e20074550883714ce1b940658303007101860538945004202a4031807303c2085c55580a7027e01f438a8005010a2acc56c883711d229a4030830d01390216053813f00fa027c551407381520fcc053807d00e22a8c053814d00e6052c4924073889e07dc0054071814e25145554063814e251401080a900e20fcc10b8aab014e01f40028063019e2a82031c0a71652139c24e85890a721c74329814d000a018c51b814b124501c6053802112fa029c09f894500fa02a40388a9d154e02ac1c084b5194a302c61b4071814e04fc03e8715000a02a40388ab3013e2a82038c0a9074e04fc03e8715004220dc674807311d2169c366809f00ae05a40a2808500e101ce053813f128a01f4054807314ce38043728830813f02ac31083810f0e2e82031c0a7019d00ee0fd8a2c8043029c0008005157a02a40108abb0bde28b401d89250a3a05cc0e8820714d60c6404e861d023a1f8a01dc0a70002001455e8021157602a401d8aa308ca018c53580b511aa1d4402f8ab50ab20f1c39b80470f15018e05380a900422aec01d8aa30002001455e8b9d0fb61f943c787471f3623540b2867d155500ee0008bc9014e06140008005157a02a40108abb145a235402f84731e7a29ac1628c2306020232010c0a70002251403e80a915462aac01083a7089e2ad4373803b124a052c3a88d2700162354031809e8077029c000807d154602a401086e703a200ec6524021814e25145558005157a21cc2ac8b870042368c46a8a6b0996249205ac5a9000102c60fb86a6815b074c0f540a9814e2a6a050c3730b6d019e05385110ab2360459e81e10cda04cc033409f857a027605389c280cf14442ac8e811b02019c09781c68003029c0004099814e0c9a04ac0a705d1021628e819e80e72a744688977152233a448d406d8dfa0232033c583024e161a02ec05d184633ac1e08cee80bb017460c83c319d901761df810a809b096c33d8f928097086417e401d88aa0072013c353016100860bf835b0dca063467e8a430b221eb200ec55701561b3431081450f0e1b8200dc02f011a021424b8519102100561a88abe801f125c7234005814e03dc00a800500da0b040138f010036003c337867102ce28b200dc06d0a36005400282c1004e3c042bb813b1afa003c36c856d0096066c00e8585004206ec00d85350ab6156403384fb0fe61b2c3ae8d3303f60e8c06a401d803a0b02025cd8106361b2a013c31b0071008628d800f00da1b642b68d7d1e0206ec0db813b09361fba00dc01503c2001403682c1001e03dc2b6861306361adc01c805d036e3c0409d857709d21b2c00d855902bd00160078021004e14e47808095004e14e47808021001e01340258a4d043a001433d404b8a361b64007804d0976009c2ac80210a723c040808d7d0a6a029c00a806d0ada01cc0838d33009622fc071857f0d5d025e55d897d14d62a8c10f88d48097110404e804a80e7009c2ac804d0a723c046be855b014e005403680350cb602f404985d904720c94039815d051901ce46a82a71455013601080270a7201cc78040278042009c0398021004e04f40f580971e021c1412d4027801e0b74201800f0a361b6416e80270b0634dc0538015009a08b40c9805c809b146c00782dd004201b400a8027009a027c08385cd0ada15dc36580390131027e16e80a110261ada026c00f05ba17340138d370042029c00a80f700da15b402681070c6615dc33b86cb08021784192819700bb1adc0dd81e0809b003c16e851b0b0634dc00a856d16c2106419286b70072152c0db81e0804f003c01382dd0099009e3e280730043009c010851b00da035c17540278a3601b43be82ea8043008428d80670b0601b42b6805d03b20bac20b8027016e027a013c51b00da003c010805d05d6347437a80a7002a009c28d80670b0601b4007802100ba076417584171a3a1bd418d801500da02a42af8e770cf6003412840a99026100a013c56d011a02a425180ed004d02a64e088ef136e22bc41189ba813f027c780405d80ba019e03685390c023c0202ec00f05ba0804010851b014e00540368d370b06017435d83ab05d6100468e841b082e0c9407381e11a6e03dc36c851b0ada056401c843f0eba3bf202ec51b001e0b7436c88c701ee01b417585c50426166c33b81aa80431f1428d800f01ee005436c88c70a6a34dc20380a700da0bac28d85350b06347475384e905be0c7409680d10aa5005600a80a700b9005628d806d0a7a0bac00a800f0ada156474086c304fe09940338487007203ec0838f01004218cc1f5405d8a3601b429e82eb002a003c02e81d502ca34dc29c8f010aee04ec365809585ba01ce0a881f480cf146c69b81270b05017628d806d0a7a0bac00a800f01ee019c0398cc5090e160c29b85390a762de478086710cde059c0b0835d03ea0b5c02e8107006a02b400f8171028501760fa82271f9604d4122805c80e7019c416806700e61b0401c407392fa019c19f851b0a7a003c359809500e62b6425e891a812b01b404a407380ce0cfc36c80fd0a15019e28d806d0a7a) (ReplayFast.packedGroup 6 0x4e422a81d11cbe01ac09f80ab02e60c6428c830305b6006c08e8225042200ec24b8c38804700040e8817300d603dc034863700f200d4484801b017e00040e881730632027428c802301562cb45ae8211186100d60ba81cc805f0fcc05f813f005e000c235854d09fa1ecc0c38d41020a379c018c303003500be1f980ab017e00bc04e83190ffe0412017c02f000e04e41518060805f14940e7402b974e0cd45e14029809a07f477c400d8ab209fc0334009804e085a003c007001a00a4004813f03ee07ac08f85bf02ca0142004c02b015203bc014800d000e121403e800901aa013c37e802e801314641d683b1001100be01580a901de00a4006800700fa00bc1e68fb703d600c434c8a6c8063001c006807d00522ea401580a90a320eb424283d70d1e172c018402f805602a40778029001a001c03e807b006900ae1dc80ef00520034003848500fa00bc01b802b01aa1bf4027403780ee00d60f78148805f0ee407789d3011a07bc0f54029806e00bc006848500fa00d41da80830d3207dc0f7813f013a00a404880ae810700bc003800d0cce07d201ac02f090a00d44a280fe806f00bc5d4800d000e121403e83ad0a322e644ea8269006e07aa017c035005e02a42408ef91c3100be01a802f17521214041804f014e0fcc09f807d011301ac3a88104805f14dc5da848501062ea4003807d0d421a9c6d2802e8107001c24280b0806b1214740800d000e0354242807d006a3c3401b83ad01b900d65cc800d000e04f4242807d03ee00be0f78082801b01f404980a9090a00bc09f800d006a07bc04e8ef700d500d6017813f001a00d4242800701c61fc4083402f890a003401a800703ee1ff4083400d801a14dc2428089088a0ed40174089808600be0178093000e1214059808b029a0222059c24904821aaa049c03500fa00342ac8b530a6e001c24283ad0a323b0c5da83d70d32046201ac07d001a15645a98537006a3b0c4848b98806b00d40b28093022216fc0284093806a07dc242800d0a6e111c22284f709ca199c0594035801a01f401a8537090a02f41028093088e111433384e509ee121400685370167240c29c853503e2001c2b486ab0b86056c05f818b03f61f02053c1d1179500560538014812f029c04b4047814e011a048c0a70191020e05380f480db029c09b405d814e1b9a028c0a70f41010605387a88047029c011403b814e0b0200dc0a714d5003603e800d1be612140fb81ef027e02cc05485830a3a006a006c00d090a001c355400d890a3abc03e8df3001a01041fb803b027e014412482430122038a028c5c30c361f442ed84488077029c0068df30b86121475781c90076186a020c4851d5a1112006c485000e003434c85890082044408c4041890a00342c1851d0b1201f434c8007014e078406f8fcb0122041a006c00d1be6121475780bf0a52170c48181fb0c350036020800d1be612140038107048616242c1851d01f2029c09f80a9090a01f404e8ef715450106006807d006a0e5a006c485000e1a9c08d8588800f029c516805d001a1a542428a6d1d0201b4081869f000e091c69e80a900fa0764088801b027d001e00685bd090a001c29b89030d2a29b430d8041088613d4036857d0a7214d434f8569060a014404e80a710e607e40c4818b01050176003800d0d2a121429b890314da16f405f8319063a186a020c00d049e12140068695020601f4484806d022e14dc22183b514da1a7c044808d005e1bf402781d8800f029c0068695090a160c272844307ee151c2a284e11d5e01b408185bd0d3e15a4062804101b604440a381d9145a07ec1018007003d0106242800d0b061a5428e8a6d1d0204fc054807d0037029c020400d928a121403e800d143602a47408bc500360a8434b810300da046c0cd813f00ba029c74081130dfa2a8c55a8399124901b62c5858909ca101200dc00d090a1aa403680bb0a6e02d400d894d05ea3a3a05ac0a7017614e400680b500da1214354866b0c4e01f474089450b9219440ad836106be28b40b282c90406079409f81b101c502ee053806d128a0d8405d84850b1201b40068165037a04fc10780e281770034036801b014e251417a835e816b07cc0f8801a80db029c03e800d143612147408bc5015201744a28113014e121474080a900fa1bf40b2813f00832a8c49287511569001e0538b4b000e082c76e82d302f627a4020401b8946094404e400d801a0774036400d890a01f405d81dd1d021a3c00d80b5001a02340f786a90cf6076205ac4850169006e0ee807d090a3a0434784af017600bc00d851d0b060304021808903f602fa060c0a70a6e00bc22283b50076022200dc0a70076006a05dc4851d0205940a68057128a029c1f9897d014e02dc4928353002502de0538abe80db1214036810f023e162c079858880db121403680b5833213c2036c4851d0201f434789d280631214740807d0d5600c42e8868f00da035409081ef005501b624281f7009e07bc0364031890a3a0403e8eb3006209ec69280430495026628f860d013102b6372817f1cc501260548473009100f601e8d24810b1c4438784cf1f0902062ad827e804f034c013819d050614bc3ab84d9018501d6243855b07de35346df84e5088a031c0888ea9084a17fc3a9403f814e01fc040832e807b00f408b8bac807b))) (q (ReplayFast.packedGroup 6 0x410b8005016e3aac082800b003605dc01186dd099e13f4141801f07e5002e003800c8013001c00082170006154400280b706e201541f88353163225c4054813900d61ecc3ad84330ff6194c0424007800e073c005806b001e04e40048215027d00260038005001e073c09c8679001601ac22980b70cba002424c8ca7004e075410b400f801229b4004847f0016001c011851b000a03dc00c800f1af2347c29b853f0a8e0fd40c78675129217ec6b380450e66054c05f400f800a001c3638019001211fc1d6800b00d6073c011851b0ad202dc07b800f0e66286c256855903fe00b408b8043027e026c18f818f042e037c0d7400f818e001c0058907001211fc1d681cf0ad2008c00280b70c2617ec043809d12ba004400d800f138a07fc29a83f30c2e05fc0bb8217020a0d4c009400f801601ac00381cf0046001405b800f042e0c7c0e0813e801f1b7428d8569037a06e4182804a80173474004c0090272002c0b282170046001405b8025004202fa005c00b000a02dc0038e41039d002e00381cf027e0a9c00280b70cbe02a423980090272008c39a87cd011e1a4404e863b0016043402f83250209002e05280ab0b4a01aa004c0a9000e073c0118005016e002409f82bf089617cc3c9809d0fee2584187801a8013001c0e78005016e00240f1806a8013001c0e78005016e197401182870011001e0118005016e001c03e8139008201ac00a80a9001604fc00e800f042d002e03e806b0152113c24e81f71d0200ac1f981a70015007600e809f07e5005600381390046001424b8e8107e600a410b80a3020a303470180150d660c3c18280988053125c74083f31de601f40358d1b03a204fc08280ab08aa052c62280331905003e03e806b1a3604fc22a80ab019a2ae43c887970ee61cf44cd837f001e02a402e85591b462944082400f85da003a011c005016e03c43688023000600a40e78007027200bc1418216805f001405b80f10da2008c0018029039e001c09c802f0062041403e806b03aa2e1c1f9814b164602a478b8035067e0d3c299801a806b001405b8023000600a40e7807d00d600bc5c383f3000e184409c403183ee127403e806b07ca001c28e81db1796014429d81c510aa025419f80c71be20e941d380a900fe00f4479402f827e008c00180050052073c03e806b000e04e422a80ab008202dc017837f006a2e82017c005016e008c0018029039e001c09c807d00d604fc01784550526051470480310e9500be09f80370046000c0028029039e01f403580070272010405b80f10da20fcc253802f0152125c01c8105029638243a586ff0c9900e6053853b038a0cfc39740378046000c0028029039e01f403580ab000e04e407880b7042e1884474801d0e961e1c02b83f31356266c2538501020a0dfc02e80bf0a3a125c18183d900360e9407540358f0e00c63c78ab8805f008c0018029039e01f40358007027202ac27f80890dde17da015c06b1d0201741e94029805204fc00280b701e21b4401580e9042d00ae00280b70cfe00a4023813f0046000c078802b027200bc035846d015600c405485190ebd00c6236865f032218bc19f87d309a61cec4128104805f04fc21a8d1d00920412015cb1b078a01cc0354029800a19fc011800301e202dc32f8029042e07540b28d2880531b440d68de50209008e00280b71c1a03c200fca4b0271001605f80050002085c001801f1ec6041200fc01f00610086182801a803f0014006c001042e000c1a68de71b9a350408287b30f62028c07840058046008410b801f027e001407880bf0052075c0064029804600a40358021042e0014078801f027e017401581ad020900ae05083f28053008c0108217003e04fc488810502d600e40e780a9017e00341f980750e5204e2011c01f027e0204011801f027e126428c800501e202fc07b806b005207540b285a902fa2f4c09c801b020a0fcc2b184530cc21b4c0b6850f094e00fc026804f06fe0e942db8fab1a5a17a43ee894a805301ac00280f1003e04fc10b81ad020a00a401140139caa1d4c6968013173e16da014c0bf001a3e8c01b80e50271008e00f813f093203dc0e781f7029a3bd458e8105042e0fcc606833f0436063200fc01f042e008c014802b039e00bc779402b842a1184330806b165e156c24587350f9a042476b81228053008c00f821700e2073c2928d1d00d5008e00f8217015200e40e781b3020a14941fc806b07c604e200fc0230036018c0e7817f06b6008401a806b058a007c1d78d23039604e40d18461019a19ec630833518b1007e010803500d6008c00d851901b20b142ad80f7017e018c0e7817f0dca0d6c077856d005206d400f813908c2198401587ef19e60cd466d401f8dca0d6c0148519015a10cc06f80e1096612c4337806f003e00ec05c40358046006c03181cf0dca0d6c010851908da085409c80ad08fe14fc01580291a3d008e01082e500b210d401a802280b304140b680211a3a01ac02c847d07e501660108d1d00d6156458e8ba5039e085409c404f8ac61b7c26f404d87b60f642f483a50ef100f672f81ff171d00de13f84991a3a1464003803c805f3474035821701de04c4017813900e20eb45d2853507aa025a017c0ef003a00ba01ac585017e074418c809d1cbe01ac0aa814f01ee01640d8813f1962) (q (ReplayFast.packedGroup 2 0x414291800b00361b740bb800d015214140328e75039e1ecc0fb8d41002e16b467b8653012a031c14a856b09121ef423d84eb00d6118c14c8cd500a601b412c86a6801b001c0018001042e001405b8eab020a002c00d817700461b741a9800d1cea1ecc6a0820d0b5a33dc0e78095018e016a006c0070006) (ReplayFast.packedGroup 0 0x280b70046001c0018001042e002409f8eab06a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22638 : (runProg 6 (evenMask 217) (s22638,get4 s22638 0) p22638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h87 h92 h93 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u22 := (R u30 (R u29 (R u14 Z1527 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22638 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3984,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R (R (R Z5486 u22 22) u62 62) u126 126),Z920,Z920⟩,⟨Z1953,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1953,Z1953⟩,Z2665⟩,⟨⟨Z186,Z4620,Z186,Z186⟩,⟨(R u23 Z1153 23),Z5697,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2081,Z7278,Z2081,Z2081⟩,Z2841⟩,⟨⟨Z369,(R (R (R Z4964 u22 22) u62 62) u126 126),Z369,Z369⟩,⟨(R u92 Z1441 92),(R (R Z5862 u62 62) u126 126),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u43 Z2245 43),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u107 Z558 107),Z5281,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1742,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1742,Z1742⟩,Z2479,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4204 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R (R Z5608 u26 26) u32 32),Z989,Z989⟩,⟨Z1988,Z6869,Z1988,Z1988⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z239 65),(R Z4741 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z5765 u32 32),Z1201,Z1201⟩,⟨Z2099,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2099,Z2099⟩,(R Z2887 u128 128)⟩,⟨⟨Z391,(R Z5017 u32 32),Z391,Z391⟩,⟨(R u92 Z1457 92),Z6012,(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u107 Z2277 107),(R Z3261 u128 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z5308 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,Z6424,Z1781,Z1781⟩,(R u113 Z2515 113),Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4318 u22 22) u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,(R Z5628 u26 26),Z1027,Z1027⟩,⟨Z2041,(R (R Z7015 u64 64) u128 128),Z2041,Z2041⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨(R Z297 u78 78),(R Z4830 u26 26),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1252 u87 87),(R (R Z5794 u62 62) u126 126),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2202,Z7501,Z2202,Z2202⟩,Z2987⟩,⟨⟨(R u65 Z446 65),(R (R Z5056 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z6098 u64 64) u128 128),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R u109 Z2323 109),Z3433⟩,⟨⟨Z767,(R Z5378 u32 32),Z767,Z767⟩,⟨Z1853,Z6526,Z1853,Z1853⟩,(R u113 Z2551 113),Z3765⟩⟩,⟨⟨⟨Z160,(R (R (R Z4462 u26 26) u62 62) u126 126),Z160,Z160⟩,⟨Z1127,(R (R (R Z5650 u26 26) u62 62) u126 126),Z1127,Z1127⟩,⟨Z2059,Z7146,Z2059,Z2059⟩,(R u23 Z2797 23)⟩,⟨⟨Z344,(R (R Z4899 u62 62) u126 126),Z344,Z344⟩,⟨Z1353,Z5839,Z1353,Z1353⟩,⟨(R u107 Z2226 107),Z7664,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z508 u78 78),(R Z5240 u26 26),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6220,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3512⟩,⟨⟨(R Z824 u78 78),Z5407,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1889,(R (R Z6686 u64 64) u128 128),Z1889,Z1889⟩,(R u113 Z2613 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4042 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R (R (R Z5501 u22 22) u62 62) u126 126),Z932,Z932⟩,⟨Z1962,(R (R Z6792 u64 64) u128 128),Z1962,Z1962⟩,Z2669⟩,⟨⟨Z190,Z4652,Z190,Z190⟩,⟨(R u23 Z1157 23),(R (R Z5703 u62 62) u126 126),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2085,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2085,Z2085⟩,Z2853⟩,⟨⟨(R Z377 u16 16),(R Z4983 u26 26),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1445 92),(R (R Z5869 u62 62) u126 126),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u43 Z2249 43),Z3211⟩,⟨⟨(R Z587 u16 16),(R (R Z5290 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1768,Z6332,Z1768,Z1768⟩,(R Z2485 u128 128),Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z995,(R (R Z5612 u26 26) u32 32),Z995,Z995⟩,⟨Z1993,Z6889,Z1993,Z1993⟩,(R u113 Z2712 113)⟩,⟨⟨(R u14 Z258 14),(R Z4771 u26 26),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1220,(R Z5769 u32 32),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2891 u128 128)⟩,⟨⟨Z395,(R (R Z5027 u62 62) u126 126),Z395,Z395⟩,⟨(R u92 Z1461 92),Z6032,(R u92 Z1461 92),(R u92 Z1461 92)⟩,(R u45 Z2303 45),Z3325⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5342 u26 26) u32 32),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z6448 u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2519 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4364 u22 22) u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R Z5632 u26 26),Z1031,Z1031⟩,⟨Z2047,Z7041,Z2047,Z2047⟩,Z2773⟩,⟨⟨(R u23 Z308 23),(R (R (R Z4836 u26 26) u62 62) u126 126),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1284,Z5804,Z1284,Z1284⟩,⟨Z2206,(R (R Z7511 u64 64) u128 128),Z2206,Z2206⟩,(R Z2995 u126 126)⟩,⟨⟨(R u14 Z470 14),Z5201,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6116,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,(R u109 Z2327 109),Z3439⟩,⟨⟨Z775,Z5385,Z775,Z775⟩,⟨Z1862,(R (R Z6628 u64 64) u128 128),Z1862,Z1862⟩,(R u113 Z2555 113),Z3813⟩⟩,⟨⟨⟨Z173,(R Z4467 u26 26),Z173,Z173⟩,⟨Z1134,(R Z5666 u32 32),Z1134,Z1134⟩,⟨Z2063,(R Z7174 u16 16),Z2063,Z2063⟩,Z2818⟩,⟨⟨(R Z350 u87 87),(R Z4924 u26 26),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1382 u28 28),(R (R Z5848 u62 62) u126 126),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2230 107),(R (R Z7722 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3052⟩,⟨⟨Z512,(R Z5244 u26 26),Z512,Z512⟩,⟨(R u92 Z1657 92),(R Z6244 u16 16),(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3547⟩,⟨⟨(R Z829 u78 78),Z5411,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1899 45),(R (R Z6698 u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2628,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z941 23),(R (R Z5588 u26 26) u32 32),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1967,(R (R Z6805 u64 64) u128 128),Z1967,Z1967⟩,Z2673⟩,⟨⟨Z194,Z4692,Z194,Z194⟩,⟨(R u23 Z1162 23),(R Z5753 u32 32),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2089,(R Z7320 u16 16),Z2089,Z2089⟩,(R Z2864 u64 64)⟩,⟨⟨Z381,(R Z4988 u26 26),Z381,Z381⟩,⟨(R u92 Z1449 92),Z5956,(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R u107 Z2269 107),(R Z3236 u64 64)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5298,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1772,Z6356,Z1772,Z1772⟩,(R u113 Z2507 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4252,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,(R Z5617 u26 26),Z1002,Z1002⟩,⟨Z2017,(R Z6918 u16 16),Z2017,Z2017⟩,(R u113 Z2719 113)⟩,⟨⟨Z283,Z4793,Z283,Z283⟩,⟨Z1240,(R Z5775 u32 32),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7405,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2942⟩,⟨⟨Z400,Z5043,Z400,Z400⟩,⟨(R u92 Z1465 92),Z6046,(R u92 Z1465 92),(R u92 Z1465 92)⟩,(R u45 (R Z2312 u13 13) 45),Z3351⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5358,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u107 Z1819 107),Z6470,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2524 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4436 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R Z5637 u26 26),Z1038,Z1038⟩,⟨Z2051,(R Z7056 u16 16),Z2051,Z2051⟩,(R Z2785 u126 126)⟩,⟨⟨Z318,(R Z4860 u32 32),Z318,Z318⟩,⟨(R Z1306 u93 93),(R (R Z5814 u62 62) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2214 43),(R (R Z7560 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z489,(R (R Z5206 u62 62) u126 126),Z489,Z489⟩,⟨Z1591,Z6148,Z1591,Z1591⟩,(R u45 (R u14 Z2333 14) 45),Z3460⟩,⟨⟨Z810,Z5396,Z810,Z810⟩,⟨Z1876,Z6658,Z1876,Z1876⟩,Z2574,Z3830⟩⟩,⟨⟨⟨Z178,(R (R (R Z4581 u32 32) u62 62) u126 126),Z178,Z178⟩,⟨Z1144,(R (R Z5678 u62 62) u126 126),Z1144,Z1144⟩,⟨Z2067,(R Z7181 u16 16),Z2067,Z2067⟩,Z2830⟩,⟨⟨Z354,Z4943,Z354,Z354⟩,⟨(R u92 Z1387 92),Z5854,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2235 107),(R (R Z7811 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u107 Z542 107),Z5255,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1678,(R Z6266 u16 16),Z1678,Z1678⟩,Z2435,Z3578⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5417 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),Z6713,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2646,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4114 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z984 u87 87),(R Z5594 u26 26),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1973,Z6856,Z1973,Z1973⟩,Z2677⟩,⟨⟨(R u65 Z227 65),(R (R Z4722 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1167 23),(R Z5757 u32 32),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2093,(R Z7337 u16 16),Z2093,Z2093⟩,Z2873⟩,⟨⟨Z385,(R Z5012 u32 32),Z385,Z385⟩,⟨(R u92 Z1453 92),Z5980,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u107 Z2273 107),Z3252⟩,⟨⟨(R u92 Z608 92),Z5302,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1777,Z6384,Z1777,Z1777⟩,(R u113 Z2511 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4305 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1017 92),(R Z5622 u26 26),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2022,Z6953,Z2022,Z2022⟩,Z2731⟩,⟨⟨Z292,(R (R Z4800 u22 22) u26 26),Z292,Z292⟩,⟨Z1244,(R Z5782 u32 32),Z1244,Z1244⟩,⟨Z2176,(R (R Z7433 u64 64) u128 128),Z2176,Z2176⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z404,Z5048,Z404,Z404⟩,⟨(R u30 (R u29 Z1473 29) 30),Z6082,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,(R u109 Z2316 109),Z3395⟩,⟨⟨Z755,(R Z5374 u32 32),Z755,Z755⟩,⟨Z1837,Z6484,Z1837,Z1837⟩,(R u49 Z2531 49),Z3761⟩⟩,⟨⟨⟨Z146,(R Z4452 u26 26),Z146,Z146⟩,⟨(R Z1093 u93 93),(R (R (R Z5641 u26 26) u62 62) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2055,Z7101,Z2055,Z2055⟩,Z2793⟩,⟨⟨Z331,(R (R Z4874 u62 62) u126 126),Z331,Z331⟩,⟨Z1343,(R (R Z5826 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u43 Z2222 43),(R (R Z7611 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z501,(R Z5235 u26 26),Z501,Z501⟩,⟨Z1608,(R Z6170 u16 16),Z1608,Z1608⟩,(R u109 Z2356 109),Z3465⟩,⟨⟨Z820,Z5402,Z820,Z820⟩,⟨Z1885,(R (R Z6669 u64 64) u128 128),Z1885,Z1885⟩,(R u113 Z2603 113),Z3854⟩⟩,⟨⟨⟨Z182,Z4592,Z182,Z182⟩,⟨(R u23 Z1149 23),(R (R Z5691 u62 62) u126 126),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2077,Z7215,Z2077,Z2077⟩,(R Z2837 u87 87)⟩,⟨⟨Z360,(R Z4954 u22 22),Z360,Z360⟩,⟨(R u92 Z1394 92),(R (R Z5858 u62 62) u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2240 107),(R (R Z7829 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z551 107),(R Z5271 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6284 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z2459 u16 16) u64 64),Z3642⟩,⟨⟨Z883,(R Z5448 u22 22),Z883,Z883⟩,⟨Z1939,Z6736,Z1939,Z1939⟩,Z2660,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R (R Z5492 u22 22) u62 62) u126 126),Z926,Z926⟩,⟨Z1955,Z6779,Z1955,Z1955⟩,Z2666⟩,⟨⟨Z187,Z4632,Z187,Z187⟩,⟨(R u23 Z1154 23),Z5699,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2082,(R (R Z7282 u64 64) u128 128),Z2082,Z2082⟩,Z2844⟩,⟨⟨Z372,(R Z4979 u26 26),Z372,Z372⟩,⟨(R u92 Z1442 92),(R (R Z5864 u62 62) u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u43 Z2246 43),(R u109 Z3143 109)⟩,⟨⟨Z559,Z5282,Z559,Z559⟩,⟨Z1743,Z6296,Z1743,Z1743⟩,(R Z2482 u128 128),Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4206,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,(R (R Z5609 u26 26) u32 32),Z990,Z990⟩,⟨Z1990,(R (R Z6873 u64 64) u128 128),Z1990,Z1990⟩,(R u49 Z2687 49)⟩,⟨⟨Z244,Z4745,Z244,Z244⟩,⟨(R u23 Z1207 23),(R (R (R Z5766 u32 32) u62 62) u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2100,(R Z7377 u16 16),Z2100,Z2100⟩,(R Z2888 u128 128)⟩,⟨⟨Z392,(R Z5018 u32 32),Z392,Z392⟩,⟨(R u92 Z1458 92),Z6016,(R u92 Z1458 92),(R u92 Z1458 92)⟩,(R u107 Z2278 107),(R Z3262 u128 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z5310 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1782,Z6440,Z1782,Z1782⟩,(R u113 Z2516 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4361 u22 22) u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,(R Z5629 u26 26),Z1028,Z1028⟩,⟨Z2043,(R (R Z7021 u64 64) u128 128),Z2043,Z2043⟩,Z2764⟩,⟨⟨(R Z298 u78 78),(R Z4831 u26 26),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,Z5799,Z1254,Z1254⟩,⟨Z2203,Z7504,Z2203,Z2203⟩,Z2988⟩,⟨⟨Z455,(R Z5198 u32 32),Z455,Z455⟩,⟨(R u29 Z1584 29),(R (R Z6100 u64 64) u128 128),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u109 Z2324 109),Z3434⟩,⟨⟨Z772,(R (R (R Z5380 u32 32) u62 62) u126 126),Z772,Z772⟩,⟨Z1856,Z6606,Z1856,Z1856⟩,(R u113 Z2552 113),Z3773⟩⟩,⟨⟨⟨Z161,(R (R (R Z4464 u26 26) u62 62) u126 126),Z161,Z161⟩,⟨Z1128,(R Z5651 u26 26),Z1128,Z1128⟩,⟨Z2060,(R (R Z7151 u64 64) u128 128),Z2060,Z2060⟩,(R u23 Z2807 23)⟩,⟨⟨(R Z347 u87 87),(R (R Z4901 u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1358 u94 94),(R (R Z5841 u62 62) u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2227 107),(R (R Z7666 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z509,(R Z5241 u26 26),Z509,Z509⟩,⟨(R Z1623 u87 87),Z6226,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3536⟩,⟨⟨(R Z825 u78 78),Z5408,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1890,Z6690,Z1890,Z1890⟩,(R u113 Z2614 113),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4044 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R (R (R Z5504 u22 22) u62 62) u126 126),Z933,Z933⟩,⟨Z1964,Z6794,Z1964,Z1964⟩,Z2670⟩,⟨⟨Z191,(R (R Z4668 u62 62) u126 126),Z191,Z191⟩,⟨(R u23 Z1158 23),(R (R Z5705 u62 62) u126 126),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2086,(R Z7308 u16 16),Z2086,Z2086⟩,Z2856⟩,⟨⟨(R Z378 u16 16),(R Z4984 u26 26),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1446 92),(R (R Z5871 u62 62) u126 126),(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u43 Z2250 43),(R Z3232 u64 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5294,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1769,Z6340,Z1769,Z1769⟩,(R Z2486 u128 128),Z3674⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z996,(R (R Z5613 u26 26) u32 32),Z996,Z996⟩,⟨Z1994,Z6895,Z1994,Z1994⟩,(R u113 Z2713 113)⟩,⟨⟨(R u14 Z262 14),Z4781,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1227 u22 22) u32 32),(R (R (R Z5772 u32 32) u62 62) u126 126),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2892 u128 128)⟩,⟨⟨Z396,(R (R Z5034 u62 62) u126 126),Z396,Z396⟩,⟨(R u92 Z1462 92),Z6034,(R u92 Z1462 92),(R u92 Z1462 92)⟩,(R u45 Z2306 45),Z3327⟩,⟨⟨Z724,(R Z5349 u26 26),Z724,Z724⟩,⟨Z1807,Z6450,Z1807,Z1807⟩,(R u113 Z2521 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4422 u26 26),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1032 92),(R Z5634 u26 26),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2048,(R (R Z7052 u64 64) u128 128),Z2048,Z2048⟩,Z2776⟩,⟨⟨Z309,(R Z4839 u32 32),Z309,Z309⟩,⟨(R Z1301 u93 93),(R (R Z5805 u62 62) u126 126),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2210 43),(R (R Z7521 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u14 Z472 14),Z5203,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1588 29),Z6120,(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u109 Z2328 109),Z3451⟩,⟨⟨Z776,(R (R Z5388 u62 62) u126 126),Z776,Z776⟩,⟨Z1863,Z6640,Z1863,Z1863⟩,(R u113 Z2556 113),Z3816⟩⟩,⟨⟨⟨Z174,Z4496,Z174,Z174⟩,⟨Z1140,(R (R (R Z5670 u32 32) u62 62) u126 126),Z1140,Z1140⟩,⟨Z2064,(R Z7176 u16 16),Z2064,Z2064⟩,Z2819⟩,⟨⟨(R Z351 u87 87),(R Z4927 u32 32),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1383 u28 28),(R (R Z5850 u62 62) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2232 107),Z7797,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5245 u26 26) u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1659,(R Z6246 u16 16),Z1659,Z1659⟩,(R u109 (R u107 Z2419 107) 109),Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5413 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1904 45),(R (R Z6700 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2633,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z954 23),(R Z5589 u26 26),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1968,Z6821,Z1968,Z1968⟩,Z2674⟩,⟨⟨(R u65 Z221 65),(R (R Z4704 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1163 23),(R Z5754 u32 32),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2090,(R Z7324 u16 16),Z2090,Z2090⟩,(R Z2865 u64 64)⟩,⟨⟨Z382,(R (R (R Z4989 u26 26) u62 62) u126 126),Z382,Z382⟩,⟨(R u92 Z1450 92),Z5962,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u107 Z2270 107),Z3237⟩,⟨⟨(R u92 Z597 92),Z5299,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1773,Z6360,Z1773,Z1773⟩,(R u113 Z2508 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4262 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R Z5618 u26 26),Z1005,Z1005⟩,⟨Z2018,(R Z6920 u16 16),Z2018,Z2018⟩,(R u113 Z2720 113)⟩,⟨⟨Z285,Z4794,Z285,Z285⟩,⟨Z1241,(R Z5776 u32 32),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7406,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨Z401,Z5044,Z401,Z401⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6048,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,(R u109 Z2313 109),Z3352⟩,⟨⟨(R Z749 u16 16),(R (R Z5361 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1827 107),Z6474,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2526 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4438 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1078,(R Z5638 u26 26),Z1078,Z1078⟩,⟨Z2052,(R Z7062 u16 16),Z2052,Z2052⟩,Z2787⟩,⟨⟨(R u23 Z320 23),(R Z4864 u32 32),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u92 Z1335 92),Z5815,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2216 43),Z7570,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z495,Z5207,Z495,Z495⟩,⟨(R u23 Z1592 23),Z6160,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u45 Z2334 45),Z3462⟩,⟨⟨Z811,Z5398,Z811,Z811⟩,⟨Z1879,Z6660,Z1879,Z1879⟩,(R u49 Z2576 49),Z3831⟩⟩,⟨⟨⟨Z179,(R (R (R Z4582 u32 32) u62 62) u126 126),Z179,Z179⟩,⟨(R Z1145 u94 94),Z5684,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2068,(R Z7183 u16 16),Z2068,Z2068⟩,Z2834⟩,⟨⟨Z356,Z4946,Z356,Z356⟩,⟨(R u92 Z1389 92),(R (R Z5855 u62 62) u126 126),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2236 107),(R (R Z7816 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z5256 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6270 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2456 u64 64),Z3613⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5431 u22 22) u26 26),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1925 109),(R Z6715 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2647,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4116 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z985 u87 87),(R Z5595 u26 26),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1981,Z6858,Z1981,Z1981⟩,Z2678⟩,⟨⟨(R u65 Z231 65),(R (R Z4724 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1168 23),(R (R (R Z5759 u32 32) u62 62) u126 126),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2094,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2094,Z2094⟩,Z2876⟩,⟨⟨Z387,(R Z5013 u32 32),Z387,Z387⟩,⟨(R u92 Z1454 92),Z5984,(R u92 Z1454 92),(R u92 Z1454 92)⟩,(R u107 Z2274 107),Z3255⟩,⟨⟨(R u92 Z610 92),Z5304,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1778,Z6392,Z1778,Z1778⟩,(R u113 Z2512 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4306 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,(R (R (R Z5623 u26 26) u62 62) u126 126),Z1019,Z1019⟩,⟨Z2028,Z6976,Z2028,Z2028⟩,Z2734⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4811 u22 22) u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1245,(R (R (R Z5784 u32 32) u62 62) u126 126),Z1245,Z1245⟩,⟨Z2177,Z7474,Z2177,Z2177⟩,Z2975⟩,⟨⟨Z405,(R (R Z5049 u62 62) u126 126),Z405,Z405⟩,⟨(R u30 (R u29 Z1475 29) 30),Z6090,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,(R u109 Z2317 109),Z3397⟩,⟨⟨Z756,(R Z5375 u32 32),Z756,Z756⟩,⟨Z1847,Z6486,Z1847,Z1847⟩,(R u49 Z2532 49),Z3762⟩⟩,⟨⟨⟨Z152,(R Z4458 u26 26),Z152,Z152⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5642 u26 26),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2056,Z7110,Z2056,Z2056⟩,(R u23 Z2794 23)⟩,⟨⟨Z333,(R (R Z4887 u62 62) u126 126),Z333,Z333⟩,⟨(R u92 Z1347 92),(R (R Z5833 u62 62) u126 126),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2223 43),Z7620,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z505,(R (R Z5237 u26 26) u32 32),Z505,Z505⟩,⟨Z1617,Z6178,Z1617,Z1617⟩,(R u109 Z2357 109),Z3467⟩,⟨⟨Z821,Z5403,Z821,Z821⟩,⟨Z1886,Z6674,Z1886,Z1886⟩,(R u113 Z2604 113),Z3858⟩⟩,⟨⟨⟨Z183,Z4600,Z183,Z183⟩,⟨(R u23 Z1150 23),Z5693,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2078,Z7232,Z2078,Z2078⟩,(R Z2838 u87 87)⟩,⟨⟨Z363,(R Z4960 u22 22),Z363,Z363⟩,⟨(R u92 Z1395 92),Z5859,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2241 107),(R (R Z7839 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3105⟩,⟨⟨(R u107 Z554 107),(R Z5273 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6286 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2460 u16 16) u64 64),Z3649⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R Z5452 u22 22) u62 62) u126 126),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1943,(R Z6748 u16 16),Z1943,Z1943⟩,Z2662,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4020,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,(R Z5494 u22 22),Z927,Z927⟩,⟨Z1956,Z6781,Z1956,Z1956⟩,Z2667⟩,⟨⟨Z188,(R (R Z4642 u62 62) u126 126),Z188,Z188⟩,⟨(R u23 Z1155 23),(R (R Z5700 u62 62) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2083,(R (R Z7291 u64 64) u128 128),Z2083,Z2083⟩,Z2850⟩,⟨⟨(R Z374 u16 16),(R (R Z4981 u26 26) u32 32),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 Z1443 92),(R (R Z5866 u62 62) u126 126),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u43 Z2247 43),(R u109 Z3145 109)⟩,⟨⟨Z565,(R (R Z5283 u62 62) u126 126),Z565,Z565⟩,⟨Z1744,Z6304,Z1744,Z1744⟩,Z2483,Z3660⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4208,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R (R Z5610 u26 26) u32 32),Z992,Z992⟩,⟨Z1991,(R (R Z6877 u64 64) u128 128),Z1991,Z1991⟩,(R u49 Z2693 49)⟩,⟨⟨Z247,(R (R Z4749 u62 62) u126 126),Z247,Z247⟩,⟨(R u23 Z1208 23),(R Z5767 u32 32),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2101,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2101,Z2101⟩,Z2889⟩,⟨⟨Z393,(R (R (R Z5019 u32 32) u62 62) u126 126),Z393,Z393⟩,⟨(R u92 Z1459 92),Z6020,(R u92 Z1459 92),(R u92 Z1459 92)⟩,(R u45 Z2299 45),Z3263⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5312 u62 62) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1784,Z6444,Z1784,Z1784⟩,(R u113 Z2517 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4362 u22 22) u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1029 92),(R (R (R Z5630 u26 26) u62 62) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2044,(R (R Z7026 u64 64) u128 128),Z2044,Z2044⟩,Z2770⟩,⟨⟨(R Z299 u78 78),(R Z4834 u26 26),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1267 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2204,Z7506,Z2204,Z2204⟩,Z2992⟩,⟨⟨Z459,Z5199,Z459,Z459⟩,⟨(R u29 Z1585 29),Z6102,(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u109 Z2325 109),Z3436⟩,⟨⟨Z773,(R Z5381 u32 32),Z773,Z773⟩,⟨Z1858,Z6612,Z1858,Z1858⟩,(R u113 Z2553 113),Z3794⟩⟩,⟨⟨⟨Z164,(R Z4465 u26 26),Z164,Z164⟩,⟨Z1131,(R (R (R Z5652 u26 26) u62 62) u126 126),Z1131,Z1131⟩,⟨Z2061,(R (R Z7162 u64 64) u128 128),Z2061,Z2061⟩,Z2815⟩,⟨⟨Z348,(R (R Z4903 u62 62) u126 126),Z348,Z348⟩,⟨Z1360,Z5842,Z1360,Z1360⟩,⟨(R u107 Z2228 107),Z7668,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z510 u78 78),(R Z5242 u26 26),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z6230 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u45 (R u43 Z2394 43) 45),Z3540⟩,⟨⟨(R Z826 u78 78),Z5409,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u45 Z1892 45),Z6692,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2616 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R (R (R Z5506 u22 22) u62 62) u126 126),Z934,Z934⟩,⟨Z1965,Z6800,Z1965,Z1965⟩,Z2671⟩,⟨⟨Z192,(R (R Z4686 u62 62) u126 126),Z192,Z192⟩,⟨(R u23 Z1160 23),Z5706,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2087,(R Z7312 u16 16),Z2087,Z2087⟩,Z2859⟩,⟨⟨(R Z379 u16 16),(R Z4985 u26 26),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u92 Z1447 92),(R (R Z5872 u62 62) u126 126),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u43 Z2251 43),(R Z3234 u64 64)⟩,⟨⟨(R Z589 u28 28),Z5295,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1770,(R (R Z6348 u64 64) u128 128),Z1770,Z1770⟩,(R u49 Z2505 49),Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R (R (R (R Z5615 u26 26) u32 32) u62 62) u126 126),Z999,Z999⟩,⟨Z1995,(R Z6901 u16 16),Z1995,Z1995⟩,(R u113 Z2714 113)⟩,⟨⟨Z276,(R (R Z4782 u62 62) u126 126),Z276,Z276⟩,⟨Z1238,(R Z5773 u32 32),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2893⟩,⟨⟨Z397,(R (R Z5040 u62 62) u126 126),Z397,Z397⟩,⟨(R u92 Z1463 92),(R Z6038 u16 16),(R u92 Z1463 92),(R u92 Z1463 92)⟩,(R u45 Z2307 45),Z3337⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z5350 u26 26) u62 62) u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u107 Z1815 107),Z6452,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2522,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4424 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1033 92),(R Z5635 u26 26),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2049,(R Z7054 u16 16),Z2049,Z2049⟩,Z2779⟩,⟨⟨(R u23 Z310 23),(R (R Z4847 u62 62) u126 126),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1302 u93 93),Z5806,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2212 43),(R (R Z7545 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2998 u126 126)⟩,⟨⟨(R u14 Z477 14),Z5204,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u23 Z1589 23),Z6124,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u45 Z2330 45),Z3452⟩,⟨⟨Z808,Z5392,Z808,Z808⟩,⟨Z1869,(R (R Z6650 u64 64) u128 128),Z1869,Z1869⟩,(R u113 Z2557 113),Z3826⟩⟩,⟨⟨⟨Z176,(R (R Z4506 u62 62) u126 126),Z176,Z176⟩,⟨(R Z1142 u94 94),(R Z5671 u32 32),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2065,(R Z7177 u16 16),Z2065,Z2065⟩,Z2821⟩,⟨⟨(R Z352 u87 87),(R (R Z4935 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1384 u28 28),Z5851,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2233 107),Z7798,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u43 Z522 43),(R Z5246 u26 26),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1668 92),(R Z6248 u16 16),(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3574⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5415 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1905 45),(R (R Z6708 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2639,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z5590 u26 26),Z970,Z970⟩,⟨Z1969,Z6824,Z1969,Z1969⟩,Z2675⟩,⟨⟨(R u65 Z225 65),Z4708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1164 23),(R Z5755 u32 32),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2091,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2091,Z2091⟩,Z2867⟩,⟨⟨Z383,Z4996,Z383,Z383⟩,⟨(R u92 Z1451 92),Z5972,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u107 Z2271 107),Z3248⟩,⟨⟨(R u92 Z603 92),Z5300,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1774,Z6372,Z1774,Z1774⟩,(R u113 Z2509 113),Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4280,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,(R Z5619 u26 26),Z1008,Z1008⟩,⟨Z2020,(R Z6926 u16 16),Z2020,Z2020⟩,(R u113 Z2725 113)⟩,⟨⟨Z286,(R (R Z4797 u62 62) u126 126),Z286,Z286⟩,⟨Z1242,(R (R (R Z5777 u32 32) u62 62) u126 126),Z1242,Z1242⟩,⟨Z2155,(R (R Z7410 u64 64) u128 128),Z2155,Z2155⟩,Z2949⟩,⟨⟨Z402,(R (R Z5045 u62 62) u126 126),Z402,Z402⟩,⟨(R u30 (R u29 Z1468 29) 30),Z6056,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,(R u109 Z2314 109),Z3392⟩,⟨⟨Z752,Z5362,Z752,Z752⟩,⟨(R u107 Z1828 107),Z6476,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2528 49),Z3759⟩⟩,⟨⟨⟨Z139,(R Z4442 u26 26),Z139,Z139⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5639 u26 26),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2053,(R Z7065 u16 16),Z2053,Z2053⟩,Z2790⟩,⟨⟨Z328,(R (R (R Z4866 u32 32) u62 62) u126 126),Z328,Z328⟩,⟨(R u92 Z1337 92),(R (R Z5816 u62 62) u126 126),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2217 43),Z7572,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z499,(R Z5219 u22 22),Z499,Z499⟩,⟨Z1604,(R (R Z6165 u64 64) u128 128),Z1604,Z1604⟩,(R u45 (R u14 Z2336 14) 45),Z3463⟩,⟨⟨Z812,Z5400,Z812,Z812⟩,⟨Z1882,Z6662,Z1882,Z1882⟩,(R u49 Z2578 49),Z3843⟩⟩,⟨⟨⟨Z180,(R (R (R Z4583 u32 32) u62 62) u126 126),Z180,Z180⟩,⟨(R Z1146 u94 94),(R (R Z5685 u62 62) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2069,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2069,Z2069⟩,(R Z2835 u87 87)⟩,⟨⟨Z357,(R (R Z4950 u62 62) u126 126),Z357,Z357⟩,⟨(R u92 Z1391 92),Z5856,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2238 107),(R (R Z7822 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u107 Z547 107),(R Z5268 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6274 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2457 u16 16),Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5435 u22 22) u26 26),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1930 109),Z6719,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2648,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R (R Z5596 u26 26) u62 62) u126 126),Z986,Z986⟩,⟨Z1982,(R (R Z6862 u64 64) u128 128),Z1982,Z1982⟩,Z2679⟩,⟨⟨(R u65 Z232 65),(R (R Z4732 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1169 23),(R Z5761 u32 32),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2095,(R Z7345 u16 16),Z2095,Z2095⟩,Z2878⟩,⟨⟨Z388,(R Z5014 u32 32),Z388,Z388⟩,⟨(R u92 Z1455 92),Z6000,(R u92 Z1455 92),(R u92 Z1455 92)⟩,(R u107 Z2275 107),(R Z3258 u128 128)⟩,⟨⟨(R u92 Z611 92),(R (R Z5305 u62 62) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1779,(R (R Z6400 u64 64) u128 128),Z1779,Z1779⟩,(R u113 Z2513 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4308 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R Z5624 u26 26),Z1025,Z1025⟩,⟨Z2029,(R (R Z6981 u64 64) u128 128),Z2029,Z2029⟩,Z2746⟩,⟨⟨(R Z295 u78 78),(R Z4826 u26 26),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1246,(R (R (R Z5786 u32 32) u62 62) u126 126),Z1246,Z1246⟩,⟨Z2178,Z7489,Z2178,Z2178⟩,Z2976⟩,⟨⟨(R u65 Z437 65),(R (R Z5052 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1477 29),Z6092,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2320 109),Z3399⟩,⟨⟨Z758,(R Z5376 u32 32),Z758,Z758⟩,⟨Z1849,(R (R Z6490 u64 64) u128 128),Z1849,Z1849⟩,(R u113 Z2549 113),Z3763⟩⟩,⟨⟨⟨Z158,(R Z4460 u26 26),Z158,Z158⟩,⟨Z1124,(R (R (R Z5645 u26 26) u62 62) u126 126),Z1124,Z1124⟩,⟨Z2057,Z7112,Z2057,Z2057⟩,Z2795⟩,⟨⟨Z335,(R (R Z4892 u62 62) u126 126),Z335,Z335⟩,⟨(R u92 Z1348 92),(R (R Z5835 u62 62) u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2224 43),(R (R Z7622 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z506 u78 78),(R Z5238 u26 26),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1619 u87 87) u93 93),Z6184,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u109 Z2360 109),Z3489⟩,⟨⟨Z822,Z5405,Z822,Z822⟩,⟨Z1887,Z6676,Z1887,Z1887⟩,(R u113 Z2605 113),Z3859⟩⟩,⟨⟨⟨Z184,Z4604,Z184,Z184⟩,⟨(R u23 Z1151 23),Z5695,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2079,(R (R Z7237 u64 64) u128 128),Z2079,Z2079⟩,(R Z2839 u87 87)⟩,⟨⟨Z365,(R Z4961 u22 22),Z365,Z365⟩,⟨Z1412,(R (R Z5860 u62 62) u126 126),Z1412,Z1412⟩,(R u43 Z2243 43),(R u45 Z3117 45)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5275 u32 32) u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2474,Z3651⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R (R Z5471 u22 22) u32 32) u62 62) u126 126),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1946,(R Z6767 u16 16),Z1946,Z1946⟩,Z2663,(R (R Z3966 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,(R (R (R Z5497 u22 22) u62 62) u126 126),Z930,Z930⟩,⟨Z1959,Z6788,Z1959,Z1959⟩,Z2668⟩,⟨⟨Z189,(R (R Z4644 u62 62) u126 126),Z189,Z189⟩,⟨(R u23 Z1156 23),Z5701,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2084,(R Z7301 u16 16),Z2084,Z2084⟩,Z2852⟩,⟨⟨(R Z375 u16 16),(R Z4982 u26 26),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1444 92),(R (R Z5868 u62 62) u126 126),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u43 Z2248 43),(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5289,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1754,Z6320,Z1754,Z1754⟩,(R Z2484 u128 128),Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,(R (R Z5611 u26 26) u32 32),Z993,Z993⟩,⟨Z1992,(R Z6885 u16 16),Z1992,Z1992⟩,(R u113 Z2708 113)⟩,⟨⟨(R u14 Z256 14),Z4768,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1211 23),(R Z5768 u32 32),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7385 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2890 u128 128)⟩,⟨⟨Z394,Z5023,Z394,Z394⟩,⟨(R u92 Z1460 92),(R (R Z6026 u64 64) u128 128),(R u92 Z1460 92),(R u92 Z1460 92)⟩,(R u45 Z2300 45),Z3317⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R (R Z5325 u22 22) u62 62) u126 126),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u43 Z1789 43),(R (R Z6446 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2518 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4363 u22 22) u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1030 92),(R Z5631 u26 26),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2046,(R (R Z7033 u64 64) u128 128),Z2046,Z2046⟩,Z2772⟩,⟨⟨Z300,(R Z4835 u26 26),Z300,Z300⟩,⟨Z1283,Z5803,Z1283,Z1283⟩,⟨Z2205,Z7507,Z2205,Z2205⟩,(R Z2994 u126 126)⟩,⟨⟨(R u14 Z460 14),Z5200,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z6108 u16 16),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,(R u109 Z2326 109),Z3437⟩,⟨⟨Z774,Z5384,Z774,Z774⟩,⟨Z1859,Z6620,Z1859,Z1859⟩,(R u113 Z2554 113),Z3810⟩⟩,⟨⟨⟨Z172,(R Z4466 u26 26),Z172,Z172⟩,⟨Z1133,(R Z5664 u32 32),Z1133,Z1133⟩,⟨Z2062,(R Z7173 u16 16),Z2062,Z2062⟩,Z2816⟩,⟨⟨(R Z349 u87 87),(R Z4922 u22 22),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1381 u28 28),(R (R Z5845 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2229 107),(R (R Z7677 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3047⟩,⟨⟨(R Z511 u78 78),(R Z5243 u26 26),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1656 92),(R Z6240 u16 16),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3546⟩,⟨⟨(R Z827 u78 78),(R (R Z5410 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1898 45),Z6696,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2617 113),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R (R (R Z5508 u22 22) u62 62) u126 126),Z936,Z936⟩,⟨Z1966,Z6801,Z1966,Z1966⟩,Z2672⟩,⟨⟨Z193,(R (R Z4688 u62 62) u126 126),Z193,Z193⟩,⟨(R u23 Z1161 23),(R (R Z5707 u62 62) u126 126),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2088,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2088,Z2088⟩,(R Z2861 u64 64)⟩,⟨⟨Z380,(R Z4987 u26 26),Z380,Z380⟩,⟨(R u92 Z1448 92),Z5954,(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u43 Z2252 43),(R Z3235 u64 64)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5296 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1771,Z6352,Z1771,Z1771⟩,(R u113 Z2506 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4248 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,(R (R Z5616 u26 26) u32 32),Z1001,Z1001⟩,⟨Z1996,(R Z6917 u16 16),Z1996,Z1996⟩,(R u113 Z2718 113)⟩,⟨⟨Z277,(R Z4789 u32 32),Z277,Z277⟩,⟨Z1239,(R Z5774 u32 32),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7399,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z399,Z5042,Z399,Z399⟩,⟨(R u92 Z1464 92),(R Z6040 u16 16),(R u92 Z1464 92),(R u92 Z1464 92)⟩,(R u45 Z2309 45),Z3339⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5356,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u107 Z1818 107),Z6466,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2523 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4430 u26 26) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1035 92),(R (R (R Z5636 u26 26) u62 62) u126 126),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2050,(R Z7055 u16 16),Z2050,Z2050⟩,(R Z2781 u126 126)⟩,⟨⟨Z315,(R Z4859 u32 32),Z315,Z315⟩,⟨(R Z1305 u93 93),(R (R Z5812 u62 62) u126 126),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2213 43),Z7552,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨Z488,Z5205,Z488,Z488⟩,⟨(R u23 Z1590 23),Z6142,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u45 Z2331 45),Z3454⟩,⟨⟨Z809,(R (R Z5395 u62 62) u126 126),Z809,Z809⟩,⟨Z1875,Z6654,Z1875,Z1875⟩,(R u113 Z2558 113),Z3829⟩⟩,⟨⟨⟨Z177,(R (R Z4508 u62 62) u126 126),Z177,Z177⟩,⟨(R Z1143 u94 94),Z5677,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2066,(R Z7180 u16 16),Z2066,Z2066⟩,Z2827⟩,⟨⟨Z353,(R Z4942 u32 32),Z353,Z353⟩,⟨(R Z1385 u28 28),(R (R Z5852 u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2234 107),Z7803,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u43 Z531 43),Z5252,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z6264 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u109 (R u107 Z2421 107) 109),Z3575⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5416,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1918 109),(R (R Z6710 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2645,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4100,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z983 u87 87),(R Z5591 u26 26),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1972,(R (R Z6828 u64 64) u128 128),Z1972,Z1972⟩,Z2676⟩,⟨⟨(R u65 Z226 65),(R (R Z4716 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1166 23),(R Z5756 u32 32),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2092,(R Z7332 u16 16),Z2092,Z2092⟩,Z2870⟩,⟨⟨Z384,(R (R Z5000 u62 62) u126 126),Z384,Z384⟩,⟨(R u92 Z1452 92),Z5976,(R u92 Z1452 92),(R u92 Z1452 92)⟩,(R u107 Z2272 107),Z3250⟩,⟨⟨(R u92 Z605 92),(R (R Z5301 u62 62) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1775,Z6374,Z1775,Z1775⟩,(R u113 Z2510 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1014 u28 28),(R Z5621 u26 26),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2021,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2021,Z2021⟩,(R u113 Z2726 113)⟩,⟨⟨Z289,Z4798,Z289,Z289⟩,⟨Z1243,(R (R (R Z5781 u32 32) u62 62) u126 126),Z1243,Z1243⟩,⟨Z2175,Z7429,Z2175,Z2175⟩,Z2960⟩,⟨⟨Z403,Z5046,Z403,Z403⟩,⟨(R u30 (R u29 Z1471 29) 30),Z6074,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,(R u109 Z2315 109),Z3394⟩,⟨⟨Z753,(R Z5373 u32 32),Z753,Z753⟩,⟨Z1833,Z6478,Z1833,Z1833⟩,(R u49 Z2529 49),Z3760⟩⟩,⟨⟨⟨Z141,(R Z4450 u26 26),Z141,Z141⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5640 u26 26),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2054,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2054,Z2054⟩,Z2792⟩,⟨⟨Z330,Z4870,Z330,Z330⟩,⟨Z1342,(R (R Z5821 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u43 Z2218 43),(R (R Z7587 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z500,(R (R (R Z5220 u22 22) u62 62) u126 126),Z500,Z500⟩,⟨Z1605,(R (R Z6168 u64 64) u128 128),Z1605,Z1605⟩,(R u45 (R u14 Z2338 14) 45),Z3464⟩,⟨⟨Z813,(R (R Z5401 u62 62) u126 126),Z813,Z813⟩,⟨Z1884,Z6664,Z1884,Z1884⟩,(R u113 Z2602 113),Z3845⟩⟩,⟨⟨⟨Z181,(R (R (R Z4584 u32 32) u62 62) u126 126),Z181,Z181⟩,⟨(R Z1147 u94 94),Z5690,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2076,Z7203,Z2076,Z2076⟩,(R Z2836 u87 87)⟩,⟨⟨Z359,Z4951,Z359,Z359⟩,⟨(R u92 Z1392 92),Z5857,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2239 107),(R (R Z7826 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u107 Z548 107),(R Z5269 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6278 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R (R Z2458 u16 16) u64 64),Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5441 u22 22) u26 26) u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1931 109),(R Z6732 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2651,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4202 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z988 u87 87),(R Z5597 u26 26),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1985,Z6863,Z1985,Z1985⟩,Z2680⟩,⟨⟨(R u65 Z237 65),(R Z4738 u26 26),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1173 23),(R Z5764 u32 32),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2096,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2096,Z2096⟩,Z2879⟩,⟨⟨Z390,(R Z5015 u32 32),Z390,Z390⟩,⟨(R u92 Z1456 92),Z6002,(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u107 Z2276 107),(R Z3260 u128 128)⟩,⟨⟨Z613,Z5307,Z613,Z613⟩,⟨Z1780,Z6420,Z1780,Z1780⟩,(R u113 Z2514 113),Z3712⟩⟩,⟨⟨⟨Z87,Z4312,Z87,Z87⟩,⟨(R u92 Z1026 92),(R Z5627 u26 26),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2032,Z7010,Z2032,Z2032⟩,(R (R Z2756 u22 22) u62 62)⟩,⟨⟨Z296,(R (R Z4828 u26 26) u32 32),Z296,Z296⟩,⟨Z1247,(R (R (R Z5788 u32 32) u62 62) u126 126),Z1247,Z1247⟩,⟨Z2201,(R (R Z7500 u64 64) u128 128),Z2201,Z2201⟩,Z2986⟩,⟨⟨(R u65 Z440 65),(R (R Z5054 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,Z6094,Z1572,Z1572⟩,(R u109 Z2322 109),Z3432⟩,⟨⟨Z764,(R Z5377 u32 32),Z764,Z764⟩,⟨Z1850,(R (R Z6492 u64 64) u128 128),Z1850,Z1850⟩,(R u113 Z2550 113),Z3764⟩⟩,⟨⟨⟨Z159,(R (R (R Z4461 u26 26) u62 62) u126 126),Z159,Z159⟩,⟨Z1125,(R (R (R Z5648 u26 26) u62 62) u126 126),Z1125,Z1125⟩,⟨Z2058,(R (R Z7127 u64 64) u128 128),Z2058,Z2058⟩,(R u23 Z2796 23)⟩,⟨⟨Z341,(R (R Z4896 u62 62) u126 126),Z341,Z341⟩,⟨(R u92 Z1349 92),(R (R Z5837 u62 62) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2225 43),Z7637,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z507 u78 78),(R Z5239 u26 26),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),Z6186,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R (R Z2381 u78 78) u126 126),Z3491⟩,⟨⟨Z823,(R (R Z5406 u62 62) u126 126),Z823,Z823⟩,⟨Z1888,Z6680,Z1888,Z1888⟩,(R u113 Z2612 113),Z3860⟩⟩,⟨⟨⟨Z185,(R (R Z4616 u62 62) u126 126),Z185,Z185⟩,⟨(R u23 Z1152 23),(R (R Z5696 u62 62) u126 126),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2080,Z7272,Z2080,Z2080⟩,Z2840⟩,⟨⟨Z366,(R Z4963 u22 22),Z366,Z366⟩,⟨(R u92 Z1440 92),Z5861,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u43 Z2244 43),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u107 Z557 107),(R Z5276 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1731,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1731,Z1731⟩,Z2476,Z3653⟩,⟨⟨(R Z906 u22 22),(R (R (R Z5479 u22 22) u62 62) u126 126),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1950,(R Z6773 u16 16),Z1950,Z1950⟩,Z2664,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22638 ok22638)
