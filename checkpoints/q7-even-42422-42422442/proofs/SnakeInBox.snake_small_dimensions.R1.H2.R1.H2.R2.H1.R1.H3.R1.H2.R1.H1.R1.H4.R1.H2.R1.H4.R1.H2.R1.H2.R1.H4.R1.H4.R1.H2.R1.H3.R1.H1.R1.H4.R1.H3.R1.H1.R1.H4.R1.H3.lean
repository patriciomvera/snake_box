import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s32369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753999085758) (lf 1044928579018129450) (lf 57349)) (node (lf 10847144912192639614982) (lf 107213927809064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 9297978751853001097240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 9150666034429723279432) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3162411) (lf 8707908145663846449220) (lf 92918464454789)) (node (lf 11879686309) (lf 900825489529700416) (lf 11879686309) (lf 11879686309)) (node (lf 130306155323589) (lf 9298023791147809767454) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 950367284923760682) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879456905) (lf 3391835) (lf 11879456905) (lf 11879456905)) (node (lf 16308986035) (lf 1008889889079164952) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632900) (lf 864791195556511798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 1153029265873731592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671579283) (lf 102265521307706) (lf 10671579283) (lf 10671579283)) (node (lf 173727132655674) (lf 1080969473349779520) (lf 173727132655674) (lf 173727132655674)) (node (lf 2056395) (lf 8265042165009354391606) (lf 2056395) (lf 2056395)) (node (lf 8121147447) (lf 1071961175657136190) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204363) (lf 141304224686273) (lf 1062946276330930224) (lf 1204363)) (node (lf 3288670247) (lf 107214598930486) (lf 3288670247) (lf 3288670247)) (node (lf 57729796874309) (lf 7600959361861928157208) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 950367282642059272) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171595) (lf 3211577) (lf 1171595) (lf 1171595)) (node (lf 11476983951) (lf 918844286085726280) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717199) (lf 900814494748966952) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 950373882530496562) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7986405427) (lf 1134993977180651550) (lf 7986405427) (lf 7986405427)) (node (lf 974871) (lf 1135009372222488634) (lf 974871) (lf 974871)) (node (lf 141303419363537) (lf 87970862825492) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86441664369572064459407374) (lf 136350381768824) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 954876380364570702) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 7527136375461634375738) (lf 16980353237) (lf 16980353237)) (node (lf 141303956283625) (lf 140753327358060) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1220741) (lf 3449251) (lf 8707718984583891894322) (lf 1220741)) (node (lf 92919941079177) (lf 131952939393136) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 9150593950447406153752) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454243913) (lf 116009215361044) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1679505) (lf 3522881) (lf 1679505) (lf 1679505)) (node (lf 167130062790696) (lf 1080976073842098252) (lf 167130062790696) (lf 167130062790696)) (node (lf 62128917192781) (lf 7379535391378320605224) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 1098994320709419076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3178869) (lf 1237015) (lf 1237015)) (node (lf 8120705079) (lf 109962706681928) (lf 8120705079) (lf 8120705079)) (node (lf 8120901717) (lf 1008918478260535372) (lf 8120901717) (lf 8120901717)) (node (lf 7852679219) (lf 8781587009179482718228) (lf 7852679219) (lf 7852679219))) (node (node (lf 15100813465) (lf 918841536568459288) (lf 15100813465) (lf 15100813465)) (node (lf 35738356260913) (lf 7379409281792660979736) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345441441) (lf 9298239979323086733370) (lf 141302345441441) (lf 141302345441441)) (node (lf 16980599019) (lf 8560090981101837107236) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 140751447654460) (lf 13356032135)) (node (lf 1342130966965346338) (lf 1080963977066709046) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15772262603) (lf 1116987276192055326) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 134154579869812) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124972175) (lf 3457357) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766673) (lf 1117015865977405536) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 9150485872852442087464) (lf 123709085524113) (lf 123709085524113)) (node (lf 1648379043718676558) (lf 7674584199774221926408) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 1116992772810670134) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 7527109351664846848054) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028083) (lf 140749300826160) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1466531) (lf 878304192522305566) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 900814493675225112) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 9298113881832055013440) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975708) (lf 8560081975002093977638) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 8707718980185845383210) (lf 155655)) (node (lf 100616656707719) (lf 878304193193394216) (lf 100616656707719) (lf 100616656707719)) (node (lf 6912811079) (lf 7822257240352062128152) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 9298113888429124780108) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 3309867) (lf 8707908152260916215888) (lf 92919001391241)) (node (lf 1062946280693907620) (lf 927848738507571264) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480325) (lf 9298059819944828796958) (lf 15906480325) (lf 15906480325)) (node (lf 8255283307) (lf 1071972721200316458) (lf 8255283307) (lf 8255283307))) (node (node (lf 14027202705) (lf 3408225) (lf 14027202705) (lf 14027202705)) (node (lf 16443138213) (lf 756691608480841758) (lf 16443138213) (lf 16443138213)) (node (lf 9003002018649834406084) (lf 954863188104085558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 9002947931467330224136) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550627467) (lf 107215269789760) (lf 12550627467) (lf 12550627467)) (node (lf 173731159212093) (lf 927851484065415240) (lf 173731159212093) (lf 173731159212093)) (node (lf 1810525) (lf 7822338321638029361206) (lf 1810525) (lf 1810525)) (node (lf 2023667) (lf 1044942876427747396) (lf 2023667) (lf 2023667)))) (node (node (node (lf 7158066364012550996100) (lf 141303419248833) (lf 7674701315354766327856) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 105564660326464) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874249) (lf 9298059816646293913624) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1062965519663857672) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403045515) (lf 3391803) (lf 10403045515) (lf 10403045515)) (node (lf 16040419471) (lf 954873085252239432) (lf 16040419471) (lf 16040419471)) (node (lf 1071971074416656526) (lf 1008900885806055464) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727060930661) (lf 116011630624828) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268876947) (lf 3244397) (lf 10268876947) (lf 10268876947)) (node (lf 34638307680295) (lf 864783497096069160) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 954868685662224448) (lf 2023641) (lf 2023641)) (node (lf 141303419347153) (lf 140748226986004) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 855771900802154638) (lf 878288798956634136) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325111) (lf 1135020365459718222) (lf 12819325111) (lf 12819325111)) (node (lf 2072797) (lf 9298023806540972556346) (lf 2072797) (lf 2072797)) (node (lf 1153058410315284696) (lf 6567788577942053109796) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 1044939574134423612) (lf 13221798021)) (node (lf 128104447402121) (lf 138550009159804) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 6715371534432717832222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 116008409333780) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758734469) (lf 3227973) (lf 13758734469) (lf 13758734469)) (node (lf 1369155863667154984) (lf 954876383787122766) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085573321) (lf 9150422822457658785832) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127393965) (lf 1099005866588143720) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080563207) (lf 3342709) (lf 2080563207) (lf 2080563207)) (node (lf 4362412057) (lf 123156846215264) (lf 4362412057) (lf 4362412057)) (node (lf 6510288921) (lf 1008922876307046484) (lf 6510288921) (lf 6510288921)) (node (lf 2007157) (lf 90170691387428) (lf 2007157) (lf 2007157))) (node (node (lf 106113677861009) (lf 1008913529116033048) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 6862945483724127797272) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214430691488) (lf 8855337980866691924032) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 2056379) (lf 1062939679261163556) (lf 2056379) (lf 2056379)))) (node (node (node (lf 40134926082057) (lf 3522847) (lf 1071986461069115452) (lf 40134926082057)) (node (lf 11611234443) (lf 878307492936286266) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 7527091324072197799966) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 116009483075620) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892706443) (lf 3440975) (lf 13892706443) (lf 13892706443)) (node (lf 132503030800529) (lf 1135039060579942512) (lf 132503030800529) (lf 132503030800529)) (node (lf 8265082710607389065360) (lf 9298077839840896450600) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194319) (lf 792708305234821128) (lf 16175194319) (lf 16175194319))) (node (node (lf 720660063086346376) (lf 138551552344099) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550600218) (lf 918836588229263418) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007709) (lf 9150422830154240180278) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 104464342564924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1315106069256880132) (lf 900827138461597726) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 46734412161093) (lf 1008900884732313624) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9298239982621621616704) (lf 1990887) (lf 1990887)) (node (lf 17249034487) (lf 1044926379994873894) (lf 17249034487) (lf 17249034487))))) (node (node (node (node (lf 1138821) (lf 17249018049) (lf 1153051258388316202) (lf 1138821)) (node (lf 15503515783) (lf 927848736896958504) (lf 15503515783) (lf 15503515783)) (node (lf 15503794375) (lf 7379562404179991855128) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 9298276022413756923988) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 3244337) (lf 1153051260938453072) (lf 6198790635083801870468)) (node (lf 16040468651) (lf 1008913531800387648) (lf 16040468651) (lf 16040468651)) (node (lf 44535523139599) (lf 9298113863140357341214) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040960235) (lf 116010288382000) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 16376021156) (lf 864777999537930270) (lf 16376021156) (lf 16376021156)) (node (lf 9003002017000365523092) (lf 1135007173199233078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488242360368) (lf 1153055654153191432) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1810593) (lf 112163273441356) (lf 1810593) (lf 1810593)) (node (lf 35738356211743) (lf 1117002668415320136) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 7822347328837284118582) (lf 6241820749) (lf 6241820749)) (node (lf 16577781943) (lf 1044949473497514064) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8560226095687728234544) (lf 4630585349)) (node (lf 2751766537) (lf 109964250415176) (lf 2751766537) (lf 2751766537)) (node (lf 99135754527527676485877768) (lf 7822347312344609701912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 950352989393338382) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187979) (lf 3277117) (lf 1187979) (lf 1187979)) (node (lf 855780697633505422) (lf 1117002669690388552) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523156041) (lf 6863008542915004121128) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788191944845590604) (lf 129756532932668) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1253525) (lf 3162479) (lf 1253525) (lf 1253525)) (node (lf 855784546461073558) (lf 954855489643642920) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728663) (lf 1135012670757371968) (lf 1728663) (lf 1728663)) (node (lf 141303419314353) (lf 7674638249566820237332) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12953329823) (lf 107213927677976) (lf 12953329823) (lf 12953329823)) (node (lf 1564859) (lf 1135023663994601556) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 9150485882748046737466) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 6567806592340562624548) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 3178773) (lf 936856480001851452) (lf 4764803079)) (node (lf 128104984289417) (lf 878307492667850806) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 819749700785061918) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 1062965520469164052) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789794827) (lf 3375433) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686381) (lf 1135020368882270286) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573265) (lf 7600923341861002149928) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368015970476) (lf 7674485120582419595272) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893319) (lf 3449251) (lf 10268893319) (lf 10268893319)) (node (lf 1405158271735889944) (lf 837769595913191478) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 15101272277) (lf 1080987067414872160) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867109) (lf 93469226270762) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8265006124671624741008) (lf 1134996726496591896) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140750441922736) (lf 7822176175558769311768) (lf 140750441922736) (lf 140750441922736)) (node (lf 876645) (lf 8265060184905422045248) (lf 876645) (lf 876645)) (node (lf 14020088513050675347548) (lf 1153025969217847332) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9740205152083657170950) (lf 3260709) (lf 8560172060188781084734) (lf 9740205152083657170950)) (node (lf 12550758539) (lf 918841538850160698) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 9297978755151535980574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 950367284655325222) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13892837519) (lf 3391829) (lf 13892837519) (lf 13892837519)) (node (lf 11289668611578869858322) (lf 94568201715736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8855446076609772716176) (lf 9298113868637915480104) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958123) (lf 936823494652952584) (lf 1958123) (lf 1958123))) (node (node (lf 972865490711134344) (lf 107212988088350) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 102816351084699) (lf 1080966174814896186) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 7600923349557583544374) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114405) (lf 129753110380604) (lf 16712114405) (lf 16712114405))) (node (node (lf 11611185285) (lf 1008913529518686238) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 6863008534118911098904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 7822347338732888768584) (lf 1925315) (lf 1925315)) (node (lf 17249001663) (lf 7674728331454972461094) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1138823) (lf 141304224751857) (lf 1153019372953288752) (lf 1138823)) (node (lf 26940786663461) (lf 1080971124227833896) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 8855301930079440338968) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 950352988990685192) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399558) (lf 3195187) (lf 1153055660864077932) (lf 7379454317793767399558)) (node (lf 12819243151) (lf 1080971125838446656) (lf 12819243151) (lf 12819243151)) (node (lf 100948774286038799349235726) (lf 9298275992726942973982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 1098994319367241776) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3342691) (lf 1220629) (lf 1220629)) (node (lf 16375906452) (lf 954849992085504030) (lf 16375906452) (lf 16375906452)) (node (lf 679959) (lf 954865387127341114) (lf 679959) (lf 679959)) (node (lf 132507192107185) (lf 1062927584633257998) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960965571011592206) (lf 123156242235488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405471) (lf 1008918476381487180) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 8855446061760190873654) (lf 15101305037) (lf 15101305037)) (node (lf 8121131113) (lf 1062977066146562152) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1122437) (lf 3293443) (lf 1153055656837546032) (lf 1122437)) (node (lf 7046832169) (lf 116559776604244) (lf 7046832169) (lf 7046832169)) (node (lf 114912455614601) (lf 8855392002071987912728) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1044951121556996110) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758734475) (lf 3375425) (lf 13758734475) (lf 13758734475)) (node (lf 1071961176731336846) (lf 927853686511222860) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434569) (lf 8264961092519480180776) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 17181597756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 1107989974220062870) (lf 1134999474738790440) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108004269683425430) (lf 1117002670294368328) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445818464107210014896) (lf 936830091722719252) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 123705863954577) (lf 878304192119652376) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819292319) (lf 1117024658647875696) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 7822347331036307374138) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8255332411) (lf 8560081973902582349860) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11208302727) (lf 3293461) (lf 1044949469739221052) (lf 11208302727)) (node (lf 1044931881915957384) (lf 918841538581725238) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7181279307) (lf 918828892587393054) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803303) (lf 14161281084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956875) (lf 3162443) (lf 9731956875) (lf 9731956875)) (node (lf 12953460881) (lf 1080980471888609364) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353741) (lf 9150449844055423057960) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929871) (lf 936836692550746120) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671546503) (lf 3375485) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 927841588460765238) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 1135039059036438640) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250681444) (lf 801737501433020464) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 417827) (lf 94568940027934) (lf 417827) (lf 417827)) (node (lf 140750441808032) (lf 9297915701458217795608) (lf 140750441808032) (lf 140750441808032)) (node (lf 942187) (lf 8855365002464456196160) (lf 942187) (lf 942187)) (node (lf 14020088509751603462204) (lf 7010528451209908797478) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 110510650499207) (lf 3211559) (lf 8560226106682844512324) (lf 110510650499207)) (node (lf 130304007577771) (lf 1080971125435793466) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802504260) (lf 7527136360068471586846) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9150666052579048063176) (lf 950356289807319082) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456911) (lf 3359063) (lf 11879456911) (lf 11879456911)) (node (lf 12550856883) (lf 900803498022076440) (lf 12550856883) (lf 12550856883)) (node (lf 1990867) (lf 9150666016837537234984) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 140746615652360) (lf 1974385) (lf 1974385))) (node (node (lf 1302683) (lf 13087637648) (lf 1302683) (lf 1302683)) (node (lf 1126004372998078618) (lf 918839886764146752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810587) (lf 9298023804341949300790) (lf 1810587) (lf 1810587)) (node (lf 16980549845) (lf 882809991307231294) (lf 16980549845) (lf 16980549845))) (node (node (lf 10846928731713944436742) (lf 1116999920575774750) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747289221) (lf 7822239225953552613400) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 9298086864632337252424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16577847487) (lf 6567833617236861780010) (lf 16577847487) (lf 16577847487)))))) (node (node (node (node (node (lf 90117) (lf 137455464202430) (lf 1062942977796046890) (lf 90117)) (node (lf 12282306727) (lf 819747502097350696) (lf 12282306727) (lf 12282306727)) (node (lf 8412670172895966150788) (lf 7084387477402337886232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 9298239987019668127816) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3195179) (lf 1153049061109858372) (lf 92919001325701)) (node (lf 130304007577765) (lf 900827140743299136) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432133) (lf 7600959365160463040542) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052578913616040) (lf 950373881993625642) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14026940553) (lf 3490139) (lf 14026940553) (lf 14026940553)) (node (lf 16308920467) (lf 1080947483117223960) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 900819992575541302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 8560226073697495678984) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579275) (lf 102264245608506) (lf 10671579275) (lf 10671579275)) (node (lf 1423205656265465914) (lf 1116998270368809024) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1663131) (lf 8855337975369133785142) (lf 1663131) (lf 1663131)) (node (lf 2040055) (lf 1098982773421408318) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335435) (lf 141304224555201) (lf 1071953475719888944) (lf 1335435)) (node (lf 26940786663433) (lf 102266125443130) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 7822320290746845429784) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 936823494854443016) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269899) (lf 3227961) (lf 1269899) (lf 1269899)) (node (lf 16040419495) (lf 918844288233209928) (lf 16040419495) (lf 16040419495)) (node (lf 131405532684431) (lf 918828893258481704) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 1044951123972915250) (lf 1941613) (lf 1941613))) (node (node (lf 1243039678052057092) (lf 3342697) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228309031) (lf 94569275457576) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038938879508502) (lf 900825490133680192) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363505) (lf 936836693356052500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 720663361889681550) (lf 136352529252472) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12953575583) (lf 1008919575893114958) (lf 12953575583) (lf 12953575583)) (node (lf 1810645) (lf 7822284280641524072506) (lf 1810645) (lf 1810645)) (node (lf 141303956283609) (lf 140753864228980) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1153025970157371442) (lf 1351813)) (node (lf 128104447402149) (lf 131954482970736) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 9298167903037351002136) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 950352989795991572) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758734481) (lf 3547567) (lf 13758734481) (lf 13758734481)) (node (lf 1369155863667154984) (lf 1117004870861127756) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192777) (lf 7527109343968265453608) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 1062963868517163088) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080579607) (lf 3195253) (lf 2080579607) (lf 2080579607)) (node (lf 3691323417) (lf 112161729937484) (lf 3691323417) (lf 3691323417)) (node (lf 5973385241) (lf 1117004869317623884) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 9002947938064399990804) (lf 16443662515) (lf 16443662515))) (node (node (lf 12953329809) (lf 927831143637172248) (lf 12953329809) (lf 12953329809)) (node (lf 4362592305) (lf 8855148807692109463576) (lf 4362592305) (lf 4362592305)) (node (lf 141302345375905) (lf 9298276008120105762874) (lf 141302345375905) (lf 141302345375905)) (node (lf 16980598971) (lf 882795691481989156) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 1062977062656868412) (lf 7305658333200028598407)) (node (lf 1342130965958639626) (lf 1080971125167358006) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893197963) (lf 1135001674701570078) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 17181179987) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892722831) (lf 3490125) (lf 13892722831) (lf 13892722831)) (node (lf 132504104607917) (lf 1135030264486920288) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178546321) (lf 9298059825442386935848) (lf 132505178546321) (lf 132505178546321)) (node (lf 1648378493627318350) (lf 747672308961034248) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1677910025) (lf 3506557) (lf 1677910025) (lf 1677910025)) (node (lf 33539064487963) (lf 1135007171320184886) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 7822257256844736544822) (lf 16711884953) (lf 16711884953)) (node (lf 16712114419) (lf 97867272781874) (lf 16712114419) (lf 16712114419))) (node (node (lf 1315073083908046852) (lf 864780749256523806) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1630403) (lf 918828892184739864) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 8855446067257749012544) (lf 1876163) (lf 1876163)) (node (lf 1153060609606910172) (lf 8560090982201348735014) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 155659) (lf 17249050817) (lf 1153025969620500522) (lf 155659)) (node (lf 127005875314855) (lf 900812295390167080) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912860231) (lf 8264979098121896673304) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 9298167931624653324364) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3326251) (lf 8781695128555888640080) (lf 110511187435657)) (node (lf 11879669927) (lf 954868685058244672) (lf 11879669927) (lf 11879669927)) (node (lf 15906611405) (lf 8855355976573503766558) (lf 15906611405) (lf 15906611405)) (node (lf 7315742795) (lf 1098994318964588586) (lf 7315742795) (lf 7315742795))) (node (node (lf 7674638256168252850312) (lf 3440993) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443138197) (lf 94568604368926) (lf 16443138197) (lf 16443138197)) (node (lf 8117540287063797563540) (lf 1008906383632629814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722499121) (lf 1153035862943596552) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1319067) (lf 109962102702152) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 954873081829687368) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 8265060179407863906358) (lf 6510321749) (lf 6510321749)) (node (lf 16577880247) (lf 1062957274937262148) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 9482761497348356702400) (lf 8707718983484380266544) (lf 1089541)) (node (lf 3288670245) (lf 105564659540032) (lf 3288670245) (lf 3288670245)) (node (lf 99135754527527676485877828) (lf 7822338305145354944536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1098994316682887176) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3178813) (lf 11476787339) (lf 11476787339)) (node (lf 12819161231) (lf 1008916280780783688) (lf 12819161231) (lf 12819161231)) (node (lf 1071971074416623758) (lf 1080958479844114472) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727060930637) (lf 116012436029500) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220755) (lf 3260781) (lf 1220755) (lf 1220755)) (node (lf 100617327796375) (lf 900812294115098664) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777815) (lf 1008911881190768704) (lf 1777815) (lf 1777815)) (node (lf 141303419347121) (lf 738671706776043540) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 855771350710796430) (lf 756694357796782104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911309471) (lf 1008922874427998292) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 7527172404258653405242) (lf 794719) (lf 794719)) (node (lf 1121531563521933528) (lf 747687702123823140) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1105927) (lf 3227913) (lf 1062953972912341052) (lf 1105927)) (node (lf 97318121808009) (lf 138551552737404) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 7084306415907579953182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 936830091924209684) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1679533) (lf 3260741) (lf 1679533) (lf 1679533)) (node (lf 11879686313) (lf 1008919579315667022) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595529) (lf 9297996775047603634216) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 1099008065611399276) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691241495) (lf 3252619) (lf 3691241495) (lf 3691241495)) (node (lf 8120705065) (lf 131952939237488) (lf 8120705065) (lf 8120705065)) (node (lf 8120901705) (lf 1080980470345105492) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867123) (lf 936838893184614436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 123705863905425) (lf 1080953530968047640) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744801) (lf 7084306412609045069848) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214430625952) (lf 9150485886046581620800) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 16846315707) (lf 1071946878650122276) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9740061028098481635332) (lf 3178789) (lf 1099008059235991612) (lf 9740061028098481635332)) (node (lf 15772000427) (lf 900822190994817082) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710789) (lf 8264961087021922041886) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899593) (lf 950352991003951142) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671480967) (lf 3457359) (lf 10671480967) (lf 10671480967)) (node (lf 132504104607889) (lf 1135043458626453624) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855378520966094717072) (lf 8265096200508301541416) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974511) (lf 7674638242969750470664) (lf 1974511) (lf 1974511))) (node (node (lf 7969714099905612644488) (lf 89620399390744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178115550791936065562) (lf 927843787484020794) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1007691) (lf 9297996782744185028662) (lf 1007691) (lf 1007691)) (node (lf 139104933028053) (lf 107762877497404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11611218085) (lf 918841536971112478) (lf 11611218085) (lf 11611218085)) (node (lf 55531042086981) (lf 1080958478770372632) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 9298276011418640646208) (lf 1892547) (lf 1892547)) (node (lf 17249034479) (lf 1062940778772791334) (lf 17249034479) (lf 17249034479))))) (node (node (node (node (lf 1204357) (lf 17248952545) (lf 801737494722134064) (lf 1204357)) (node (lf 127005875298439) (lf 954870334661230632) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512007) (lf 7600923333064909127704) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 9298240000213807661152) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3260721) (lf 9003074085033454960744) (lf 7379382255801213173892)) (node (lf 12819243175) (lf 1080969471201902627) (lf 12819243175) (lf 12819243175)) (node (lf 61028331806735) (lf 8855446048566051340318) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 950367285326413872) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 16376021140) (lf 900806796556959774) (lf 16376021140) (lf 16376021140)) (node (lf 729159) (lf 864793394579767354) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 87970460172302) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1810581) (lf 113262785069134) (lf 1810581) (lf 1810581)) (node (lf 34638576148511) (lf 1135017066924834888) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 8855364996966898057270) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 1062963872007028816) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 8781587024572645507120) (lf 2483200005)) (node (lf 7046766629) (lf 112161730093132) (lf 7046766629) (lf 7046766629)) (node (lf 99135754527527676485861384) (lf 8265069170114444247064) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 950356287928270862) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611021451) (lf 3309885) (lf 11611021451) (lf 11611021451)) (node (lf 1071961176731369638) (lf 1117002671837872200) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412365) (lf 7084369471799921393704) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788193594314358860) (lf 129749620613180) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14295441557) (lf 3244399) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974220161190) (lf 1008898685172187176) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023623) (lf 918844286689706056) (lf 2023623) (lf 2023623)) (node (lf 132506789224625) (lf 1153018271562596372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15100813471) (lf 819744752580083736) (lf 15100813471) (lf 15100813471)) (node (lf 12819325087) (lf 1080987065535823968) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 9298059835337991585850) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615731) (lf 765702100633337892) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2617368583) (lf 3195157) (lf 1062957271447273532) (lf 2617368583)) (node (lf 792726454291169416) (lf 900819991971561526) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443753096) (lf 837764099294576670) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 1098994317488193556) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43432789794823) (lf 3408201) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953460905) (lf 1008922875703066708) (lf 12953460905) (lf 12953460905)) (node (lf 132505178595473) (lf 7822284270745919422504) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298226494919463764140) (lf 666607515668217864) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12282175639) (lf 3506553) (lf 12282175639) (lf 12282175639)) (node (lf 1405189058732671016) (lf 864791193677463606) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 14564368585) (lf 1117015864433901664) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867093) (lf 855777398426681386) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 303139) (lf 1135014318682636312) (lf 303139) (lf 303139)) (node (lf 140750441922720) (lf 8264898033328603856920) (lf 140750441922720) (lf 140750441922720)) (node (lf 942181) (lf 8855355995265201438784) (lf 942181) (lf 942181)) (node (lf 14020088513050675347516) (lf 7674728330355460833316) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9740205152083657170948) (lf 3309861) (lf 8560226103384309628990) (lf 9740205152083657170948)) (node (lf 15772115115) (lf 927848738104918074) (lf 15772115115) (lf 15772115115)) (node (lf 12249052440094493458500) (lf 8264979101420431556638) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803241) (lf 1044951123167608870) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600770206283894702214) (lf 3424597) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289920815357227327522) (lf 819738704729260056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 696403) (lf 8855446054063609479208) (lf 696403) (lf 696403)) (node (lf 16040911055) (lf 1044909887320457224) (lf 16040911055) (lf 16040911055))) (node (node (lf 972865490711117960) (lf 92369916657704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 138001260109995) (lf 1116994971833925690) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 7822284278442500816950) (lf 1810643) (lf 1810643)) (node (lf 16712114389) (lf 130852622024764) (lf 16712114389) (lf 16712114389))) (node (node (lf 15369347237) (lf 1080953531370700830) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 7084369463003828371480) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 8265069196502723313736) (lf 1925283) (lf 1925283)) (node (lf 17248936127) (lf 8560172046994641551398) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 855780690384879664) (lf 1204359)) (node (lf 2751782949) (lf 1116999921246863400) (lf 2751782949) (lf 2751782949)) (node (lf 57729259987013) (lf 9150449835259330035736) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 950356287525617672) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399556) (lf 3227955) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040583345) (lf 1116998271643877440) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 819749701456150568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 140751649767472) (lf 16040943819) (lf 16040943819))) (node (node (lf 46730922074131) (lf 3178857) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 1008893187614048286) (lf 1499191) (lf 1499191)) (node (lf 778311) (lf 1008908582655885370) (lf 778311) (lf 778311)) (node (lf 141303419363561) (lf 1071934784022216718) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960982613777399830) (lf 123158389719136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 1080976070419546188) (lf 12953575611) (lf 12953575611)) (node (lf 16980386013) (lf 9298239977124063477814) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164312) (lf 1099005863165591656) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1044932977064640562) (lf 10000343173)) (node (lf 57727649128457) (lf 116561320181844) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147913) (lf 9150539907251877609496) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 1062965520066510862) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187973) (lf 3408193) (lf 1187973) (lf 1187973)) (node (lf 1071961176328683662) (lf 954875282128011340) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192783) (lf 9150404808059149271080) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 1062965523287736382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408773) (lf 3457393) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 100067102031926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1135017068803883080) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 1062930883168141332) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 123708011454623) (lf 900809545872900120) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564831) (lf 1135039057157390448) (lf 1564831) (lf 1564831)) (node (lf 1585320401457315920) (lf 8855364999165921312826) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8255266875) (lf 1153018272636338212) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13355786375) (lf 3326229) (lf 1062963868517138492) (lf 13355786375)) (node (lf 1044931881915941000) (lf 927848737836482614) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5167996939) (lf 954857689606422558) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 116011631378500) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87420906365063) (lf 3375437) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174817457) (lf 1117009268907638868) (lf 16174817457) (lf 16174817457)) (node (lf 123709085556881) (lf 9298023796645367906344) (lf 123709085556881) (lf 123709085556881)) (node (lf 1648379043718709350) (lf 1062937482117349384) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 12282224791) (lf 3391869) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399027) (lf 954863186225037366) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711950553) (lf 1135043457082949752) (lf 16711950553) (lf 16711950553)) (node (lf 13724918087124272316500) (lf 96767761154096) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1351843) (lf 107213927727134) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 819749700382408728) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 8265096213702441074752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 7231889380094826070054) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 92919001325703) (lf 3227943) (lf 8707800059272789360708) (lf 92919001325703)) (node (lf 11611234469) (lf 1116999922454822970) (lf 11611234469) (lf 11611234469)) (node (lf 14027432139) (lf 7822284265248361283614) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052579048063144) (lf 950357389318963242) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940559) (lf 3408215) (lf 14026940559) (lf 14026940559)) (node (lf 12282388627) (lf 918817896531591192) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 9298239969427482083368) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 7674701293364533772296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 100066498052150) (lf 1269907) (lf 1269907)) (node (lf 1126004372998013082) (lf 927847086018904128) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728715) (lf 7527172402059630149686) (lf 1728715) (lf 1728715)) (node (lf 16443547861) (lf 936853186835775550) (lf 16443547861) (lf 16443547861))) (node (node (lf 10847144912192706764834) (lf 1134996726899245086) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412670172896167502018) (lf 8264961083723387158552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 8265096218100487585864) (lf 1876069) (lf 1876069)) (node (lf 140754267586798) (lf 1153018273038991402) (lf 140754267586798) (lf 140754267586798)))))) (node (node (node (node (node (lf 155653) (lf 17249050873) (lf 140748897353770) (lf 155653)) (node (lf 11342766215) (lf 878301994170105896) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 7379535382582227583000) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9298276015816687157320) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3244331) (lf 1153051260133146692) (lf 110511187370117)) (node (lf 15906250925) (lf 918839888039215168) (lf 15906250925) (lf 15906250925)) (node (lf 14832771277) (lf 8855337962174994251806) (lf 14832771277) (lf 14832771277)) (node (lf 1925227) (lf 1044951123436044330) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 3318163) (lf 11879587985) (lf 11879587985)) (node (lf 8929061901273685835922) (lf 1116976280136253464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 918834391085056054) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 8707800026287440527368) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550660251) (lf 107214867136570) (lf 12550660251) (lf 12550660251)) (node (lf 1423205656265465914) (lf 1135012668878323776) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056347) (lf 9150485880549023481910) (lf 2056347) (lf 2056347)) (node (lf 16712130791) (lf 140750240350270) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 141303956250849) (lf 140749300006960) (lf 1597579)) (node (lf 57727649128487) (lf 107214867365946) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745221) (lf 8855337958876459368472) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 950373879711924232) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1400971) (lf 3309881) (lf 1400971) (lf 1400971)) (node (lf 12819193999) (lf 927851485340483656) (lf 12819193999) (lf 12819193999)) (node (lf 1071971074416656582) (lf 927836092513239080) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727060930667) (lf 1062965522482430002) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243039678253408260) (lf 3178861) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 3691307031) (lf 819747500822282280) (lf 3691307031) (lf 3691307031)) (node (lf 1777875) (lf 918839888643194944) (lf 1777875) (lf 1777875)) (node (lf 141303419347177) (lf 1044923084413141012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 855771900802187414) (lf 138549405024380) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1581247) (lf 1080977169931173966) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 8855301948771138011194) (lf 16980353229) (lf 16980353229)) (node (lf 9445854497302812360920) (lf 6272640672762163413028) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1613957) (lf 3383707) (lf 8560226096787239862322) (lf 1613957)) (node (lf 97318121824393) (lf 136350985904248) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311039013001) (lf 9298239960631389061144) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642341) (lf 950356288330924052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1417349) (lf 3178821) (lf 1417349) (lf 1417349)) (node (lf 167133284016168) (lf 1135019267223158860) (lf 167133284016168) (lf 167133284016168)) (node (lf 114912858317001) (lf 7600896320263237877800) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127590605) (lf 1098994321514725456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691192343) (lf 3228021) (lf 3691192343) (lf 3691192343)) (node (lf 8120623145) (lf 113261241565262) (lf 8120623145) (lf 8120623145)) (node (lf 6510288969) (lf 1135019267827138636) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 1153035863748902932) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100813457) (lf 927848735823216664) (lf 15100813457) (lf 15100813457)) (node (lf 4362575921) (lf 774711505085333528) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214430691536) (lf 7600959383852160712768) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 2056435) (lf 936838887815741476) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122313) (lf 3473695) (lf 1099005860212703292) (lf 1122313)) (node (lf 10994736881380117200906) (lf 1116999922186387510) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634004080183119200394) (lf 7084369466302363254814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 17181597856) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10671480971) (lf 3359055) (lf 10671480971) (lf 10671480971)) (node (lf 106114751733905) (lf 1117024662070427760) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353681) (lf 8265060171711282511912) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194347) (lf 7674593206973476683784) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893641) (lf 3383707) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115755) (lf 864793392700719162) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187708924056) (lf 8264979114614571089974) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980549875) (lf 855781796473192498) (lf 16980549875) (lf 16980549875))) (node (node (lf 1315106069458231330) (lf 878307491057238046) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663171) (lf 927836091439497240) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 9298167925027583557696) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703836) (lf 855775192826740774) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018097) (lf 7674728333653995716650) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 900827139132686376) (lf 12282290311) (lf 12282290311)) (node (lf 5302181895) (lf 8855274908481676066840) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 9150593983432754987092) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 3178801) (lf 1153049061915164752) (lf 110512261177481)) (node (lf 12819243179) (lf 954870336271843392) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898132676) (lf 8265096195010743402526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 140751649718314) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (node (lf 16443023509) (lf 819742003264143390) (lf 16443023509) (lf 16443023509)) (node (lf 9003002018649834406036) (lf 1080963977670688822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 1153049057083326472) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269909) (lf 109964250185800) (lf 1269909) (lf 1269909)) (node (lf 35738356244535) (lf 1008916277358231624) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 8855355989767643299894) (lf 6510321741) (lf 6510321741)) (node (lf 2023655) (lf 1071964474192019524) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1153025970023153712) (lf 1409359877)) (node (lf 26940786647049) (lf 107215270019136) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 8265060162915189489688) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 140751649439752) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3195197) (lf 13624270987) (lf 13624270987)) (node (lf 16040583335) (lf 1080973872671359048) (lf 16040583335) (lf 16040583335)) (node (lf 1071970524325265550) (lf 1116987276863143976) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13429788193594314408036) (lf 127557509644348) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14295408787) (lf 3309933) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 918826692624613416) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728711) (lf 1080969475228827712) (lf 1728711) (lf 1728711)) (node (lf 132507057660081) (lf 7674584206371291693076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805829785) (lf 878294296514854936) (lf 10805829785) (lf 10805829785)) (node (lf 12819325111) (lf 1080980468466057300) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 7600959380553625829434) (lf 778319) (lf 778319)) (node (lf 1153058410315186392) (lf 8560036937906308562980) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 1071961172301299772) (lf 1006706695)) (node (lf 128104984289445) (lf 837769597188259894) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 8264898036627138740254) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 950373880517230612) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891648376964) (lf 3293509) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 12953460909) (lf 1080977173353726030) (lf 12953460909) (lf 12953460909)) (node (lf 114912858284177) (lf 7379562412976084877352) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167084) (lf 140753326932051) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893331) (lf 3408249) (lf 10268893331) (lf 10268893331)) (node (lf 8120705049) (lf 136350985748600) (lf 8120705049) (lf 8120705049)) (node (lf 5973286937) (lf 1117009267364134996) (lf 5973286937) (lf 5973286937)) (node (lf 66528306159701) (lf 936839992696242214) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 123708011454617) (lf 1080971123154092056) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 7379454317788934766616) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214162190496) (lf 9298059838636526469184) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 2072701) (lf 140748494700580) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152082650513412) (lf 3195173) (lf 140753326932028) (lf 9740205152082650513412)) (node (lf 102815948431499) (lf 900827140340645946) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162629) (lf 8855256897381701435422) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 950357389050527782) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124955783) (lf 3490127) (lf 113810124955783) (lf 113810124955783)) (node (lf 8855301943827363070096) (lf 711652313672171544) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855446076609906966672) (lf 8855392010868080934952) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194319) (lf 1153018270757289992) (lf 16175194319) (lf 16175194319))) (node (node (lf 972865490711134356) (lf 107212585435160) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94905178124557991190806554) (lf 954865385248292922) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 614427) (lf 7379562420672666271798) (lf 614427) (lf 614427)) (node (lf 16980582645) (lf 114359947362364) (lf 16980582645) (lf 16980582645))) (node (node (lf 11342749829) (lf 927848736225869854) (lf 11342749829) (lf 11342749829)) (node (lf 97926681079912863791333380) (lf 1116987275789402136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 7600977402648716738632) (lf 1892515) (lf 1892515)) (node (lf 17249034431) (lf 1071947978161750054) (lf 17249034431) (lf 17249034431))))) (node (node (node (node (lf 1335429) (lf 17248952513) (lf 7010564485504485965872) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1008898686447255592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 7822284261949826400280) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 9298276029010826690656) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 3326257) (lf 1153051262549065832) (lf 7379454313395251101828)) (node (lf 11879637135) (lf 1080969474624847936) (lf 11879637135) (lf 11879637135)) (node (lf 43435743043599) (lf 9298167906335885885470) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 950373882396278832) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 134152365310100) (lf 918821195066474526) (lf 134152365310100) (lf 134152365310100)) (node (lf 729111) (lf 900822191598796858) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 738668408241160206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120957017735316) (lf 116559172468820) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691405495) (lf 927853683088670796) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369933) (lf 8265096208204882935862) (lf 8389369933) (lf 8389369933)) (node (lf 8121147509) (lf 1098992669026058320) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 1153035865627951152) (lf 4630683653)) (node (lf 57727112224777) (lf 112163273670732) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 8855364980474223640600) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 116008006680590) (lf 15638257831) (lf 15638257831))) (node (node (lf 1417355) (lf 3326269) (lf 1417355) (lf 1417355)) (node (lf 1071953479747289230) (lf 1135017068199903304) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434573) (lf 7379517376979811090472) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 130856044576828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268876933) (lf 3285391) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220161174) (lf 1080956279210246184) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1630359) (lf 954873083708735560) (lf 1630359) (lf 1630359)) (node (lf 141303419117745) (lf 7674647256766074994708) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88521357598865) (lf 878301993096364056) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819292319) (lf 1117015862554853472) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 8265060181606887161914) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615723) (lf 6567833613938326896676) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 9597689991) (lf 3227925) (lf 1071964470836232252) (lf 9597689991)) (node (lf 1044931881915957412) (lf 900827140072210486) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663051) (lf 864785697058848798) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 116009886548010) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1216014781350232070) (lf 3424585) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11879653521) (lf 1008922877850550356) (lf 11879653521) (lf 11879653521)) (node (lf 123709085556937) (lf 8265006128515753967656) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 7674512142180183867400) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 1405189058061467672) (lf 900819990696493110) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 16711885013) (lf 1135030262943416416) (lf 16711885013) (lf 16711885013)) (node (lf 66528306045013) (lf 1098971778305130538) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 319523) (lf 756694358199435294) (lf 319523) (lf 319523)) (node (lf 1153027620231053472) (lf 8855193843688383250456) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 876647) (lf 9150503900445091135552) (lf 876647) (lf 876647)) (node (lf 14020088513050675216444) (lf 8560226089090658467876) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 84122371432583) (lf 3326245) (lf 9003074061943710777406) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 954870335869190202) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124497688531386436) (lf 9150422816960100646942) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789159081) (lf 1062965521677123622) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731956873) (lf 3473749) (lf 9731956873) (lf 9731956873)) (node (lf 11289920813158002606098) (lf 837753103238774808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745107) (lf 9150593959243499175976) (lf 1745107) (lf 1745107)) (node (lf 1958119) (lf 1062924286098374664) (lf 1958119) (lf 1958119))) (node (node (lf 1269787) (lf 107213659177000) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1135009370343440442) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810635) (lf 8855301946572114755638) (lf 1810635) (lf 1810635)) (node (lf 139104664461525) (lf 134151156957244) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412490009117514285188) (lf 1080971123556745246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 7379517368183718068248) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 8855365006862502707272) (lf 1990851) (lf 1990851)) (node (lf 16846348479) (lf 8560226090190170095654) (lf 16846348479) (lf 16846348479))))) (node (node (node (node (lf 1335431) (lf 141304224751809) (lf 936845484885508144) (lf 1335431)) (node (lf 22542605918217) (lf 1135014319756378152) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9298023787849274884120) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 950357387037261832) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3277107) (lf 2885804043) (lf 2885804043)) (node (lf 16040468623) (lf 1116999922857476160) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929432590) (lf 837764099965665320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 116010422599730) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074117) (lf 3211625) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228309043) (lf 1080950781652107294) (lf 4228309043) (lf 4228309043)) (node (lf 974919) (lf 1080966176693944378) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 140747018305550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399822) (lf 131952335257712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 1117004867438575692) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 9298276005921082507318) (lf 1843421) (lf 1843421)) (node (lf 136905775554793) (lf 140753058922600) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 1062947375842558002) (lf 11074084997)) (node (lf 7046766601) (lf 123156846370912) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035269) (lf 9298113859841822457880) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1098994317085540366) (lf 1908841) (lf 1908841))) (node (node (lf 11611021445) (lf 3440961) (lf 11611021445) (lf 11611021445)) (node (lf 1450033) (lf 954875284275494988) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 9297978760649094119464) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 950373883738456132) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1745045) (lf 3482023) (lf 1745045) (lf 1745045)) (node (lf 4362526761) (lf 102266125287482) (lf 4362526761) (lf 4362526761)) (node (lf 6510288981) (lf 927853684967718988) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107209818288) (lf 8560226080294565445652) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805780625) (lf 900827138058944536) (lf 10805780625) (lf 10805780625)) (node (lf 1581121) (lf 1135043455203901560) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 8855392020763685584954) (lf 141302345441489) (lf 141302345441489)) (node (lf 2072827) (lf 801730897652367396) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 1071971067906097212) (lf 11208351879)) (node (lf 1400875) (lf 954870335600754742) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1008900885134966814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404841) (lf 129753110380627) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956871) (lf 3391821) (lf 9731956871) (lf 9731956871)) (node (lf 106114751766697) (lf 1135023667417153620) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178579089) (lf 7527172394363048755240) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503521126143666995278) (lf 140748226887688) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282159239) (lf 3416479) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 1008906381753581622) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 7084387493895012302902) (lf 15101272217) (lf 15101272217)) (node (lf 13724936101522781798484) (lf 855780696961564720) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1368227) (lf 819744752982736926) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 837764098891923480) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8855392024062220468288) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 8560054953404329705510) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 110511187370119) (lf 3260711) (lf 9002947964452679057476) (lf 110511187370119)) (node (lf 130303739125925) (lf 1135009371618508858) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980293) (lf 8855301933377975222302) (lf 13758980293) (lf 13758980293)) (node (lf 8855486620552901755048) (lf 116009885728810) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114908697059465) (lf 3424599) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 927825095786348568) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 9298275998224501112872) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 7674728314962298044424) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 107214598701110) (lf 1269899) (lf 1269899)) (node (lf 1126002723126591642) (lf 954868683783176256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 7600959378354602573878) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513108) (lf 1044939577892864062) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10847144904496058220550) (lf 1135014319085289502) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7822338331541218279556) (lf 8855256894083166552088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 8855392028460266979400) (lf 7315726437) (lf 7315726437)) (node (lf 140754267586750) (lf 8560090984400371990570) (lf 140754267586750) (lf 140754267586750)))))) (node (node (node (node (node (lf 90119) (lf 17249050865) (lf 8560145027595900534826) (lf 90119)) (node (lf 15503532199) (lf 837761900606865448) (lf 15503532199) (lf 15503532199)) (node (lf 5302198343) (lf 7527109335172172431384) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 8855392030659290234956) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111941) (lf 3260715) (lf 1153055658179723332) (lf 110512261111941)) (node (lf 15906218149) (lf 918841539252813888) (lf 15906218149) (lf 15906218149)) (node (lf 15906513101) (lf 9150485867354883948574) (lf 15906513101) (lf 15906513101)) (node (lf 7449976939) (lf 1062965521945559082) (lf 7449976939) (lf 7449976939))) (node (node (lf 14027071633) (lf 3375457) (lf 14027071633) (lf 14027071633)) (node (lf 12013838485) (lf 1134990678645768216) (lf 12013838485) (lf 12013838485)) (node (lf 134704470204565) (lf 927841590339813430) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695761) (lf 8781587002582412951560) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627475) (lf 105564056191040) (lf 12550627475) (lf 12550627475)) (node (lf 173731159187514) (lf 918844284810657864) (lf 173731159187514) (lf 173731159187514)) (node (lf 1126020867216195738) (lf 9298059833138968330294) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 16712130743) (lf 936856485370658884) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597587) (lf 141303956119745) (lf 7231979457584931782704) (lf 1597587)) (node (lf 2751782921) (lf 105564659515427) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 9150485864056349065240) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 936823495659749384) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3359035) (lf 1663115) (lf 1663115)) (node (lf 16040583339) (lf 927851487487967304) (lf 16040583339) (lf 16040583339)) (node (lf 936862535504150670) (lf 954857690277511208) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129722712141) (lf 1098994319501459506) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10268876947) (lf 3195245) (lf 10268876947) (lf 10268876947)) (node (lf 7986405415) (lf 837761899331797032) (lf 7986405415) (lf 7986405415)) (node (lf 1777863) (lf 927847087897952320) (lf 1777863) (lf 1777863)) (node (lf 132507057856689) (lf 1062937482922655764) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 855771900802187406) (lf 138551552508028) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953575583) (lf 1117005966950203470) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 9150449853951027707962) (lf 1810637) (lf 1810637)) (node (lf 1153058410315284712) (lf 6494001601647080685604) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 936853181466918972) (lf 11074183301)) (node (lf 128104984289447) (lf 136352529481848) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 774711505487986718) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 950357387842568212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1679493) (lf 3195205) (lf 1679493) (lf 1679493)) (node (lf 167133284139057) (lf 1135019269370642508) (lf 167133284139057) (lf 167133284139057)) (node (lf 123709085573325) (lf 8264979106917989695528) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127590573) (lf 1062977069569114216) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563219) (lf 3277173) (lf 2080563219) (lf 2080563219)) (node (lf 8120623129) (lf 116559776448596) (lf 8120623129) (lf 8120623129)) (node (lf 8120967257) (lf 1135020367338766414) (lf 8120967257) (lf 8120967257)) (node (lf 9224480056519836713138) (lf 1153049057888632852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075617) (lf 954870333587488792) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047702576) (lf 6715371531134182948888) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013430876934635680) (lf 8265042170506912530496) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 2056427) (lf 1044925280483246116) (lf 2056427) (lf 2056427)))) (node (node (node (lf 40133852209157) (lf 3490079) (lf 140753058463804) (lf 40133852209157)) (node (lf 12550774955) (lf 1135014320695902262) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 7379517371482252951582) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 950352990869733412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113810124955787) (lf 3408207) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607913) (lf 1135039058432458864) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855446076609906966728) (lf 8855355982071061905448) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194343) (lf 7674611221371986198536) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573011789929414664) (lf 136352529055779) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550665754) (lf 900822189719748666) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761931) (lf 8855274924974350483510) (lf 761931) (lf 761931)) (node (lf 16443662549) (lf 140749435043890) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773348921001831055364) (lf 900809546275553310) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 954857689203769368) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9150666030031676768320) (lf 1925351) (lf 1925351)) (node (lf 1153060609204256988) (lf 936839987327369254) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1106053) (lf 17249018081) (lf 9003074050948594499626) (lf 1106053)) (node (lf 15503646887) (lf 918841537642201128) (lf 15503646887) (lf 15503646887)) (node (lf 13893181639) (lf 9150422813661565763608) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 9298239993616737894484) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3211569) (lf 9003074071839315427408) (lf 110512261243017)) (node (lf 11879669903) (lf 1008911880586788928) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 8855392005370522796062) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 950357389721616432) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (node (lf 11946721428) (lf 837756401773658142) (lf 11946721428) (lf 11946721428)) (node (lf 9002984002601856041108) (lf 1116992774689718326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510795824) (lf 1153051256106614792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1319061) (lf 112161125957708) (lf 1319061) (lf 1319061)) (node (lf 35738356244511) (lf 1080973871396290632) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389402717) (lf 9298077847537477845046) (lf 8389402717) (lf 8389402717)) (node (lf 2023607) (lf 140750643003460) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 57727649128485) (lf 109962706837576) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 8855355973274968883224) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 950340894765252622) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3244349) (lf 13624500363) (lf 13624500363)) (node (lf 16040583311) (lf 1080973874818842696) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 1135001675372658728) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144652) (lf 129749620514876) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268876933) (lf 3342701) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322663) (lf 927833891879370792) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 1116998272247857216) (lf 2023635) (lf 2023635)) (node (lf 141303419314385) (lf 7674593213570546450452) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805829777) (lf 94568939978776) (lf 10805829777) (lf 10805829777)) (node (lf 12819325087) (lf 1117009265485086804) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 8855337977568157040698) (lf 778271) (lf 778271)) (node (lf 1153058410180968664) (lf 1153012775078117412) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 2617319431) (lf 3293455) (lf 140750239547452) (lf 2617319431)) (node (lf 128104447385737) (lf 878304194132918326) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 8855193846986918133790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 1044951121959649300) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 1117005970372755534) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 7527136365566029725736) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 140753864646772) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (node (lf 8120508441) (lf 138550009004156) (lf 8120508441) (lf 8120508441)) (node (lf 8120901657) (lf 1135023665873649748) (lf 8120901657) (lf 8120901657)) (node (lf 68727329415253) (lf 801734202898137130) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 123708011454609) (lf 1116999920173121560) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624206496) (lf 7527028270378879615000) (lf 106115624206496) (lf 106115624206496)) (node (lf 843877) (lf 7822338327135587500096) (lf 843877) (lf 843877)) (node (lf 68727329366077) (lf 8560145024297365651492) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 79791760605869319544422404) (lf 3227941) (lf 140753461166140) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 918836589504331834) (lf 129205167038635) (lf 129205167038635)) (node (lf 59929625468997) (lf 9150404802561591132190) (lf 59929625468997) (lf 59929625468997)) (node (lf 128108474212521) (lf 116009617293350) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892706439) (lf 3375445) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 756688309945958424) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 9150539916047970631720) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040943823) (lf 7674647250169005228040) (lf 16040943823) (lf 16040943823))) (node (node (lf 972861642219094152) (lf 89620802043934) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276715) (lf 1008908580776837178) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 7527136373262611120182) (lf 1007643) (lf 1007643)) (node (lf 136905641205973) (lf 127554087092284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15369314469) (lf 954870333990141982) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115941660810297348) (lf 1135001674298916888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 8855355999663247949896) (lf 1990891) (lf 1990891)) (node (lf 17249001711) (lf 140748628918310) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1597573) (lf 17248821441) (lf 8560090987698906873904) (lf 1597573)) (node (lf 1384489) (lf 1008913530189774888) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 8265006119719660945432) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 950350789967396872) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 3162419) (lf 1153055660595642472) (lf 7379454317793297612932)) (node (lf 16040468647) (lf 1080969471201927232) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 9298239963929923944478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1062965522348212272) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152365310100) (lf 927828394321231902) (lf 134152365310100) (lf 134152365310100)) (node (lf 680007) (lf 918836590108311610) (lf 680007) (lf 680007)) (node (lf 141303419363565) (lf 747675607495917582) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302559) (lf 116561319952468) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 954875280852942924) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 8855392018564662329398) (lf 15101305045) (lf 15101305045)) (node (lf 8121147497) (lf 140751448309840) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 1153051258790969392) (lf 4630814725)) (node (lf 3288670217) (lf 113262785298510) (lf 3288670217) (lf 3288670217)) (node (lf 110514274869385) (lf 8265096191712208519192) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 950367283044712462) (lf 16577781927) (lf 16577781927))) (node (node (lf 1679499) (lf 3350935) (lf 1679499) (lf 1679499)) (node (lf 1071961176731369614) (lf 1135017070347386952) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412361) (lf 7822239234749645635624) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873069) (lf 134154579509308) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295441557) (lf 3342703) (lf 14295441557) (lf 14295441557)) (node (lf 1107986125593821334) (lf 1116985076229275688) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023575) (lf 1080973873275338824) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014928) (lf 882786895388966932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 106113677910161) (lf 837759151089598488) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564855) (lf 1135030261064368224) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348696) (lf 8855355991966666555450) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8389615675) (lf 792723698397610020) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 1098986069003108412) (lf 10134560903)) (node (lf 1044928033423917192) (lf 918834390481076278) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 900814494077878302) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 116010289201200) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 87420906365067) (lf 3457353) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686377) (lf 1080980469741125716) (lf 16174686377) (lf 16174686377)) (node (lf 114912724066449) (lf 8855301938875533361192) (lf 114912724066449) (lf 114912724066449)) (node (lf 1957999) (lf 87970057519112) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 3219847) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058732556312) (lf 918834389206007862) (lf 1405189058732556312) (lf 1405189058732556312)) (node (lf 14564368537) (lf 1117024660526923888) (lf 14564368537) (lf 14564368537)) (node (lf 68727329300565) (lf 140748898172970) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 352291) (lf 878294296917508126) (lf 352291) (lf 352291)) (node (lf 1153027620231053472) (lf 9150341748868272947224) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 942183) (lf 9298077853035035983936) (lf 942183) (lf 942183)) (node (lf 14020088513050138345532) (lf 765703200144965670) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 92918464454791) (lf 3162407) (lf 1153051259730493502) (lf 92918464454791)) (node (lf 11879686315) (lf 1008913531397734458) (lf 11879686315) (lf 11879686315)) (node (lf 12249124504285802504266) (lf 7379562407478526738462) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835670185) (lf 1098994318696153126) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10805715087) (lf 3490133) (lf 10805715087) (lf 10805715087)) (node (lf 11289920815357025861650) (lf 864774701003046936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728707) (lf 9298167911833444024360) (lf 1728707) (lf 1728707)) (node (lf 1958095) (lf 1071931485487333384) (lf 1958095) (lf 1958095))) (node (node (lf 3959676955) (lf 11544060048) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 900825488254632000) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056413) (lf 9150449851752004452406) (lf 2056413) (lf 2056413)) (node (lf 16980549861) (lf 17181179964) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368103) (lf 1116982328389730334) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 7527091320773662916632) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 9150512912042392404040) (lf 1597603) (lf 1597603)) (node (lf 16846282943) (lf 9003074048749571244070) (lf 16846282943) (lf 16846282943))))) (node (node (node (node (lf 1597575) (lf 141304224686305) (lf 1044931877553012784) (lf 1597575)) (node (lf 57727112241189) (lf 100067102187574) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 7527172385566955733016) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 116007604027400) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033287691) (lf 3178809) (lf 5033287691) (lf 5033287691)) (node (lf 12819194023) (lf 1135014321366990912) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967755) (lf 864785697729937448) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 950367285460631602) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243006692703223812) (lf 3228009) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3691405351) (lf 1116979578671136798) (lf 3691405351) (lf 3691405351)) (node (lf 581655) (lf 1116994973712973882) (lf 581655) (lf 581655)) (node (lf 132507192074417) (lf 792721505279934484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777367054) (lf 131954482741360) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691372703) (lf 1135019265948090444) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 7379562422871689527354) (lf 14832804045) (lf 14832804045)) (node (lf 141303956300009) (lf 1099008062188847212) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 8560145031993947045938) (lf 13221568645)) (node (lf 97318121824421) (lf 123158389948512) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 8855446045267516456984) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 87970863013908) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1417361) (lf 3506497) (lf 1417361) (lf 1417361)) (node (lf 62126769446953) (lf 1008918479804039244) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 7084387486198430908456) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 1062965523690389572) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408773) (lf 3506545) (lf 14295408773) (lf 14295408773)) (node (lf 4362526745) (lf 105564660170816) (lf 4362526745) (lf 4362526745)) (node (lf 5973385289) (lf 954875282731991116) (lf 5973385289) (lf 5973385289)) (node (lf 9445818463007429755056) (lf 8707800032884510294036) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12953329817) (lf 918823944382414872) (lf 12953329817) (lf 12953329817)) (node (lf 4362592317) (lf 774706007527112728) (lf 4362592317) (lf 4362592317)) (node (lf 123709622460577) (lf 9150593969139103825978) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980599027) (lf 7010564478907416199204) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 1098992666072973372) (lf 11208417415)) (node (lf 1342104577679573002) (lf 1008913531129298998) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13893214411) (lf 1080958479173025822) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 129756533358700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671497359) (lf 3440973) (lf 10671497359) (lf 10671497359)) (node (lf 97318390276241) (lf 1080987068958376032) (lf 97318390276241) (lf 97318390276241)) (node (lf 132506252353737) (lf 8265042157312772997160) (lf 132506252353737) (lf 132506252353737)) (node (lf 1648379043718709326) (lf 738665109706276872) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 67624193466427) (lf 1080963975791640630) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711885001) (lf 7379535399074901999670) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250566740) (lf 1044931881311469616) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1400995) (lf 878301993499017246) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 864785696656195608) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 9150539929242110165056) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975724) (lf 792724797909237798) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 84122371432581) (lf 3326247) (lf 1153035866970128452) (lf 84122371432581)) (node (lf 15906218155) (lf 1135014320964337722) (lf 15906218155) (lf 15906218155)) (node (lf 15906480331) (lf 9150449838557864919070) (lf 15906480331) (lf 15906480331)) (node (lf 9150634525732254580904) (lf 950363986388828202) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805715081) (lf 3359067) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 954846693550620696) (lf 12550824083) (lf 12550824083)) (node (lf 64327135043605) (lf 837769597792239670) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 8707745983091911983112) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1532059) (lf 102264245534755) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 1008911879311720512) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 7822320307239519846454) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1062953976402378814) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 94569275613224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9150404799263056248856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 9298113886230101524552) (lf 7852597349) (lf 7852597349)) (node (lf 140754267521214) (lf 8707664936990316838954) (lf 140754267521214) (lf 140754267521214)))))))
set_option maxRecDepth 524288 in
private def p32369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448631a81231e123bc478287cf0c0a075c00486f9213e19ec3c9875f128220b4440884506ba0ab477d511f82463c247788f050f9e181434680091dd6447c37c8709213e3c0c317867b0f261d7c4a28835115e0e2288fc6ad0586446e88e89268e7f00247758ef1078a048c78481db03ea185c30e8f031e0a1c2411c87cf1956327c65788210e7d048e091827b223544764ab888ea237188488cc1db221d048e31081db221e3b9c0eb80091dd63bc40918845110220b44559117878a0e02091cee706c2048a88acf0722230abc768492f907e24ba884c95510ed441e31787a10cf543d638b8f0a9c4f20d443d49198bb620fc48c4e238d1a0982474c87712aa2232109c5f90052084c2fc80290f2222860ae8338913f223416248538fb63c2a422c2610d1a0a1c782484190f21cae4ab8882801300248848009108a2104395484583ae106a420c41b106f0d74778472ba20e0a04004823f21fa3bf43958f0903b6010c0fa86170c3a3c0c78287991de23b5427f860b077e1f3c3af8945106a22bc1c2472ba20e3b541848eef1de2043c1ad831d077e0bc4371c6e3112d106e1458ee6801300247784327821e0bc2004c41b1df60024784832706b6048a193cee508363bec1938ee7077e0c8c0ea8291051e3c1c768862d00a6080443b86e3905a11be4558380864f0a0420d8efb1dca0c8c0048f090c4207548838ed503b60d7402181f5042e09341848f031dde18ac087832688a74434455441b808600247848ef1051a3b9c3108ee503aa441c76a828103b607d410b824d06123c0c777862b021e0c7c1b0832785e22264418887903f50c9644b8955113d048e1848eee80133b9414081db0012048c781824d2221048e14083231df63bc40ea862b0452048c3e687cf1e0a3c2c30e872b0d9a1a1434b8ee705323b4404e90f510f220c44418262824708a431587990bfe441c76a81230ca61064229875f128220b443b87990bfe441c76a82290c56048c329841908a61d7c4a388371196193c193832510a6109420d8efc884b0f84024862307fd106e8838ed50832114c14082290f3217fc3a48e271c4638941ee83e7006a109420d83f10a4623e447e88451082241c47488a1222a1b8c782846f0b66353c785881b1a911b8e49886f90c56389c30e86cf0d0a1a4434b8f071dce43d43718457093144561408d4c9143144428785890b42165c2aa85b51c29214e8838ed508ce214c77e83dd006a0fc2429c3231df6214c2448f0490a71bec78587f31e0d114e27e84ff1dfa0d4e1f080490c461002091c7990bfe441c76a891d1062249c4a1875f0eb213f427f85d91dfa0f8402486230806119c24486b11e09002677281d5220e3b5488a8217049a3c0c2ff87990c56002427e84ff1dfa0f840248623080210643299117123500267729115049a3c0c31587990bfe085c3a491071daa38940918efd07c2012431180090c9e194c37c841908020ffc2cf850d0aaa15442298353114220c44a1875f0f9a3c2c76c83cd1055114e37c8ee51e0618ac3cc85ff03aa0ef4785882b0f9a44643af400983aa246c48e882d106221dc429845300020022091d115049a3c0c31587990bfe085c0ea91071daa00d488d86f90c9e246c48e882d106221dc429845300130024091511ba20e3b5401a9115049a3c0c31582810f32085c0ea911707ba17fc462891b12820fc4327875f08ce1aac3e6911ea22b441c76a828121fa3bf41ee860b006a13fc88a8f030f3218ac114911b0ebe1f3488e8877105a231448d83f10c9e119c37c86ab223f1b44782511d845218ac42cc1d503f520ee41d8858a23708a431581d52233250488bc82d10ee07ea88ac2812227076c888c617221f010c0fa510d92aa2202885c87912ae2262884c2931df5441e0c78ed8a20b002417a51038a560ce2880c55321ff168c28648c99296232287ec1db0092188c0fa50fb929621ba87cc69f015e09d287bc6290c9d1b562cb85510b8d1b4636885df0da943d60eb805303f943ce4b28860a1e31f246d250efa1e243bc25f84b1174943c68778b8f096a2e225e3c34b06820d345e34bf3868a0d3c5f950ef972a2e6c25c8b86a1db096412986170cf143ae0f88139063143a60578586a1cf1d0c309877c8b83071c1ec45bf8b8216fc3fd85810949235e49e88d68d07156427085c68d03036c22045dd8d06177434050e58ab620942e450e3898e117c253444182f2068a21ac441086a14e2870d0bd0356437e0c1802888a718ac0ff444d88a6149c22646998d361a642c350dd8ac205ba86dc17b02fa00a286cc9090caf257447846558cae173c32a50d792ba242286ac45708e523b623184ac8feb14e43fa85869087210c47650d3826e05ba868c40f08be131425350cf8f864336133837aa197103c25550c9881e132425350c78f921ffa862c5990b89430e3e187e486ef1e3c3e4880305520dea0b9c56302e105a60b9852b02d10dd61bb858506e9430634686aca17f18a434786dca17b05540c081aaa177184c33c50b9818242de05f86cea16b1ae4859c6c50bf142c635d86c70bf142be0c281a4a15b14cc29490ab811e113a854c3912141429e29b8529011e04c40b750a58b5614f42c585b6a14705e40d250a18296066a84fcf071e0a1bfc77540a78a9216ca051c0a3014e161a84ec1d706ba098284dc1d303cd) (ReplayFast.packedGroup 6 0xfba40ec68f04c21f2e442894b10de07923d7c01b06091e76347909c805718640048ee1005600dc0198efd1daa0f8428391268ebb074c30681e48eb33c1c21ac62d0d1e20721b7c6870d590cae440887704c2097c2ea800703f90c0e2a98538858718d40ee80091dc2074c71281e903c617ec304860d0c1e085c7828f091dfa1d0c1f085f90d6e19ec33e879d086a0cac02f82148247018410a4009824607ac778836f1dce0b0c3468f050c3a1a3c78386850bb21744091830304863c0c0048eeb078a1d7477d835d21ea1b3478587cd0fb60e0c78488b50f321d6441f89488ebb0c0c1b78ee705861a3c1568f068587048c18182431e060b0c3148f071de21d744168efa8f4f1e9c29487ae85873bc4091830304863c0c10b80091dd60f143e583091e1217fc3cc875d1df620b478387030586193c448894b123d20b615683028ebb0dbc77388370eb91f2e1b78ee71dde0d843aec12303de00247758303078a090c781836f1dce075c10b8261110220b444688ab05860e0c37c87030e121f347838f050d221b320c4c189030e00a2181c36f1dca3b9c0eb8123042e0c0c3ae8eef063e07ec43c883111062264778836112861764130475d86060dbc7728ee703ae048c10b875d1df60c8c0fd88791062220c3e5883710891f2e091821706de3b9c0eb8ee500120c0c3ae8efb064607ec43c8831110621dc416891b11563bac1e182590c2e0c2441b8ef11e12098471183830ba21a1487b8f048ebb002477587cb06060dbc7728ee70246085c77883091e121d74782868d0f9e441440e475d8246002412c86170eba1a4438a88970d9a1fdc36785a50fe61f823aec303024600241b78ee51dce085c7758f070d1e1d74417881d83ae21dc44081fd000e098a3aec0090f963baa313c3c505850c0e09181eb024607b47788ee50c5a3c1c2ea836f1dce075c181826104c620dc04e91111df50c0e00483030246096430b8ee50c5a3c1c2eb85d50b9e0dbc77381d7042e220c418887903f2001c41a8eef060e0c2476a8f090eba20dc78587f31df50c0e0ed81230012096430b8ee50c5a3c1c31385d506de3b9c0eb8eeb063e0c8c77783091de23c241e2881d004e0c0c2fc86911e0a1f3c84f82631102441641688ab0711427e77d8f0706de427c773481d86de173c2ea8ee50c5a3c1c1918efb1dce075c40e882d1102098c84fc09d22212076004812304b2185c772831f1dde3bc41848f09063622ac48d909e8ebb002477583c506de3b9c0eb8261110220b4455891b12820e0c40e8123042e1a4489590f70eb9427e0048eeb078a048c10b81db07020e241ac87cf060a3c142f790f6906b0dbc7728ee703ae048c10b85d50bae098c4418885106220d443c889b063e44140fc4d598d1e3c1a40ec7cf1e090dbe0048eeb06de1f2e1e28ef086df0dbc77d912d014a07541b78efb0246085c0048eeb054e0a94768837110ee20b444688ab05861be4890909e86df048c10b9125105a21dc1b791311dc90dbe3e5836f112e048c40e812304863c0c004912f1dd520761018d0c86df048c1218f030f960e2c0f7889700123bac18e8eef06123bc4784879906de3c1438487cf1a5a355c6ac881d07a144be15187031e0d1f2e0529125105a21dc89786f90716048c0f781ed112e085c0048eeb03b609d41ac913105863b9444788910486081410182a3040e20c441a8f030e7622b448f87cb063a3bbc1848ef11e120e0c2ff90f68f97288401485f905fe1f2a897c123042e002434b869d1e0e1cec1218ee503aa0c8c31681faa24b22348925121824607bc44b81db0d2e09d436683590f9a4482892c123042e00241608eeaa2430e0c77847cb8bea1f2c014818706f1250e0ea831f05e5225e0f5812286e344c40298efb06e207f2417c955111a0b02201c82f00190e160ea81fb03fa0ca40298efb054a3b421b8c62d22410dbe71280a50d2e100c77e860b03b609d41ac80430246085c1c2882d10ee225c8928eef060e0dcc1b882ff06de3b5477d912b22623b941218205225e3c0c014891d0f320f9441885871286122c3af87cd0da544c60ea832303f607e431680531e0e0aa4768512f8246085c0048eeb04860a8c7818f070f3218a4381864ea24b07643a0912f05e50e160048eeb078a3894052869708063bf430581db04ea0d6409182171156246c1c290f78f9a1b3478586f90e2e1c947838f030f3243da201c04307c2122420186d3027a1de4892512f863a0c7c77d912d853e3b924a2c945129624a2895c4fd09fe3bf4894c3e1224f122420143f187ba182c27f83f0a24b0f8420186d3084a16842a9850ca247255444b5121854e3c1a88fc89b129622124a3c6870c521ab42ed892512aa24523efc7df0aee1f9a465c3e108051cfe3e2874688a718bc33e42c7919624d44a3412380123bac77883c502463c24021873f04f60a1c7738f0503ae1f3c1638ed5060e3bbc1b0884508a60e0a163c0091dd63bc41e280430e7e0a1c0918f091e0a1f3c0f9860504f63b9c34681d7223e13f427f8efd07c2100c23386b1124a249c41688311102223c422826306ba027477d8ed1058e0abc84f511f80123bac77883c500861cfc14381231e123c143e781f30c0a09ec773868d03ae447c11c82211e063b9489086ad124a24a44168835110221544a282630ebe000c005834f0241)) (q (ReplayFast.packedGroup 6 0x1f523d7c8f112ba234a3cfc76d195d1e764a888f28ed313cc29e850521b242923b0c8f112ba21723aec3b10ff91d663e4878310220e6c3fe43718ab60dc2398c14f02d91c9e31787fa8cb31f542db8639a1ae256a306c7830cb217e43e386e50ff5174e0a9816c886b0be419a43c1837a2c8a1c2c7610ed217e21b8c59b10361722195c90f1222254a18ac1530f1e0cd2161c3150f5600f415dc61703e90a9e0a790ae83cf00dc0f3428d8aa6168c28542798b3e0fcc285424790ee255442342018c7218dc29c41e98f92048e3c787fc8057077431c8122801300241238efb00563bac1e08ef080c3184433d400980563bac0048ee104560b04161875c80bf184c33d402b848e3bec02f8eef070a017c777802b1e121d040048ee10c1a074c0308ee704023b9414a82a71da202741328885129621bc44d81e905ed08060308ee700be3bbc0158f090e82002477082471df6074c19482f3113a24d443e888704023b4414e8f070d1e18b41464201813a014c45a826480c3017c777802b1e121d040048ee1048e3bec0e9828f05160a447688ee51e0e0ca4029862d05e6442c100402b80123b841b8802b0bf618243018f051e061c9c03082790d2e214c366406186e200ac1238efb00be3bbc0048ee11dce0d9415d8ed1052a3b941958329110a252c030432b848e3bec02f8eef06ca0024770837103a60982030c5d303a6018215dc247086a002477083710056180c78186091e0a033c15d832b1da910d61b8802b0b9e091c77d805f1dde002477081d305220a5c14e8ee71dca3b441b2832900a60274100884104c90dc61238efb00be3bbc0048ee103a617541538ee506520dc47838291053a3b9c768836500a60274100887912ae220c12f437180be3bbc1238efb070a002477081d3054e3b942ea805f1dde091c77d83290d1e3b9c1478ed100a6080443c89571132176417942a785160a5c6ac8ee68057091c77d805f1dde00ac18e82471df6017c77780091dc2074c1538f0705220a5c14e8ee71dca3b441b28053013a0994442894b10f6086c0fc42a78bae091c77d805f1dde002477081d30c5a3b9414582951dce3b441b2809d04ca22144a5806191360bca015c02b1e0a0a9c0308f06854f091c77d805f1dde002477081d305220a5c14e8ee71dca3b44153832900a62214713820080c300ac78282471df6017c77780091dc201844ab886d110622641538ee706e20e161ad8ef086e3017c77782471df60a2c772832900123b840e982f103d300140f442a783a60d9471140619e1621e41238efb00123b840308f030c261cc43d081fb106a3b92030c87900563c141238efb00be3bbc0048ee103a6247c1198ee706ca1f2c711402b80563bc402f8eef00123b841238efb06b6074c0f4886b12aa21dc440826100c23b9c772828f065220dc768428d8402001c1324247851a00247708247051a0024770822b1dd50a360048ee103a60a34772829f055a0aac7738f071da22524442894b10de1d72146c28d1dce0024770875d107e21ac7688955055e1d62146c05f1dde0a9c783862d070a444443b405f80123b840e9805f1dd608ac146886b12aa21dc3cf8ee50f3a3bec21a8ee7054a0dc476844358f3a3bec3cf8ee5051a21ac4aa80091dc2017c775822b086a20fc88a479f8f3a3bec146886b12aa22040048ee103a60a7c15682ab21ea3b9a3cec28d10da255c44780091dc2017c775822b07860b0220dc2c10587447443641fb864618b40fd428d80123b8402f8eeb04561d7202fc05f051a3b9c16180091dc20a4c14c909f1dc90b0e02f80091dc2091e10d82931dc90186145879d1dcd017e8828efb058607840048ee11c4a091c20d8ef1077e340464f834306460d141198bdf1dca34bc78185630c6a0854030805f0a721e7c785441b85f2106a195c7a11e15091e20d835900123b840e9821721ee3b9c1238ee522220caa123c21721ee3b9c20d835900123b840e982471e06180c14b881d1e0d1d160f08745065a1ebc10a511192aa21ac3ae441b8836441676c83cd1e15106e7788efb077e0b0c689835d1dce106c10b90f78eba21ac4aa8877123d106e16183bf00123b8464f8d1304360d7420d8ee49dab1c9c30888358c6a091c33d42c3858609dc77342c380123b8416188351dc90b0e0048ee11de2074c14a82931da23bec04e83bf06ba097c44288811296255443788ab05860e0c01982851daa3c143e7830b1e1143d67838ed112931a3c4a4475d80123b840e9875c906b086c41a8299213f3b4441fc05303a6427c0fe85cf0baa079441f8948a13f074c43b887912aa255c435888303ca17444a4483580123b8410d81d31df60c8c778883512aa21ac3aec1e50eba078c3048f0900563c122dfc5270a5216fa458c935116142763de87e09293027413142c380123b840e981e903c6180c10d8f0305863b9242bc857126a21c24a3c7871287157c33b87aa83f7074c10d81fa923f0024770828b051a3b9477d821b226123362d487e0906b21dc44088348f3b002477081d30f3922d62ea8200907f4434435479d8f3a20fc12f4897920a2332422d10910d5122e0e981e888ff11fc2458586907f0274783829d1da111f623e8586906f014c100483586ba098412f85d5000e0802358c68d0d6120c613b827486df1bec1b7482f8df6251a416c3dd09fe) (ReplayFast.packedGroup 6 0x42762d4909ca1ff13d487f515189be15642e2514f9936029c6568341193d45362ae913c918705fc44048c1918623028a5c131229316a40ca48eb927a23aa850cc9d072642828a3c7bd0ff945163bc85a10fc1450e27285caa283208c89d513f8c8e1aac831513d901244ee2cd85c885770be4189831102720aea89cc1b3226144de16c8b22a26b0e541e7439f82f20e7a2d9c545098616ca899c0a3005144c60ad83b521453c2626984aa917f04c40b648b987d23e1a434c8b9117e25944888861121e3c240cd485d90ba050c489819b118621a2896c59909b6171a885c95110bd42be35590989e0f167437e46e7825a00a2284c5a90f861f8221ac3af215d0a9e1d782a6814f1b9c3c18435193e20443ac8c9d0a12328c3d485270a56158c2aa855b0abe2f146538ca91942162c8968efb0b56442c7838c4702ee050c0cd8ed1014d44b625784c3096e32ac652845f22431ba42524f07a216311c1c5839310020f5c7838c9aa2170e9c0d285850ff943d61d390a29da33b444304509886a327c40e8ca90b1a20443c186e713fe28041d285090ffa200465086f50abe23cc33587a491e71f1c3e285f88e7f13e439f4509886a327c40887830dce0e943fe88010aee15f43de86d70dd61bdc6578cab194a1aac25f85ad08ae101c24b88e512ca236c23883e707d2329c2aa850890cf219c47983c69f031f241d988029de303842534435a216203c654880d19562c8c21a84c121e910d63c18435164606f45e2910b101e32a40d78c4702861b9c4028caf0b1e3e04483896510c2209c64e87c9101a32ac1d888031212257446e90f51de24456355910f88ae11da37ec4f50a1910d68858805101e32a44068b230f0610d437e4f7f87e6142237ecf7f0df93e062d590a50b6e329c29d854909ea168c8904f7f995e3dfc1bf910e9eff443c1c58cab0f6e0edc64d88bb12ca218488a8f7d8296209a45dc58f0b5622e44838959078e16e438587d68dfb32ac65788030f621f243e38c9d06fe44b42c785ab1f023df41e388bb117e2574488895b121e1f5c37e85b89efb1bfc3818f7f1efa18443664435a216201465787eb0fe610d41bf8c9d02fe0dec1bc82a905220be40d38c9b188e0e44897c3c51eb910d6885880f195216ac4028caf0b1e20346558b230fe61bdc65284bb0b72243c488893f121225744ad890712ca239436b87830dce10d41e1912f0f563df42af870919421f5c203856b092d44be655863d0e1a1aac87ac0c1194510d6885880f195216ac4028caf0b1e16e44878911127e22fc4068cab16461e0c37383c70e2218f43d5852b0ac643d45e28c47067e0e3c64d8435193944b61c7838d188e326c895c15b21e9449e27a8508a2171e0c373910b0f514496488890e8fbb16a43ee5121978a4476099850ca22307142e4510b8ac62f143c18b230a561554653855b19524294483896510c2442c88891158776311a888c143104e443e1d88c9ca2171ff43e48c9d21ea441662390f78286209a87ac1af2145026e1dd80998dd62002007c099001e026a332c3bb0ff91836332860c9e1314542db4f07852e0ce23cfc3b710060ce410086f10bf11b9e3cf8bc507821b9a6acc6f10dea17e23cfc79f1952247c373479f8f3e162c2c78d588f3f15242d585b7121225744ad879f1e0e327c3c187491e123bac64e83b110061d247838c9f1e123bac64e83b113fe28040bf837b0d3a1bd486bc7630ee217e284fc6eb0ff53c263d887c90faa0dfc64e4f078dce3bee0e18b229de31bdc65246e78dce32a4773c55b101e20fa373c7830e9216ac373838b1dce311c7788c9f071e0e4464e8c9b0f9207a44018805101a1b5c37b8caf195632942c784bb0b72241c484896512ba23944ad83bf1df53c1617c83749df71f547b687d90ad61aac24b8ca31646101c26b8ca09de31b9c1c5881107a53b9e373838b0f063b9c64f88110ffa20041ea8585053a069a773cee70dce0e2c3c187490eda1dcc6578ca70b1e4294484895d12b60f0c3ea8f5b0f621edc4018c9d053a3bbe0c281a69dcf0efc373c6e7188e3b9464f87490eda1dcc6578ca70b1e4294484895d12b63b9c1d98c9d1dd71edc1bf87d49dcf3b9464f8f6906fe32743e48185078a0dec0d3828f1eb93b9640883a707a53b562d487e28dcf1e7c37387b10ade16ac3db8c9d02fe1dcc65390a5120e259443090a1193621be1d6885385f20de2373c86f0f061d244ff8a0109e6214c29e8ee502ea05dc64e8ed50f9232bc85289090ec61dc44ae88f112b614143e88119032a169c65186ab195620343fd86e58dca1b9c2fc4ee58a7a214c27985ab0e924294483890912ca257443088f1033614140a0814302322f14770c56302d93b563c189ff14021ef440285a90fc61fec34886f507093b464b28906873f0e7c0ad81a49c4b158c2e9468182b21a026accca70ed632ba0c1c18301ae068a4a9c1c10b3a065249ad10f061d247e0e28b2291e7244445f48b58abe19c43d6489d829a22660a88028903b156c40e48878b4a1b043f1488381ae02ec01448818262065243ec133032921ee13985f890ef0eac0ad90ae903b071c40e486f8ee6329a42ec5490b6d04be09781270051214e2c9858b195e0dc4654483f8b3a172241bc40f08a120d64ae895a904f16bc1c78177033520762ce88270b911f2e47b891112c6))) (q (q (ReplayFast.packedGroup 6 0x2f7c59f8d2b0576348c28680a70e2634b40348549214a241c485896512a2217c46a83431a021e1c3cf8c5502f206bc0ad81a31dba038407e8d27096e3e5a3cfc861014e01a40a1816702321e7c6898177234e0e2c04c48d5814e1c4c4068d2c8f3f28a417c89348e2701a42a485ab0986192c2dd890b12a2235421980c11a4a0fa4286cd290587155428642bb814e157c15d8671101a1eb43c382c285770aec2af8a29145a1e0c3d487ad0c26197c86b88f30de21fea15dc55f057634a4286c5a309ea04f428642bb814e0aec62a91cd05870d0c68042bb8576201469842bb9a5a34ac8c28143214a242c4a8885f121225744ad88f111ba241c4b288610b1634b42a480a70e26059c1a181191a020aec26b84cd1a4a349c355845708e213fc3e8856f0f621edc8d38d130716462215dc7830b16157c2a48a29145a1e7c32f866b0f420aec4798d1302ee469c1c5800910060b0c37882fd0bf11e7e3c184f30abe28a451687ab0e921dc43b1850107ce112429a852d082223cc3cf47139a5a029c852890f122224fc11e82370e261aac8ee51e58286051462a91cd1a01478e26984dd1a4e349420383e90859478601481550881477e6968d311e16135c69286d11e1f1aac78751dd818234928edc1990ada12628ecc40f099a11428c2c4bb230a038c69351d78d563e828eac45708e114363b9850ca3a7060c01451d18b521db43de88050fc1473e06f8185075e06bc0d351c78ea634a427a91c6a39b0ee489551cb807202428e4c6130efa17a433d51c78b461d2409e850c8e4f1e3439351c58fce1ad43f151c38eca1b928e0c5a3032a04ec09691b8a2e7168c27a813d22e546fe6978bdf237b0d3c05346b58d6a45623f3c6bd0eee1f9a8ddd149025604e48dcc0b1005146de2078538a36b05b40b4853700ca1eac31e8432a36722a443151b189fe3a6226ac59909aa171a8d7c96311c7244447151ad91ee258a8d5c783101a1d723d7c7a90f5a1d8c306475d8f921d7206dc7af0855035e06b80db005116de2d585b6a3531664263848ca34f16bc0a1819aa34b04640b651a38b0a1f928d0c95111a9467e0a781b5011605aa8cec8070f7a427a8cdc7bd077632ba44dc94b113546663c3876d0f51465e3c387aca32b0edc40151938dd21fec29980e31e113bc620784cd1de1327e2ab8c9e82470ee4091519187760692468c4570966151c2d5864d07d2101c215849911ca2342281c4f30a05463e3489158a31b20148c5c7830f51461626084c30976349469190d11a4d20e60068905107132a61d68ca8a2f71f0c8bd485d8b5e217264fc779193d45ee1d88caea2e30ea48bd513789e60464282511d881e4482882c53502d523de48888f691cb25944724f7f857e2d2a77dc4f51efd09e627a8278995f201c656c6eb0ffd24ee49e893a995714ac29b87a899530be418a4ca7900a32963c187fc993f13d42d0911c90df053c0da81a302e205b406b886e923f1c543d2486f82524282053c0a7123e21ba053c0a71df621ba64ec13900511b9e3bd85f8827f04fc3734c478c8e10c25e2c5350a660cd20f4c78f075a07a4591c7c90783461440140a7814e32b46548c9f226e462c64e83c1195e0dfc3db86590e921d4c653813d231a45c21e0cc470f1e327c3de88030ffa201c65580a7195a0f045e285470b5621bc37b8ca5097616ec483896510c22c8c0d7910487830f04437518d89ea155c18c90fd0a1d462e62387c9226e46260bf8852a30f11542c351858dd620aa89bc3b7188d24d649a83130c420c3a199c81707a50a2e17c837505160cc61988537066521be623886f074244dc1e75183902a0f4a8c0c78f228d45e60999178a2ff05fc8bec2f906f31f241bc517b8f86214a8bcc1530aae05b28a3c80b228d45de2bb857906f145d627987530a0945ce3bc850c90df029c6568c9f10de45c61a68bc4a2d70eb40f44a018aba45924ffc17f032921be4ff8a01026221bc0b4817d02f64284591516582a622fa437c881193e311c0538cad0aee15e42c4859d0b4616a46548ca7195e42943a9890912ba256c775886f1939458e17c8312a29f1bec3e851018cae2532850c07f00ea00a2651c82105d60f62650c17903461a0406b80fd025e05aa32cc5ab0a8e163c32c4c47a29e3bec6234c9b89ea4402623cc47178a326c05383471959311e6238ca90b3a453c2ae88170b91311e8b58c470b5e458c65780a7195a326c2a3858f0b6e241c4b28861194245942d78c9b02ea05fc8504ca19936458c657916b188e029c65685470b5e163c2db890912ba23c42d185a7194e328c27987530a0214141a383e902322f14650816901162c8a8b7c3a5079d45ae8a781b122d632a48b6c59d21ea205c29585c8a2d705e48a781b1014e32b464d916b22cb06540989164a2d7029c65685470b56458c657858f0b6e24244ae88f1229e06c464d85a30b4e329c65184f30ea61404282834707d204645e28ca1029e15840b648a992ba22a28b4c4f307d2140243ec5a310f9458e8a78efb22c5459e3789158a2c7453c64d80a7195a202c3de9153188e458c8a59165868e2f128b1d14f193605fc64e839322c30e947c2515f82620f640808168a2bb14ac87a515b82fe452247cc96511f2148a8acc7890f1a17e28a9c1b122a5455e3f087e322ab1a4430c86cea2a743d41d385370ff9) (ReplayFast.packedGroup 6 0x157c33b90d3089d25966958d2f0a1a2f7c0b281190a92044c00481a3145228b427e858b0b6a242c8d089511a5a259403b8081011a436c6919149018234c469286d107fa1aac1f48f8a92cb34bc76e80c1100a17324a8c4e323c6348a2e6cd251a6234b436886ab1db5107605d90da8227002408986d51a52392c0d18bdf1e46173469783471a02173469786d51a52085c5148a2d0b3a171c294852b12a23e543a987550f323e4420e88af21f6465c0f28f4a92a304e4095830b066e08248dc45cd8ab60dc489685cd1a62349441289511a59044e76c80091e46044c4b24ed9822634a45ef8009034628a4516811902ca3b6403b8081011a3cbc1a38d011e6b436c424852b016200a4798c2fb022d3cbe0d1800917be059408c8ed9011a02040898d291a5e1554424c5a30a161bf406081638c3e0ffa089c0091a562f7c2a48e4b0226228451381a309e6162c2da89071212195c28185050f2a1e647c88163115e10761c48f6c82c715242d5821721f6212c0f38f4b049e090c76c8f4d02c600c402788f9083a01b2089cd2b1092392c2c58bdf0a9200240d18a29145a3b642da8f2300ee0204485910b02ce05040a281431a0231540c1802902263cb61dc81a4909334bc695858b17be15242da81a300ca2124725c4fd0012068c5ef81651db202040468d23018234941fe88b8994316742e34965827a34a247ec179229122b6301909a9143162c3a985b521b21412424c9090cae140c65091dc907325942884761907223f220fc41f11f11d4630a83fe8db31d840b346a784060ae2204c2030671100e10488a086c746fc3cd4009820e0022164cd2b0b1634bc69887530a020fa469184e31056477a033c40b0bb61a9c36c870c801300244248bdf035e31540a185af038a34ac2018d2f0a9e068c10b8a29145a01940b28347027a467c483890921e62374204877b0ece1de4698858f1e8a20ac37c82e90dca3cc41648891111e43ec45687511a46019c0f18f2d06123ce479a838106c60d6c0cd475185d2154c146867523b209e41f3873b1a4e349435191d4881304f472585a31a5e085c7a186fd0f2a1e642a988f91e7a3d14691805108121d443e68f3906320e2412188af1e5e389c0ff47519a5e085c5158a271a6220ac3a8874b0df20ba4392871b1e623cfc7a082c90d0e225648c8894a37f147421551b5a1e6241c2dd519f8a9e16ea8c0c7bd0ff53f1622b849690932f7c0d78c55028616bc0e28d2b080634bc2a781a3042e34a400484f30b1601942da89071212195c8c085030a0a0f9c01887530f2a0d1c47c8d01080a014420e806d1a462124226844b10da22b4294852b03c60e247e28f39232f0c1c1218336a30305945ef515f8c7a096a88ec2f90661434e29987aa9c47080c1984ca187ce0fa469186770899100e083840297e718541fd44038806002607f80088807071469581af18aa0b0c5ef85491a52162c8c08907121243cc47286570806348c0608d2507d205942814965884a0c62201c06517be050c0d182171456289c20c855f0cee4764228844d1a4e10141f389310a060344069802d023601b4201884892bb00ec01f850a92af05744aac05b0a71254636886ab1f25253e3a486a30fa1252e0ab8028927b11c424b88e511b524de2b191b48f5f20343d749318b5a476a493c1b5194121a62d58868924707248af460d901a18323b4c58b0ed10dde1d48376922f132c88e41e78c1e079a1b7c5fd06dd20c60ef8830922b0d2c5f9432783b20c9a488c1d71c4507e62ab90d2833b16bc0ce41d583aa07e22ddc5ab0b750bd60ec82f485e7076417942f783b20bda178c1d905e107f60ea81fc84c7075c131425f83ae097a130c1d704c109960eb826487db0f741f643ef87ba0fba0f2c1d303c912662d684988a0b13cc282450189e614022dcc5ab0b7106862d781a0833316bc0cc419f8b5e067a24ec5ad0939125e2d68496893716b424d41e383a6078a2b8c9110ae120ce4a5883290ab252c42a484b9296212a451c94b1145100e4ab8402918f255c46348ad92ae22b2436c95710d924164ab892691c324f4470452392a2148a481c951129d23664ae88d891bb257446e48fb92ca23ea453c965114d22de45b8936920322dc49148cf916e233a427c905109d2136482884c8bb725542ed445d92aa117247fc9551261176e48a85da91fb245c2ed4571920615c247dc8ff0ae1236648085708a4723f4291483d91f6148a22ec8d908b9003641e800c906720cc00651898c5607fe0ea81fe8b6716ac2d951858296066e2d7819aa30315242dac5ab0b693bee2a9859f1df543e60bc81ad029e0692854c5af215143d62b19196a1c715848cf4caf8f7a32ba500c1c114011d160d890f4851b13d414646378c6e1d121f8c03507e125260eb894887f70f841fd440187c210023a3c4f90e8d045e27d811683eb076c0fa421583ba0852288c4f50a21142e27a850a8a1f13d4287446587ca11921fec3e107f90ffe1f083fe84eb077c13a430583c20c120b9c15302e513562ac84d4873f06c41cf4ca78f7a329a4adc3a123011cfe3c4873e926b077c87c490f837a02ec05888f1805204bc0a6816a8f3f461469641a38f3e068a46ac59d038a450a430c59d038a139440985ca90bf038c871479fa37e2cfc389c55b0b3a203c88842bb8abe19c43d541a3a37e)) (q (ReplayFast.packedGroup 6 0x1aac46d8476a40f203c219520182ea065259fc80f231521260a880948867480421980090aae04cc9028b3f0266155c42452058b46480e022850aa40310cc00481330d7a2cfa8ffc7c9100547f620784a4a3f701ec0a8816aa3f315ac23b51f7920646841b14f298d563ca423851f592c644942dc46bd837a022c0b446b58d7a1ad28f9c45711f547c6294853702d547be02283fca3d314dc0b64f6d8c3e1002791c4071f8934ae33987ac88673d34219491f8b1614f425e83e900a1044e089850481d706ac072c0e501d600a2219cf6d1a4634ac694858b0a7a002489b91db1a4a12f41f485b51212242c32b91a10a0210cc697816900ca3c8a40cc5a9234510ce6948f6d1a46476c69283e91a56162c29e84bd0b6a242432b85010e9247a421980090ac620643de87830ff6247c3ee51a3a34645228f4c4331eda348c6958d290b1614f469891db1a4a12f41f485b51212195c8f48500a3db169c8f5d0db032947a60048a29145a1d4c6978f098ac63c228f3c80d0f061eb2784c7830f5d3b663768f0888672cfc7a68432926f081403144339a5634a47b68d231a5a24dc697858b0b66242c8d08647226e130c29e800902d2019476c8432a3cb3b442da51e3811205a28f0c14f03061a0409751df900a1ef48eec7830ff524de6958f6d1a4634b426191371a52162c2d989090cae14f448591a1126e0fa469291db81822cfa49bc0090a06140408c8749126d4766293853502dd475e33685f88c47188c46551c7861e439c18c51bf91d624328cfc4b31f89465e02288caa2e304c40b45137801206f459f4f6d9eda2cfa86cc39321a705dc8c248f182a223c27cac40f09d93db60048561145228b40de808b1e9a05ac0a8890e924f053c49343858dea1bc41c24f4d826200227a5c05904a93d1648d88ff0db53d0e29984ac91c31ef440388e09e8301141ff4f3da35a1f4279cc0a10199069629b81a49e6b137c2ce85590b8d3cb60ad8f2c8db31b642824f3182b61102797c4771e5315ac3e84f258e921402791c799086519963de86649c7f0eec5efc7c90ff928ae3a49136944f1a8c23c4951876a10223a3c78b05fa1d1a4a5c0a30199241640487bd11c31e3c1db87fc91a705fc8b84895920a247201dc03b0125224e3e4858690bf055c798400980122cfa218c5490c8e10cc218851f0a3a059c27f879a89431a6425084649087103c253479f8aa645ca3cbc0b700510ba61f485bc8347187c465410b880e1262004c00910c2042a004c10b0012068c1748d251a5a12fc691859d0d05107e0ae894a85d3042c00484af0b32068c2e58813225a149c26a8d231a5a12e442f8d268347071408541458ab620942e2410b801212bc0d18d2b083e0ba40608d25097a12cc6918d27011a0514071810a828b002469580c11a4a12f469184af0346023420f86750966349c0a28d2f17be152422683e723b2154c69485bd1a62103c07b85a9094e16043bac0451196186c30f87e48b9b1d243f245bd8b161d4c852850da1b2140220fcd2b0f3e00220a2cd2b034600242868d2d0ce6051420f8d268a1b130c25d8d231a4e0234286454d8dd212a220fc41f1a4612f48ee419fa1e6067a286c55f0cee476220fc08d0abe47620a2c00909664772089c657121216da06dc8950581019e47088f480a3140c32b89090b6900260898103022601442728d2d09c2348c0338d2f0c8e1344693840717be153426d8d250012051420f80db1a52154489e40db8b220fa406d8502883f2f7c004811300a2019c0a284e51a5a138426d8d251a621b443558fa11e4e16f420f449d892e1c34421893e883f34b46918d2f0c8e3e6469891c71f3e184c85d85e9059304f43be414589ca34b42708d231a5e191c2688d2709b605140b285cc828b166c08c8d231a4a051469485510a161bf43ba80bb07fd0516203854d0b220fa421588d301f7237486a40678226014427284db1a4a00241b886d1101e34b41b891d71a6101460048bdf1a5614348cf890711ca01440a0851f028a050c6808c5507721e3c0d481a5019e03842c28d27093a200a028cbdf0a1a34ac2a48113233e242c88580fb0012241c0b382c9121a24ec48486570b56068c10b8a2b144e0304692858d083e04f469484f30a0a140c3a687550f2a1e6401883e911f2348c02884e3099a01b46968d2700ce211a20fc7cd01f6044c00481a3042e3c841c4810911623c7c44982c085931e4c69585ab1a622284694813d1c7e3ca4415872f09c63c946918797083d03ee28681130012068c5ef80fb00ca01dc040808d1a5615248cf890b234204641a38d011a461e4c5148a2d21b63cd406091491a520ff4692895107d220ac7c740fb97be47940898009145228b41648c550d0202ec07d80b123c125960aa802885930b2469485a302322f7c695850d233e241c8798009034628a451689ff1a2605dc0cd838b072634043c78203016202ec201894b06710b265ef850d068e340416491cd18a90b265ef81a3001234ac286919f120e43cc08c83471a0228a451680c1059245240ba819b01760e2c86d878f08050b266928bdf1a56044c286919f1212195c3c9854902ca0b22286cd2b1a5e25942864edd8776329a24ec6d70939392e2a485ba8a1b044c081850d17be15240d1858b0b6a242432b85050a061d241f38e4b1a463b661f491dc9c97) (ReplayFast.packedGroup 6 0xd9a089c58b022546e605d91b8a4bf06c447e525d818a00a292dc155214549660bc8194a4af070c1ea50b38d2242ca490c84d1241495625984570935494e36187e2a4a316043ff496582b22592927c0df034d49162cc9244a49b15042a58c22834b15e42bb83a7034a0e9c3fe524b8dae1fea924c6eb0e71489e2cc9226a48f191c7ce524589b6172a921c6ab0f6e1f5a920c5ef0d9d48fe2328586a47b0e9440045718ae2258a91dc275055248e63e38802a46f19d4271844ca46b151c2a0854f186d48ce2c885048c6318cc3188538987730ec2a48e0ca463237423b52198c264862360c6c10d860332917c3e90a0548b61f4806684bf027412f522b899e172a888c59d222148a61cb90cca44f13642e552258ab217227bcc3e91ef11cae395888ea44705fc1bc43f786620c1c129413b87ee04ec1465101a2021122910d10d04c5487e7688d22a43b1694360848c8ce3157c3388448a43720d4431487b815600a2331c6630cde21ea90cc6110fbd485e1a180a6a42b03c425640878012071c04347af8f1e0262218c39b1959021e04380090f5e10c28e1c0592395463e8e187fa8f5f0e943de880b0f5e1ffa880c03f11953d3669785a910161ef43f1861902fe0e6c863837b228e1a440ef852f22b234b61f285869a4f18843be4431886200240438d270012070c3c783a11696205404c4d2783623d345f38be917d62efc5ed8815214a241c87990d917ba0e6c692c6eb218d28b61cb83d088630024043843107421e0c40888010f5f070c3758b4a886300246928087086234a40048a2d0012070c3d74d238b1616d23d7c4f30b5e1d643c18d23169e25dc4bc8d2d16822d2c59e858b0f6e05dc86c886321e6236448384550b6a12bc25b8b450f5e1ba429384a48863070c21846a99da24292218c8110f0622d45a540878012071c0048d230862021c004895b1a4a1aa44d789b117c22f9c5ed84c30b1606c42da8bbf120e43cc86c8bdd072e4352354d18f145a42944838d2721e64404354518f874a329a3d3c66d0f4d10c62188d23001110c60048087086215948c7852b0a5220441d0880106720a5c1e8518f8012021c218918f0ac9484e1d286f71001484687990d8a41f1eb43fe88010ee234c631788f28cfb14dc0d54431801219f46988009145a0024692808703864294484890b0cae240c8d0910b0b162d3c5a08753098614140b284308cfb021c33e520d841a00a2904c7fd100223143d687c70f8a315631786130bf119f6004920918aa0e843c786f910221eb43d488010c5e184c1c0867ca413002462a918f83861d648c752078dea23ca902c8f30ff5463e5168d291a5a2cf4852909d872605dc48390f32309349e48390f3068e463c6934087810e002469880090abe14ac294909d07420ce4004920518a94276004855f1e9b3d346964087810e42740045205869e080c0535201840609528edc1ef04a944de331866f0bf1427684e89af136244da84ecd2f12b642728c7c95b22020d1c50f8a21226f0e9486a510192b6291c5228d0f21aa0e2c1cd918502ee347a86acd2f0f7a202c2d487e30c32451c8c787fea13b34b43b68f4d868e3152697c80b21392f161d287fc810f00240438a2c918b20448c540878012021c0e18b4e90a71bdc40146a98362318222ec5a70b0d021e0048d251a62002469190a51212117462a85bd068e0d3c1f38d2d014e0e84043838185a60f42043c78f00120e8420185930cae31543a98505023220d41e688c5010e2f14873830f04860cc2043c5930cae141408c883508320234043897712f2436c1c0835910be1aa21c0c381167a1ec44294bc584b6113c1848bc4918b1e3c1d0840306260c640f082fb05f207b40e186a992f22cf401487b70fa21aac05b8b4288bb00246948143214a243449d8909106a195c48390f30b56164c27984191a5e34b43c38f4d0f521eb43a4863d0a0214141ee803507421ff440087b10dae1f441c086ab0d521a940bb83d107da23ec0cc82bd118a027c38884bb08b93d364088008870320d432b85930a0214143ea87d1006a0e0435586a9115e3ce646483ec9a5f0d0c05386770f0634ba698c1c315e134be40887ac9a5b070c59d4d29838606c45854d27967606dc6284d259a4a2f9c2a48d489a4b150c29e8be89a47070c5a44c5583862d32516c1c3168d20fe33987a688671bcc37785f88013002441f813323b620fc2198009226e165c2ae850b14531bf430f8a29240a0ffa514c5970aba142c36a88db887e05a241fd137001210cc2ae88db107d249e1f4908491b7236c89b8009229a10ca46dc00911b631540a791db226e10cc2ae8a29145a167422085c7124e04c40b580391e71236e7a688da9a0325643e848db91b634c2033c59121aa019c28048db9a52476c692843311b615044078d2e91b744dc00484330aba16742e3859111b6349c26484cf1a4634b41f48d010a3a481c69787530c8e344e28091010f35340689b8009086615742ce85c711b6349c2678d2d0d562804680814b0b5e16442799207241234bc2b587530f021f4441a883c91b7115c2d7859109e644dc00484330aba167490085c7095e48242038d2309be34b4355819502fe344c23b87b711f6236a905c7b711f548262198009140234040a591370aba16742e384af0b5e164427992071a5e204c3c08d2d11f2)))) (q (q (q (ReplayFast.packedGroup 6 0x21b444782c49fd302741314fe5809e07fa7f1c6030e0618a493681e49fbb1c0c31486509fb7014c7ecc62d03f93f5e04e8fbc9fa3014c31581fc91d3014c4744d238a7a348a597c58d23c91cae59784b316590b0604e872b05813f3e2ae85c89f83158c3d645078622141c1874fbf805e426a7dec68f058a1cae395826291d30b1447481fc9f63173c2ea86ae87470e8c7d841cb8aba072c8964fb5880e12dc24c4fb3957a2aec0144fb1836e493a7d7c5370ff60ab43fe4fa98d221b2a2d0c5550b421dac8934fa58886185401f84009dab070479a4a418c2218643d24a078a8a12dc2da4a038a8a4a12417c5450b751ee62fe882e8e3f144c28f85b51da2066a28dc5170a361ee40bb88fa8e33152c32391f68e2b04cc2d185570a161bf430f80bb018202c41ff808b11e205aa362c66d0f551a5e01f861508860ffa23fc6970c3a09f436743818c92191c66f40059016001476a4317860a0c5a10fc1330a15001610f800521aa1ef42f885e310161ffc1e88719059a1b3a173c7bd1016451210fc7bd101611fa002c80b0f7a1ffc10f86eb0009087e17381df03b6005401181dd0bca451c297880b0f7a1ffc1c091470f1a202c65382dd05c64a8410f438187aa0a2436491290b424a72173c80b05ce0e0417083d087031c54002c6c51482329c5228005228e1e3440592a1014e19241c0471590161ad6175925685cf451c3c6880b0f7a1ffc65382e70d6a4a8438f83d08d6b1c5400a80230d6a0332362c1e1000a202c82181df03c20dd4511895b143e202c1c989d905a64a5a173c1df03c20dd4002821f05ce1c54362903b207e3ff41ae8a228e2b202c95646c5843e451c653895b148a287c5208647145e42b41a389ae8d6b202c3de85a50fc611fe8a3852f08fe062c1e9421f800a0e040ef81e106ea1ef4405895b043e1ad45018a0722a64a7c4ea46b583b607740f0822f044a3ea210fc00503be07841ba81db0d8a1ad47da8fbd043e0b3451146c583be07841ba8005140e029c38a86c5059a404a38ac1e1000a202c82146c583be07841ae82cd1ff11ad6119838183be07841ba81db03ba3f047f1903b207e3ff41ae8a23140e086416690168653186c30f87de85ef169436287e2822b0454182421f9f7e0d747d84061843e0792002c80b0f7a1ffc03083d105220bdc17787bd10161ffc0028fcf0d220f4414883750e32451c3c687891fb61b3c3bb861d06210bde14b8fe51fb20d6c7eb406190161ef400282ef228e1ffc4ad871500c21f8c3ef91770eee3f443788329200a2934527915880c3451c3c6880b0f7a1ffc65382f70702018217bc80b0f7a1ffc34887150652001417791470f1a1e244ad82f705ce0f447d2829106ea1b3c8028a4d149e42ca17bd147000a202c3de87ff0e2a0ca41778ca712b60bdc14883750d6a400467f46b5865240146588a4d149e35a435a86491acd1c567d98faf1f9d018638a80609f5f202c3de87ff0f9a0ef41e882911fba486430e861b1f5e401a7eed14710161ef43ff869105de0dd4002878d0f12329c38c86cf1fb6400416980609fb7288c51290b29fa3077c34e92a504e93f3e4058ed58f7a3b527d9c00505ee0b4c11480a69f4b07bc3bb8310915f2b843238aaa8d8718f400f801707c2286450d8091089e191c506401d803a007c8ac42f790160f4213fc61d03e900163de880b0b521f8c13f895b228e1e243c6880b0f7a16a43f192ad05ee329c36180610fc24aa436386c90ef21ffc348929b11961f341de8005115e3f747ec8fd71f4a4aac7ed48af85de0dd43f188af20160ca4957835b1f66087c5018a05216122be1778375200e4004958400585de0dd44ad91470f121e3440587bd0b521f8c95682f7194e1b0c03087e125521b1c36487790ffe1a4494d88cb0f9a0ef445792b3000a3ebe8388fce800b1f347d78361000a3f449574fafa566413a457cfaf115d3f961b083651fc93ebe7f78faf000b180c00248af9fe63fa44578faca0e3412483888af8c1e00161b08383000a22bc45590fb221a122c0018264a5670d94958c329255f293452790b085ef077410a801f216100162ec85d106c20e0c45790fb1136122c00282f6a55b0b741e852ab86b60e0c3018037115e43ec24552a985060f42953d2a725522abc2608aa2a553130c25e8ac0a54f2b7c55584b915954a96012915885cf202c17383d0a00b0d941ad9004a0034a941b2835b20014a968248361200d487e29e921ea53b062c94e82b0a547131c2e241cd839a4502950d2190cf53f467e883291f5d4a7e1c99042a53b12842c3529b802a005c8ac52998b2e15442e4529783620f5294ac52901354a4e3ff88010f1a23ca948c58d0b694a3e1d380d681db163426085b481cf03b40738028a51b011c024850aa517168c8935289a2b217e437a87faa46348c448452878b4627fa942c58f0b694a0e2bb857906f54a061338288a4ff14d40ac84a724fb118c014527b895612a429a8583035509e62a98278a4f3010490140d7a4b6035a8e0d0db2381035e06b90dfa4b606a40d3815921bd49de8ac8800a4eb020403b8028a4e71edc3ea488382f21a0492d8883034d49c647991678ffa459c3ff526f8a9216da936c651120221d2935c17924d3169c0ca52678a5614d422751858d524612932c61f089d48de0469236a4c70aa40d55261a366) (ReplayFast.packedGroup 6 0x2ff64ad9331187e163461f854717fa16dc7a6890724223032998c95b1e9a4cc299cd301008600e412d52d583864b52998d331266f0d1c6cc5331a66600141c59330a66b16a409e877910714cce2c6926ea663241c8799153068e359a2e6c6a30b994cbe8668b4ea65b0afc59c51eb818a47aa944c6470c922caa41bc559099220da83dcf690b86411a7bfc2bf15dd1b1e7bf80a68d77167440487bd0fc6233435d86c70eca4a2279fd08f1e7e13fc83d51f9a6563dc22b4c56923f1407681285c320394cae83685c320b544761d4911c8a1716742a8850aa653077c05280288cbb197433488f2a64f1bac1db82b8a19b0ec43e4903ca08304c497e42698596080c20f8269056140f60bf90cca01307ac1294fff9ffe4024820836120953ffe81e900306b63ffa81ec36506ba40f205ec3e309ee14e2059c0b3017a00a2149c2970526200a992c21f0aae058c51348f18a5623c298dc0dd041a4c6a991c2ff022d3bf683c903b1df9045e0a68116a6431494298816ca3d314a48f442118422085249bc0dd082624da968d2d10ac2022c05d890f0bca17b4465867b24cd4c7e1f4864d21054c760f081dd066d44162939104a637104c03152d181164b44959531988a2112c30a88caa62f015401c8094a40704c410f85a30aae289c30f920307fd4c560be817b026205a401c930a96470ec4591875ca6234c44181531382f6078418285f521b54c462b0821f026610dc0b54ba3898212d45d1530f89e6164446c4073826e478a038c071000201ca905c17724153cf62a08f3ca61b0edc3c7815308114c2e06681eb26130c64187874306094c1e15f80a696b327744ef80288ae316bc5a88b5916be2d8c92187b702ee115c2b85305871e0e445a849fb93f627f4014530382a201f40b5530184e2099c06652ff8aba167408185c6a5fb023c0b44a27826643fa40cca2710310ebe1d78eee8ccb44ec2948664a5f7168c0bf92f9827a0652421c0e3099a210a97bc6ed21954bc625a84570d56191c97852f58ab213242e3523f80f2104c226844f099a149491f52f38e924a8a978c54b0b2a1d4c1f491f711be11c2951c59d254546b62ca875307d23bac8d68500a5df134497285270b8d4b9607186f709554a8e2a8813d0df948be2c8922e822305640888028a47719243238bcc9fc708bc7f14715837a1c52055c0ab247547860d791e085d31514174421183ba0842883c613220d01863018060987748d461d45bd8a7a16f28bec3ad22f9483e2ce920ea38709148e1524d8b324a8a8bfc54f24992cfe1d6917e83cf156c59f41d383a6079a936c59d25c9475e2a891d6a2db070493641cd8aba07320ddc1bb22d91a060d786808e7f0c0439f527d895612a420b927ca5db05e40d68194a5d720541e852e98f1a1e2447986e50ffd0c0e27a8302a5cf12dc2038496894343cc2d787b7104e05dc28c88fa815b161c05684a0a5cb07143414731835a1cc249ec45712794b8e18c830f0e861df2970c1b5029e05c40c190a0a5bf0f842d1850b827a142a96ec4571f694b6e27b83e30ac61e0c29c524386fe490a897c3bf225d493e0d78179249d4b660bc83a2a5af0e9400252c587c20f8c2f585e30aa64b12651c7bd0386328c85c85a910161f8a96ac2d9079d4886910880b124548861f0821f0386005c2fa85eb0bc604c40b486bd23c602fc08081f507b20c649108fc10ef94ac60e192b0a5a70e5c1e74a439486292a968c5eb0bc619fc95a867aa59f16547974a43946a1aac521437982fe0e6c1bc52cd947e032c55f52cb82623892964c7532131087e2d1821ea3530f841f291a8a58f0f841f185eb0bc6156427092c58892112c046867aa5871d4c84b4fc18f0620447e044d789ae4a92960c3e1043d3cf63a98f3ca57f158c46251a38b5204f43bc91a2a57b092c0fa50b98be2178c85c52bb8b0a065295cc5850fc54ade4e78647137922be4578adea56b138c95252b387c20f8c2b0844ea5630b841ec52af89ee0f8c94ec78f25394ab62d483e509ee05fc3e18586a43b12bc338921d255a12cc25e8aa6a55b2ae425b8aa2a43b0f841f2921c843f155c10f52ab8f7a0f9427b85a902f2161a954c58d0966115c9188d22a54b0f841f1808b0ac2112a950c4d322430f941f191208ce30f841f18670a53f158c27b83e30f0e4a760a98538a43f487c0cd529b83d60b7412d518d8eda158c8c65297950e0fa45464831814a20c2817c1eb06213fc640691dc9fa73ea436586930ff53bf68178ff10446086477e91451fa5483e26881c50b953cf62c98f3d0a09475e2cb850a8cc319848eb47d98ab6203c3c1920f167d1f4e3e985690fb149b62ce8fce9143151c45052578ad215bc42e4115822a0c42910c6130f4219fa894c0450c3644a2669ccd919a61d4c66d521983c2077c1be46a18d4217e2906c0372135470e08091c2a3cb0164048427f808609fa8bbc857023d454e0bb91a6a28f12dc41751458c2e093c01e81f4a077092481d500184d609a41089001042943561348028a17f111c04a42118bd6084401450b38c6a0852856c05900aa0ad2838c0c5208702d40144c7b84d2483263bcc7b07d231da81fd11f05e940ee31a80590429405e3468262a0271a3c910500b892642fa803c0bf03a140163d0877c908b21147ed5001803e17e27fec04f1fb13fe619188589fe7)) (q (ReplayFast.packedGroup 6 0x14343a983471889095e1cf81b111fa04741a38c24823b13f42a3858d1b321d4c6cd40d181a2047461f4167827a168c0d89258823b0e7c99b40d1823a03440acc13d02b1034608e80d10e92326c0acd2d91759047606887530e92047409c8d2f03622ba4573928f177504460bc8111214504760688753036223f496c8bba81a30e7c0688159023904460d380a1022104761cf81b102f2065409e811c82b3168c08ecc39068e365a068c5470b1a034492f81190a0a195c4849291095e12cc92f8041036205e4095811d068e272c4e68b030d0246ea068c39f01a231141a38d9a823b0e7c0d88a6114c62d7c6c980e124fe1102068c39f0b7a0f9c3a2815902aa16342a385b71216240c2a380d10f020d1c3cd89cb139a18f49338beb0072410a068ca6114c641c4686400d82ce378c63e800d01a237a42d4811d093e095c3a483f502ce378c00680d11bd216a463e811d093e095c3a485470b1a372425e85b51216468448488dd08ce0fa448f811910320c6418981bd084a0be42788da508fe41440bb900d0f320d742d5c71f0855095e2a3858d1b92054c233850d04ae377224fc1671bc631f400680d11bd20474098849e8a37113c7ca844c893f15840a98a99152a05bc042807d21b6217c202d04300110fd699e8ddc823b35d42a381310b1a16dc48390f321b2369408e915a8237033c25640d1801a059c6f185470b1a31f423387930f9a20ac06980d11aea054c08d8dc90a1a37742d182578aae04cc0fcd32512ba05ba08dc1530f1e046c988811d837a2e0208dd16b1b4a42ec6ee40d182ce003406987930f9a20ac6f18c7d01a2046a069c75301a6155c6ee411b8a8e16346e484bd0b6a242c481890721e61e0423383450a1a1e6c66b8ddd0c7a087c99284250106095c0fc8faf21b243c2068c00d02ce158406880d38e921d4c5138ddc81a300343c981670f9a20ac6f1858d18fa119c06884f50b4604c42b087811bc6151c2db8907121643cc48190d9068a1e6c6d28cd70c7a05fc3e490a7011e476435e84510b0e1fec24f84ec81a3052c2c68ddd09e615843c085470b5616dc2de890712160f9c47c8903080a0d143cd8cd70c7a42aa006c1671bc631f460c83f51bd21b9c6ba9333120e239487989090f7a1e3c59f8da522a60e2c40186d70dee376422b800d25ce37743cf8dc8801b1ef43c790f3167e36948a9838b10061bd42d4854715322a5400687490e8e1f948588008801b195c2c692330a02046c08e83eb11ca43cc0a1858d0b562a4c54b87bd0f1e2cfc6d2817722a606641c588030dae1bdc6ec8457096603440698fc5261e146c006840b0f762462373c167068e30621fac16718fa378c3c987cd10564ccc48390f3068e35d454c8a9508ce1e3c59f83f51b4a42ec8a98ddd0716168c09e88010ffa20e437886f50f8a1b9a1fad333120e43cc1a38d7515322a543c78b3f1b4a42ec8a98ddd071604f414688010ffa0fd490348b98a522f7a0b3cbfd0b2a059c0df88b91926151c4f98c6d22f2323c3a9850d190a15848b253538116313e0df917093e7151c4fa89f3037e1654233813102d200e43e08c8f0ea614341a28c852082313a9a8c78f0742054c0df816902da33ce2b08cf29b33365c2868d82917306fc098816923d222e40a991650ac20e84679c039079e0ce40808245848a2f0e02c8094917304c40df8169117236641a28cf301122eca3e0c1310f8111ae41a86570b2a15043a9850108d64c3a286c4bd07d214342da48b98a8e4d3409881bf02d200e42ca84670b6e241c8798bc321b22dc435e8103240647bc45c4bc38262119c5308a631ace42ec6cb87c18aae480c43e930321b5059e0b38bc318da0e843e04bc3868e2f0a0b3c1671aa14d3e37b88030b0212a4256840f09e148e630c8fa924721b2a6a8cbb3017e3542885d0cd21d31f240bf84f50b46161c34f8465019a49e437b852923fd0fde2c3869907ed384e3e490e906f533b616683d0933b0f9c28843f78dee11920b3ce1317fa151c2ca85b71212242c32b910b133a046409e91751872050c0b3834f00ca33b41d082d304060fda4cec99d07424b54581525d85ba07ac201830f05120bec052925ca17716542a385b709e616f43a9934a933b4cc49a884670b4637043b3877b028616542a385b7120e43cc1d0878f269e05dc0cc80cf133e26745a58d59059a200c15c820f11e5082e10590ba9b83370437e5351975a16542a385b709e616f43a9934b269f2cfc5b8534b921220d448385af0b2a05dc3db88fb08d711ac3e84e139c264cfc05f834717d54cfe05f8d0c9c272c0c707c34716bd37062a98838992f10cc8ff4bfd97fa384c64b934b188a37040df91791c1e384c233813122ca05a42b08e0323de12f41f4933f1f0d37062c68d9b0a8e16dc48390f321b237049a6c39b02fe1f241bd81bf026247a41e7829123fd4d2e1a38d9b26622eea99dc4250a212ff699d8bfca693022c2b081bf121f4c0c48752d18ac2022c98192d102d54d1e3f1828507b14d160be817b026201d485093132687076c1875341897a2e3a99fc10309e122e66de8daf097a22e299ec557144d4cee2338923837e16a4098914b0b0a05f40b480391016248c3f183d9050a0332998c39d25a9484686d91ba97fb2ff45e1834712b631b23e0d2d5163911fe2d4847f0fca1f04052827b04e9) (ReplayFast.packedGroup 6 0xe5414591348d270ef46c98285838e0a12105c2530416096a31bc4d108c917be8288287062d177e02a809087931aac7cf40d181a2071c2ce81950b0a205c5e24285902e034a136c2870da1084e2ef85ef0ef9068e31082812231034613681a3077a364c35582131bc61f3423380d1050a0c6414190990ea61e6461b9095069e0934675428385061b42142c3bd07a20c6414283c921310a163e686d103d6410a068c26d0346070c1de821308ce0c6414287af01a22f4a142c26d0346084c1de8319050a0f263a98c37069e03446754285877a084c6c986ab034609b41e684671bc60f2c142831920ea41ac0438a6106ba09ec80742858f9a1b4486687cd0da20c64189827d0c3a07ac3658fa90d26200c31b82b284db084c6f187490346070c1de8d930d5616541368285079228b40bf90c70f92272a516c79308ce1f345fe874920210a161e88a2d217509b63c982130f9a068c1de83cb079a021c142817f167e1f24911837b03c20c2487382ff04da4b8c2f180c500522f4c7a5929a850b0ef46f182131b26068c3c987cd07960f34043846717fa1d243558595050a440c53081df0f6e1f444ac90f321b2460c4f9878f15a60c2431081f1066a1df40ae85f521a92b4e0ef92e30bc60294062846993e61e3c20f8029041a0ce2222c6f709d90a161de82131b26068c0e187930f9a0f3404387490d5616540f591c704aa080c6b287b70fa2256487990d916b9068e0d18467088a0a144ff839b25060f3c0528277019a010c18c428588ce378c10983bd1b261aac222828508d230dc3a98dfb17d20a0418c44699f3e1d4c5698ad5068e0d3c6ca8ceb1a920e843c7925c850b1f34142916e888b1e4c3e68de303460ef46c986ab0426119c5fe8d75088a27fc1cd922325060f3c87382771b360a4401c91ff0a52146c83b44458e9237ec58084671aea1e4c3e68bfd0e921aac83b8f271cba3e2c0b28edb007211a47c984451f2a397c3c7895705a60242234c6ab0b2a11a46808b6ea1e309dc6cd507788ce13c47c984bf171937ee355859521760f3a6bac61f232d2ff68288d748703192484a41a38f9a378c23380bf0da20ef46c986ab0426068c18c916f05ca0424080911321fa11341c041a38f261f3405f86d1017645bc1728109020247241c081a30899084e1098695838e205c94c421384260ef46c98de90b4613d46f184671b821d243bd8dfb0d2a40440bf8a2d07922ff43e4922317be1a642c381e107ca45627cac2d31f294046355906d0b2a42ec1e88b6f20ee0d7480882cd21e20a44903c78f100142ee1c583a11aca1edc3e8895921e6454c86c8bfa9acb302c1a38d649a031edc6ee8d008d2b168c27a8694a0870e845e94285850a1b42109c3bd1b2637a42d184f508ce37ec1e583cd1b821dec3b39043217637a41de8d931bc637ec1e583cd08ce13d42d18dc10ef61a54821821314c1460e7ca8bfa84271aac23385a31b8213d43a4877b0ece1a548219103016a03141094a61981629dc1a3834f1aca331c3c78a608427077c355859502ee1edc3e8895921e643641098a5f17f6050c7ca8d5904d606642fc80cf040e0ae2109c1df13e6084a881c289061207ac7ff90e3998e0d3c60550438b4613d4233904308ce168c6e086ab0b2a438c2d184f5031624d2871c7491a36438c878cbe921d30d1c68550e38f6e438c90d87d0926b24d405285870f8e09d2871c17717d2050c1a78199014e033c10182b0a17705fc3e492231c260dec2c381e104de0f942329159192d084e4cd826b04251a563e686cb0f8e1a54855c18b0b0d2f4e7ca8bfb068a2f4a30dc6190c361442828c5e10bde1b2a821c17f1f331f2470990e906f537ee1de8d930d5637a42d18de30f9a119c94381951bf62c047cc900d87423ebe16683ce9f3303140be817b26163e561a3834f197137ee2d18dc10ece1dec0ca817d02f6161494386d1019a005400b804324f204ec187852909e20c141d08803086643bc7c943818f2617741c08f989bd30e9496a4de3877a1be46c981c70b3a06542c283bd0df2364c2ce81c710522f162e48529178937762d7920a9bb315042a58dfa94c74c7485042e385c6298a6e4c4b32521369691a9175186d0e5e40a83969b3702940664d9984da0dea6c9c00d1b0720541d282db07a11ad62d18c9b26750e5e1cb86b49aeb18643be4c93882e12b2647c7bd0fc531f6207830281df03bc0144c7b8bc20c12636c5a30a212ff61cd90c695cf15d42c1819495af0a240664a97a4f24c0254ac4cb25ed2a4e974809894c70e849754a6183d649740ef82888d6f1adc2fc4a278a52440a4f9c17b10bd272e148837a92331d2428644318aee205421848fd897a2d521cec39d079d20e61d091828f770ae463d82b68f5f0e543738395093d1b9e17c837504f60c3a24fc2f906ea0c3c0528043019911fe1d088150f5d034e1d283d281a307ac043400d801a03441fa8de3026243e42c683b91aea151c0d68179229637a4069834519ae1cc482085571b9214346ee43f5829e1d120acd1e121c5047605f800881a300340688c19023a0d1c6ba411d801a05e4796800d01a206bc5c040d1873e034408e9337187d04761fa811d02b10fd608e81b102f206542d18ad715b22eb412bc3a7110504761cf811d0232247c61283471b0504762a3858d073e06c447e811d04ae))) (q (q (ReplayFast.packedGroup 6 0x12fc8fb88de97e70fa45f9516f92be240c4ac90f322a31e6c2908826a283119c83b4c0b838a302a033c067187e349658180bf17d5019e61f91351a4a45fc4308aff15f22bf41f487530962019a692d1350b2a446461f886115fa115c8a08d2515e94506250895925e63baa89ac59d0b7d446661f8af7187e30742ca859d24da0714608886118321aac9778c1325e23054881911925f6300a88cc7b725e61f42881c457097e238e4b188e308ed44068668b4a987f0d3461f4d2590260ec469250e38ab2103c264844a987f365461f4f2f91ba20d479750d5a19a252a867c7c306f6433c13986cea17735d418c50b783d60022858c203223941de09e9010987f0d3461f48378992103c2ac9101106d41d63a48694987f30fc2339077068e41d283bc8090f7a23343bb859d0fc6218488885290ff61a4485b5075920a2d4a828c6a30fc5410e40f88d4a01f403c5ba4cfba65a33ea808c50b0aa237ec7a0500f817e348261fc34d187d402605f8d14a00f237441a92ce9f8b1e3c8ca4fa98b3a07149774f878f1e0edc04c4f27816a107a6f1c813013130fe61f8de297e73e1c5f98f909bc704745c24c3f987e04746f18b650b3a30cc0a181770b2a2df45c084f30ea611ac35588631a02066422a8457019e43245bd4de396ca153c2ce8cb58f6e16545be8cb509e61d4c477879d1bba257c22b87d116f61aac2df8b809b4b0b2c7c945bf90261ba4267922b0b7e171216bc20305ae4c9a65ac59516fa2ddc3a9916891bf237c4af8f28987f047461f8b64886710cc3fd4c3fa546142c3bd8347023a1d243db8c3e98871aac3e84c3f87ce0f842a884f50b2a167461f813b18662e0435587d1235e1674619898716a62e042318b7b08ae12d42384c3f88ce3d0261bc4571a01118e3c7859d236e103c264815d083e171486d84630b0e1fac2524c339026454260bc0cf2191302e26886d497f71e3c1db88008f971f2c8668fa88f9703447938c170f962f561a08bfa8f973ea40688f2717aa302c0cb84670f1e0edc3e585a90f7a34d44018c3f0dee30cc25a80bf19691f2e60b879318860f042ca837f0f6e15dc2c28de3023204f461b8da50ea61f2a7d4cf2717d13e7e22b930e9e0316a47804f958fca1d1c8584f9384064022793c34d1e4d3dee09e8dfa9e971d4c3ea4f2781a22dfc786c0d102393c1e05880bb083d1846308923e9e03201c8e2919c8fcf1ef42d488070fce463c4664edb8eee397e3b28d589bf71dec87f4de3a00e06521e0c3c10ff9365686680089acb191c25f87109a6b1ef44039252996b07442768f7a98f702342284c4591d623d228bc45711ca23ec28b8fc4984b15dc95d4bd5982e0e3c6054bd3883e0e52516c2010429248e2f185eb0cf50bae2f185eb0cf10346068846712460baa3a8cc4f007248849a2472d8262478c98a45ed8bca17b40ee81db0cf20952175c2eb01a206fc233879302621cb46274733895a1c84253472da69a4d448b780390e5a170412582810c4607d463d83128e5b040401c801b00420534066816d05ba158404a46238496068a2e0d2e318f60c3a283c153067111ae2d781770f6e11aa175c0d1037e04cc94385a32582155c10f846705d6119c90180d085d704ec981887d22f21f0498981db0a0d04561698bd281a3034408a82eb0ea10ca616e83d885d74b5c19482eb0b3a071c2e08817244a1be43c982d30bba2ce43248f9c80930124311432985b21702175c1c708ce1e4c2e0873305d62c1c8a088230ab20ca43968c39184a0b4c6b2472d9046071c39642eb88ce1e4c175926d05ca30e46228c2517aa17744118329263d1cce2e081c708ce1ccc8a088230ab20ca416982d9001e1cb45d68b8f1a6a2cd2396c59d0b961cb464747338b8228b46ca8bbb0b3a071c4148f350b96003c3998b39196a2e4a6cac2eb069e33ea6b2cbd50bba4c7a2e0c8170b8134d61f480691e0132d632683fb80d23c32194c32907f52f4e0e3882307b1006600c817d237520663a488188ea34b5c3a84bc5888e177245cc17b060907660eb81d906d91d460688de9176d1a560f583188d27070c8b744798b46144464d861b1e8111d62d1813d1b81045634a811482c71544783816323ad104e21f895d07fd06360c68586822b04f408a439588260c0a1c0c5e12481084e23a856708f104562d180d108ce04545db80bf1aa904563bc8dc081a3034410983950ea2071c2ce81150507205c1cd88b90b9104562ce81c70ea61a4c35586f90f2628b408a8283102e48942ee838116610a0e08a8a2d0ea61a4c35586f90f2649b42ee80bf102e42543238d34822b1a4c37c84670f9a41440e38749102e0f641e98283074204523a8c213072a1d4c5d580bf1a9110f621e875084270e541098bc5102e071c7d14bc5945a16740e386930d561be43e684670f262ff48e48817244a0f4c84a923b0742191c3248347196929862a09174945b071c40b82d307b1084e068818f0d261aac1098f9f01a204643498395145a1aac53087b721c61be43e6846715a743343684a619e7a30dc1a78cea906305fc3e4837a84270e9406886930d5628b43c984670f9a0e5437c8bfd0616084c1e7922321c620c47ff4a2d872a034434986ab02321ebc1d0839b1aca28b43db8f3d1b2928b66b283470f6e3cf461b49cba45203323d7c2d3079d0e5609e80d08517) (ReplayFast.packedGroup 6 0xd0450085990242072c5a845998ea6164c775895912c643cc47b882717a62982039cf230416280403984e106822d6c105855d0b32171c09b85978906475a270c20b0aba32841058a010b620d0427080671b1113862ae8597026e475c61f86fc8243236c6b040738aba32841a084e103961e4c345837f00e604842ca8d888d17480c6b141638f6e3bac250882706d206741b387d70e961a2c0a3809d198e0bd2090c79309c213440398d631b12365c6bf8c331b2101ce2ae81610b2e04dc03981630dfa1774009895d251a1d9c18281209e4733dc1054d0d8d56343267bc59d118504867b18ed71e423d247b7810f005a180c11a812110ae426a105c20b0c6e082c1a68cf7018232f457f84d522fe164c3a98b0309aa2bd4775895912be2be487989030c8e454267bc34d19ed3406307848a99ef2cfc675c34101962f6a234c3b708d132f636a88bd8906142a105ccbd0416204c45e842488cb028c23248bd967e1c661a68c07071e33da105ccbd041610961a0834d17ed082e65e8b3f06960d345e78c2f180e0e3c1bf87b71a02307c2a58647041630ac2c9875319d5082e2ce850b25461b542a8813d1bf6104c257874907ce30bc3c98c1f084a1c6410588bd057a0f1a786c0bf1a2d219e433819a9cbf12c47914defa4c2209a6f1cd591f89376e101878f076e0ce26e3cd5923fd366e2a38cde9a27164c53043f387e6087a09fc279016e04fa673c5931dd5337666e8def0c9a339a680d26d15f53376324864719b933de1db8f8499d745bc3ea4bd38282469209fc13b17a604fa66fc58f0b6d33563758fc48c6f204c91344db89b618da668c6f71f89331e88f8262997b16c446d4cb98f1e0ef43c98b22996f0e3c65ac3b71ed10d8e25f83629453099c941442f86820d3460040d18dd20eb2033c067085e03442ae81330382119c10f859d145130fe30f841302d10346068857111b604745be48db80ce10bc2ae859d0382171c2338131187e087c46d9202987f019c21781c1140204c42b88c3f23c60d2c1a08cb6987f019c2178571140230de1a08b5a98671aac6194c35a19a2d1a619d103248515c60688571023a019c21781c10b3a230c500857122da204c404854109fa03445c28b8116a62d943a986ab068a30d465a4571885e019c8b68809038230cc2b88753011304c41a5834102d232f40448b628ae330cc217806722da204c404855d0b3a07042e384af186e0d8c09888c3068205a42b892ff16a915c62c884f30d064bd42b84c39972602fc69d4c37986610bc033916d10260704098834102d24bfc5af4c3583821674461859109e6410497a8cbf186e33421b1c59107d2191c1b14c33885e28040334c318a8216442804c198f7a3c02609cdfb22b130463a383190fca18746ac44b5896a161a605c13122c52fce1a5834119712a4613d8d9a880b021403e840491eb192400643038ac2023c0f591d925c60c648e39264834304c4181821e823743cc0a58177072637740d08455023507e62d1855703f10eb63c783ad23fd10de0a8807d21b90c0e0a9878f060610dc86e43638a960d8a217c42f01a22dfc47a834b166523d621780d116fe019c986834116b910be47a842e951f327c04581bd23e24674968493d843e0f8438a48f580ce04c47868067037a24f2217c067085e235e09886bc885f10bc03381bd11ae0d041a588f5142b04c48f148f59bb233ac66f8cf7197246b46548cc691af119c901443387d2415a217c067037a03445478a911bca04c48f18cd50fba04c42ca84671b8e480c6ec864d1bb61d4c1f48501086623d428e88d7085e01940b449bb881e133498c493d869605a48f18a17142a01fc03a9210921f054c473c08f21b91f762b0808b121d1f2e1a580a68eef165477545bf8eee1d942fc453b8f7a26cc4da8f00893b152c2c883e90a021e6421544338a82344a033c0d10f96019c61f85bf086612744b6896b0d762bc224ec067187e167493681c520861ef4404913d2532172c294853b095e1fec36b849d137626f43de88cd0fc6186472f449d8fba191c4738457080e414424e48e788ce30c41f491ef1f1d1f7661a8c3908ae101c2c883e9092e24f447386a30cae3c943ee443380ce30fc5f9859d10121ef44b6896b06822bcc466878f0fc618643b2843297e7019c404920e8b7f03443e58067187e119c57b926d038a410c6088c190c8e12fc2df8c13181613445f98c148b7f49b46089043183212fc32381c50b3a115c20387bd101244f4828852924961272033cc3f00ce16fc5834c1782320c624a6c55909921712471c78f076e378a2dfc067187e16fa1b1c50111ea195c46b894d06c516fe05f8bee896b1f24709837b08c71a7c232406780ce49b488c8c3f08c62bfc3a985bf15fa30cc58184b5182d16fe61f806724da118c57f91190b3a16fc58186ab11c6305e57a8b3f17c9238e3a984f30b2a05dc1c7846b1a02218c22a8c170339118e033926d223230fc2318afd25e649b46198b03027613d42ce8467096a2bd43e490d4896b12d435584570b2a238c7754c338b3a30ca231c067027613d461f926d12da25ac2ac911908c62f961a08af291bf2bd48668af080cf165488c8c3f00ce1aac8a088df1f522f946118c2109e61d4c22b8d01180a0d0459f8bf497cb02fc5f392f117c9237e8bf859515fe2be41f487530c8e)) (q (ReplayFast.packedGroup 6 0x1f7e3bc813d08f21f7a531d221026202c45314d979e063f5410e8ff49b1714c40a891329ae307dc36b82b483371dfc290851d0f02066c6b7838b10061b5c37b919f1ae12a063de8a8315023c02443c7bd100e221a604d1591b8d023604682d5076e30247e24a8b8f7a2a345458f009b1300346e94d6d900e1ef48c94d6782fe48626b1c077023935862598f9697a700bc3f3c609213518461f48abe8bcf18240f240778fce285403b453ba666019a03bc7e705aa01da13ac869078d037626185ba80ef14ec1df8ce907622f4c04483bf19d21fcc3c9861108321f9c2f6834d0682358403b89b50032107405f80dd040a0ad487685e704e935861df83b719d126ce40488cc80ef01dc4d9841d069a26d24d9c34d136514ee3f38a1517a60d041a6853a811302247b04ce58e5e3dda44fd109113d2f5645b887e8fcf0d2c3f3482f880e20bc48388e5233d26ae0338ce490af130c5ea882e90a70e2c429448b823e215c24547e7817e029a0c3c34b069a2f1c4d589ad0f1e1f9a094c129030d2a3e8f88802941721b484d46118f262f4c3088a8f14153476678890697ab2f544864a8f826241040608a8e94172f4c308834b0262452c8f1816902fa05ec5058a0d21412f5649d8710903f166c40f914292bb019c60f468390124912308c61117a603042cd86830b62019c05f8d32926f088c7fe46118c220d340338bd48c2324dc308895c877f0efc1e18f5a8c232f4c95687c302fe48648dd80c122b64bec058817f0b521f0c8bd83b124460dec18582732186433c894861099ef376c483814119e343cc413493792ba0d3449b4c0984061bc4198825905fa44da388c649057e1c4249bcbd319720d041a5893721e6241c8528c0917f22f441c783b705aa33a68978f68926f0d2c1a087bd19d20e3c413814119e22f1c4da89b3011a24dc20ec41d237533c63c783b71f8a3da419c8297225d33a64dc89b719d22fc45e480190272107c6ed453b8f7a335429d4ceb881e4b92674c9b9136e00648a4817502f602ec854802917e201e40ae931a99c707840ef8374998f358c6688db8985b0e2c1c788030dee30b24aec34d12b929ae5368a6b183132e60608cb8979b0d2c1a68bcc997304f43bc8479234532d60718ed8996315dc3fe4c7b80ba085216fc2df011a3e4a61fc1eb250109a629985290cea31ea040c2cf1bb63e4c040826898670e4c42e4c2d985a130c25b8dba985b36b425d8dae94c727cc0a9816923d2298a615c58f0a8e364c35584c10b6a3cbc4844c258a56376a42ec58f10b92f660608d4097ab03046164bd3817e01cc0044ad39ada43646cf499d933a084a530c0c117c529368d9836892bb02fc5f048db80aa00a21b1c75306c51c662ca8f2889b30dfc59e442f826205a43b3807b21b6045c3cb4187830e4c8a044c3c51eed01ce0398088884b032c5a74073884a28041a6834b085e0e3c0398bd909b20e3c38c44d9878a32d2217c42500e60d0426c842f19ee35aa3b3c083026a05a2321c48323dd136659f8642884b109403988db1c1603045db4425884a022626c807301111366039842e884b109426c4761876e072c18a87b10e970bbc1b34425826201cc1a5874b071e0ef43c985d30ac245e498683b7039633c4671842523de3de4674474b99524c3466544d99972136238ccbef076e0b2c7ae44d989b201cc38c86428d531aa48a947198e322fbc05f8b068e330e3c8a990f3120e42949998d4f01963822321c073201d136609e83bd0f26168c0ca858503950f062c981218ea63baa039c07302420f041a080671b16032c685412182420f0409884d900e60ef43c986428d17169c4614643a3d22c8a2e3c3b11451136626c81638682058a26cc1310a8e163c2e3834b068205a46588d63011e1d4c6af850d09b235822e3c341149e293467f80c501961f022b8c6430ec10f06090813100e60ef43c98c2503971e3c1db83c08243072c0398599069a151c66f89090cae163c2b881cb02424bec1a08bf90b7a29845e383e7023227fc2d385c705d22fd491b8af28ae3072c03985710b330d345ea4571869a0d040b18bf08a83168c97c44d9819633fa0e5c34d039510962c2926883970c6c0908073039610942a3858f19be058c48484d90cae298408c8c2519a9058e2a38cdf121220d448388a721e6163c0bb838f06fe058a26ccc090b4604f495d8cd4884b019c61680c11601072e09087c919a904861a681cb02421e4c1de80731056082c0658bdc83970d3409084d919d504863c983bd00e620ac0e584fd0ea63e8c5fe8fa10242166421287530a82398c355857119be16f41a0934b1acd166638c87530a82398c355857119be16f49a58d1d017e2dc2090c4d90f260ef4039882b0682433409044d98f260ef4039882b22d5072e0e584d90b31171e1a08bf68b331e4c1de807310560d347bb837f06822fc226cc1cb0f260ef4039882b0e32072c3c983bd00e620ac26c8f7706fe13861a68c0889b3072c3c983bd00e620ac26c86ab1f42019c09e854719be130423c89090e92401a26cc34d181a082e1bf8f768397072c97d834d1855072e3c983bd00e620ac8b581cb0d562b4c7d041cba5f60d046cb41218da23e846868d0480e7082c2ae85b11e4601cc0e583410b32280431b8120839701cc105855d1942136427040739e46082c2ae85b100e6) (q (ReplayFast.packedGroup 6 0xdb40d082b1068204140de803b0f2616c407b89d313a2058c60040f786da06841588341020a0fe401d87930b62050c21289f3039615dc2be858508d214ec48390f3104e29f453f80f688d316142be8577158a2b1c07b44258286363c6b58d1d0a75096e8e3825a82c727cc0e585770afa161407b41058b6200ec0d081bd0562058c1b68793084a072c2bb857d0b0a02fc4f98a23144a03de1db80f70209109605f83410f290db61588341034206f48668b3f0f290c563a987d0856300ec08e81a0820b02c405d80bf020a24d41588028852f368486c8d6e83f314a496f8c128343065c2d8803b03a20fe42a3879303f205dc0d0838f062a20ac234858d0b6e241c87988a7104e05041b6878f076e1d844008339052e10921b6c5470b1a16dc48390f321b20d6429143158342058c1c7817706b2151c2d786eb08d216342db890721e6229c86c8827033a1464067852319aa3e1c1db87b10b020c5447d82ef08ae0db412e82b70e6a0b442a68d4688d3058c5cf41a18a8e18fc48390f312122e1486c88c708d600245a981a113062a342344a6f8cb617e2463cd6f150e2a140048469816a03142344303967e2dd20fcc1970b6200ec0e883f90606231c3c78153076e0ce4106931d167e27cc59e898520e106860a981a103f1231e46383410a45231e3c985b11646433429488c714de0d046884a6f8682341468482e91a060d2c85380a6860700ec1818b3f16c90c0e01d83f9032e16c40e88a970a8e1e4c5978da914de36846d18d5d0b1e14341a28d9f197e0c0c0044b2f8076365254bc55716ca231e2d1817f0f920ec454b837a8c7f337c2db858d1bad0ac610682b0880712ec5d043f981820fe4201803b0b62065c0e887bd03161e3c0a9931d0262169c05b80c708d2136627b8d2c884b0f1481643f98c7e0fe40b188c7037a10921fcc403167e18fc01d87930b62231c0de83f916ea2db43a981cb0f62196406584d887f3054c3c7931d026227cc2d384f50aae087c96083f89607349c187495792ae2dda386c6470e19255e2618b8087f305bc1fc89570f2d29be3a48753267a368a4c1c1e1268512a622f84a892ff1b243f2440388060d0431f48c7807616c40cb85168f6b3b4406e44038182100a3d9c547214a16ec06e84af097635fc6758d908f2b0d345ed46e78f6e163c66f86390fad19be2c585008c8b13ec27c83048c7f032c01d80088a472d8c0b18b508a3b48646e345178182074224fc6e7093d125633a844888fb09c464e446194e229bc780403b9b0600ea1afc7490a22122424180efa0c21f3c84840e981d203ba185c8c7123900ee01d817f0f920e6c1bd81c306160d7c27a85a31c26442a185c39b24460c040bf87c92432169c1af84f504a6161c3bd83e506150d7e0df83bd219a021a185c4611811094e2d3817f09ea04f423e851081b7107c19c403b837e070c2a3803b15ea2c0c06d8b070b1e337c3db8909106a094c57d846b0d563de457f425381962bc206dc95b15e6436487982e7120e429457f403b8386036c185825300763bec2a38495000a0e2c1a3915306be2d5a24acb63173e43641afc4c1165d00ee06d81c30616094c0a181bf0a8e16c42d7878f0742256c5ba8b9f02ee16342609291120e242448590f311ca240c8d38199019e4d3c2768ba900760d3c59c82d304060cc415c86d7233e145c28e835f0f3618f412a830920bd00ee3a4895b173e163423a803b17610c2e5dd895b1c1d094e0e1825306164b5c2a3863f213a2d8a185c253037e070c2a3895b061618fa01dc4f30e92256c4d389a507421e3c2a385af092a23643d8880300760d3c59c403b8742080c01d8330892b13cc0a185af092a1e54291463fa14a03745d88e0917250c2e4ad89a7134a0e840bb8143120e43cc0cc834f019e19bc59c425383864b5c5ba40db83860ef42d8825301b6364c5cd40db84a6151c66f8909106a241c879858f0386036c3db90d906162d5c23586ab1ef22d6a185c54719be241c879814302ee066406791530716163c48488350f6e23740e185b10f1e0c2c3a4875308ea2e5c2609115269e2e82185c1c3069e1f443558991131e2cb47b08b4281b73bec5b4897f1306036c3a4875308ea2db206dc3a10f1e1aac260854719be243449d8909106a163c1de834f0fa21ec43da87b310061b5c386870f0c7e191406d42538a8e337c129890721e643640e1830b0807032c59d430b84a6151c66f890721e6050c0bb8199019e454c1c5834f0616032c053430b838624c43c781bf077a100c16982031bb60cc415c852b03c20bf401d8f2f1ab20c2c6fd80869263032c4bc4253837e070c5b88931019e0d3c1298efb868e2d42129cb2705a60e944c0898504060cc415c8efb0e860c241298d589df70e9410183311302261401d49318286070c4988b6b0dee0d3c1a38b271e522d42498c54719be241c87981990ade15b44858903121220d4472858f097624c47da849b0a3a2d9c79287490ea63bec5b64f798fa21d2423a49f3825627ca7b0c78f08063cbe0c780b5018a27cc014466f85a6080c19882b905fa00ec6ac862104a7184c900403b9bb6057410182d305fa35640f783192402094c337803a9e530b4c1d2878f04060ae415980cb01553c968a7879a9e471d4c3cd44c588be13148fe4f0381560aca76cc78f07422002704c18f04f1) (ReplayFast.packedGroup 6 0x20020c3c187089a066e1d88ca6830f061c0de819b265d100e2dc90a50805066e59f8461011a061c0de845908b61e0c23487830f920ec440191010dae163c3c185a702fe1f2426c90cd0dea1bc40cd85b9214a12ec1618ba08337158c48390f311ca2cec854856d168a25dc9738b41025204c486b80b70f560c640cd9112893b1e0c234c6f707bd11860c381bf1b29116e0658b4c88b346ac226c187037a02348668b4c880b151429e8df087f31b5c1efc3b123fd09ce3758ff084a7197c3d64187830e065c2d883bd0a2d07e68928cde830f061c0e18d94830f065c2d881d1219a061c04341a18b1e162c708418782fe1f241cd837b04e6488c18092190b4e136409e81f904a61dec28e4163902a32b20a4c54919bd041604781a0811b03dc2d483f90a8e04140b183df037a0524202838f030e0234234858d0b6e241c879882722a605045e3878f06964c744d680a704d31ef47e28edb0dea3e52046c38f0f3e0d043de8547011a16342db890721e6209c8a981411bb602fc5ed408d871e0d04134844d214a1ecc55d8abd011911361c7890721e6454c5fb89bf13820232134ce070d5230ba0c3c149030e138c134919c880b03dc1fc810502c60f7c0de8149080a0d341a58bc8880b0d043de844d069a26e44db808c83b31334675414986821ef42d4854708b210140bb838f08b611842c685b7120e242448590f3114e237432b91a1104e454c0a0851f0292051c24e81d91bb60d2c99a8bd0893b151c1a0845908c216342db890721e6209c0a08bcd0682376c22c446188c211a61a6834b179d11862308547266a33dc85280dd1c0d11861a68c1e88b710141c7834108b21e3c3de85470f2616c44038d6d0fbe1fec2b286d708b616342db890721e6239441391530282147c05e919f13863c0222dc5a91a6a0e3c22d846122a643cc69e8907228d11863de89bf13823c0222dc7bd15422a8c7804405868211643c7854708b611847869009097a151c2c685b712164684484865711ba241c87987bd0b524cd4234864709c20fa428c840488d312f42c68c0d1b7a469c1f4856d080911863de88071ada29ac3ef88cd0ff61d2436b84610b1a12f4417850d1b7111863de846088b70d0422c878f0f7a151c1c588030ffa1b5c403845b08d216342db8907121a239449d849d097a397c28187110dee3312281c8531b7512761c588030dae33046d78c2d0e2111a66d58cc310ae36da22dc34108b21e3c3de838b0ffa201c40186d70b52151c99a845b0b1a16dc48388e508d2397c663850d123e1d243f28691182e18740f586ce88d30d34602445b869a301a22cc7bd0b52151c2268177071e11642c685b7120e242448590f3114e237432b91a1104e454c28f8149028e2fd40ec933517f111663de8d7b14ae29645fb8f0122a61ed46c6444d869a2fc21efc0f702c6041401d83f90b62065c0e8813107be158422689f302a6243c957898321ba01f40428029016a1f2a226c3df193e04c4226834116b6429448390f3104e0504473834b164911361a08b5087bf1ef42d4854708d216342db89071212242c87988a711ba195c8d0850302ee0e3c413851f0292051c24e851b03b20d2c29041d9897a16342a383e90a1a10143a6856b07be116422d81d90899148664f930d1661146e986834b165512762a384690b1a16dc48390f30a06209c28f890b2342242432b8341193e23f45ad849d16a9140e2a384690b1a16dc48591a11212195c46e8c9f02621ef42d4850313062db44c28b671e0212f41f48b71080a191c28cc56d0b55140e2a3858d0b6e241c47287bd07164c143c788030dae2d9c72f86f716d511a664f81310f7a151c4c18b69172e26445c390a51e02241c4858b9b21e6240c3238b43104e14841a5879b20ea2cb2226c58b0a8e19bc281842d08561d540168570880b30c42e6847082c704140b181bd167e0d048668b3a852f13042b4416381ee1f0c0bf803b255a2cfc08281970b6207441a083f9052e16a42a380bf020e03fc3ba84050b1a16dc48488dd1a12058c681844d178e05fc90c83b124460dec1808662880b2cfc1a08d04852f16a409e877908f2430a0b1c58d02c5041601d80f70b520fe42a38b2f0b5e06f40988c9f052e04144f9878f02a64c7428c84690ac24374957840488d316c46c484c10a8e16342db89090cae1e4c278851b07c22a341758a83252e11a228dc7bd0b5218fa28cc78f02a64c7464f87bd0a323c041c0c561255d066e047831921ba07b444c410580762cbc2a383f901ee16a42d781bd02620a5c2c685b7120e43cc29d890b1206239464f87bd0b62062c3ba81050cce3624360819b0a361e6c3a4831906261f9414380430702252c27d83048a37158431e86490a36023c29146c18982151c2c685b71216240c48488dd0ada05dc23b8d5d0d461e041a287e5001232fc3a481eb0596023c8af879a8ccf1ef42d488071e021f8c01180150d8104162c685b7120e43cc333890911ba1ef42d485b10a322b4c4ab84f10209199e6d190d91ae50a5e64f87bd150e2a146e790a5120e43cc14b863f9f8a3b6c60845af807616c40cb811d03a114ee53490d914a1148e65f90d9196514662c687bd100e2a2c5408919119911a661884258f3241e21b6c66714dd0ac60218a9083431584933816e82c712f4082c3e908e63af48c340f7831e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c203ec8fd023216740e0819502fa05ec47e811903822a0444c8085015228042ce88c3087e0a3426a807d24da1064545916d10262f1440b855d227a05842d881950a76033410885ef1ebe2aec57f83891eb63d641ad8b648713406c81390152056180401a885310b620ec46788b307da0e2403386ab17712bfe9828f5c95770efc4f1c17913ca278c86d4a9782a2255244cc1c1150245b42ae80390206147404a815100b6016472b88990a71265e2328586815303f402a859d012a13240ca80a902f203ca4cac1c1150203f402a81310b3a031497680b5012a132407948fd838204c478f421183822a0409888cd043e16740ca817b016a28048b6855d227a2a2c108932904f6178c97145ef97fa17ba466c483087e227690183fc84231fcc15a90ad042122663f887ef057121a62ce86b88eeb07740ef82b48d7305346c543f78fd60fda311c073161510760a99165189e14a467943ef8262313c311830e846308c41138faa831300a40c48d98836b06d415343558e3a1832192c355064a0bd2185c02d0bfe109c27f83ef0616194a056c7bd0b5205e40d9913d10121494294852b0ff602b4220425b835e1a0420e41ed8d56352a041c083026a07b412d43cd82620c4a16ec4c10b7107e60fc8962800b00145d580c916fa205c5a383a5059a071c1ea40f79052489a002cb4701922df40028b190eea1ae44088baf01ee0f3416e8b31068a2d6c3c7815b06720a540d440f7800a2c640648b7d0eea06c406483cf16f900160648b7d0eea1ae44088baf000a03dc1e782cd168d1dd606483a516f91ae60648b7d19da2d1a201c195022304e40884099874e205404c85370e890bde4089208819303244cb89950f7a0bdc5d788050d72477217bcc370192265c4ca8b470b5209a2064c899175a0bdc5d58bb10b1e30d45b688690f6e0dfc3c783b7168e100c484883508b22e5c2d98b19132e26540ad83b70f1e0cd419c82fb041a03222d9c90721e605dc1c7882702821dd2201c5b90b66100c2608b8b0dee13145cb4899913a2c640bc8997132a21a40ad83b9035622645a3489d85ee2eac47e86eb152d0bde44e8bb110121ef455d8b190b620bdc5cb8067175e1db4466489d90d222745988b03261a2bfa581c997132a0d343ec8bae913b22741a48afe913b1f3455d8b19113a2ebc0e0807295a7133c0a2475d8f06203c3ae4ac58b3a06cc2e44abba27221a254bc80d0c360edc434460d8c1a1f147f8486996b60cfc57f834110d22eba3ecc3b70fb1227644e886916f922764cb8995168e06fc53780c5016a2272434ca8b1756158c4cb899502623c248c68731175a2ec458c858f15762d6c0a98ca916da05dc1c7837f10d20f1c15f8a969577158c0988731163246345d88997132a3c245d68a8b17560e4461a8b6d154343643db837f21e622ea54bcddb16612a461db8ca69517203c8b64a85877643e2540c55d194129f60a78a6f82623b8247ecbaf103703dc03943ab875643e2337c15b0cdd1e3640d9198892f0ed447e42f785ee4b5c5be42f785ee1ef44cb8995092e2ebc40286b9870a23322b4c1b30ad1125e24b8bab101245b44828aff068e2d6a24bc2f70dd62eb437b8ba10dae12ec24b83410e222d6c598930d069a2bfa17bc995132e0bdc5be87bd1f8a2d6c35c880506822eba35cc7bd132a265c2d491810f121e3485a87e285ef1ef42d4880b05ee1ae43f142f78f7a202c17b9159230119f633e8802819302e406480288dfb12cc94886cf120d0efe1df8ce88c371e0c40044898c36144437e84890aa63d02350c4f709f215ec2be86a0858f182c1634a6b8c2a100252bc68d1fd127468868910858f13fc41682c70ebd270e4db8f6906b60d947a849bf82c2214a4dbc35b06c23d4a4d9c68d04c92116422909a92ff18b410c88e8911312b4275484f909e00cc01b8f36909f3cac01a8fc285eb1d0417a40d5813a252406a884f11111ece18f87b29297086c84d487f90fe222c131c1fd000e098a49fc15b0d8616140d5493987761bdc078927a926b1484622849892330e9c002490f835e110247ec15b01e2231e0bc81aa913327cc06280e4909305b4424816888274cf410f861f0266168c2ab81c102d2104c36a4883876a43e2437c133037e4a1a42bc5b1260e2cdc03380cb1659214e087811e8fbf009400b80cc8f97187c7a047c38b2a115c25986ab246216e23dac3b3030a2f7c863853724c51ece88491231fca175c17a432b8a8e191c2d9832b0f351ea63de8807024504460c78110896b1f2425a479f84423fe23cac17909b11dd648388a706ce0bbc19a47618a8e16ea3aac58502f6362a37ac3a10f1e20442aa92088de3156c2ce85c48db3158c3d441a782f2069a289c7bd1365125e49c893f11ca44942dc85bb0ace144c24b46cf8b5a16348f946c38f1e200a360c1b31e691aa62ce81c70b9119be0d990a28cd71f243fd418190de060497046658ab6203c2e4431396060c4a0cec177071e0672331c1530f0e4c7231fc5a712fd17364088783242516be4798de28b5719ac32f88f28ae3163c2dc456ba36a454a2b4c8090cc914ee0bf931282c70e940b145238a8e3762290c53f245d147607a93168a37158498145198e36441a28bc1dd2001140e1f186c289c306bc441446981764702230c54b23ed116e2a186d888b31654921444d9e86) (ReplayFast.packedGroup 6 0xe44690875900112856080834717dd1cc60808bef0c6e0d1c6ad450f9a421d641d7c33f0011035e5a781af1496292405d80d685ef0eec927410182022d3a0acc1330aae1cc209bc1370a1d04060ac8009020234440c0c1bd14c504060ac80090202356c5248a4b05ed040618d81811a76056400481bd002235545258a49189e285403a807f0182040c08080a708d235141fe864d1a9e12f41f48efc830305649a9800882b305641de81bd075e318c6b181811ab523460468f968303292c52486c682b3292c52487151a9e00446aa8b6b18c6053c0ac817d0da2030439681811a76033c6a38d45014e23446ad4b6b96da34440988b6a96db34840bb838f149629248c287151a9d2dae1de81bd12a638946ad4b5f901a3e1a5adcc63226206bc5a746d181c2243a31bcee7038a2d3a311c55b104a34aa010c3a10041104e0a784128373004431181b90da234e20dcc623037234dc40986371a6616c42ce80670b924a5462b46d18c4606e469b859d21c906e63118b410c462d6c00481b91a6644b42ad8d391ac6315c8e683411a0506e631186d118ae2dac5f08b5b001206e419f8d028da32dac3118b5f1a761aac37c84670da22d6c00480771a72203c7d04b6b8c462d025afc6231682188c1b88d390b62019c62b8a2f1462096a311c62324da2bc2311c55916b644f493680090c4644c419f8b3a8c471674311866516992d6e5ad8559102e1aa25adc5b1103a34e45a092d918ae019c699881724892d1e0ad878712a12d161dc92069663184c5814b2f803e009c0af80bc8b571e0c2af85ab0f592c961188ee2963304c44c14b038f06186c69887fc85ef1e0c17b4affa1ee43645ed4abb899647f247dc6130efa17a62f4867e887b120c21e4491892223ea54dc7bd0b0d20b601a882c8f67043c3d94941a2122502465c43f113a024a1ffc615008a0ffc64d88ca951700f495e4a818ca6248403749d59f461e647ce41b98372275253ed07b209d215e0bc885694030394870481b8f9a206a4fbc6812371278e08c89df8b3a06cc92c49dd83822a024eac0df1e6126564b2853892a706f403b493582ee0dfc43348fd8b5234d2478ce910f9e3a623dfc45712691d1e3df874680f301e48dc48ed836e0eba466c753022523162aa877311891136928844c84271f3c10948bf8ac605ba0c0c563030122ce2a5875324590bde1d2856305ed0e161c291de913302346b1486981be243a06bc3bb01ad215e0d6914a8f2f06b453e4737827a43fa396c1bd14291b1e0de8170875f037c1d7460d85b20f522f7c17710b9157699f8b5e82e3158c05880bb02e201d4850812f029a3b820b8c8f102e114d63c18cb10cc9131e0f081dd066110760c287c907660dea131c62d0d1e098a209c1ad08810c4e046806685db183439b411b877603c440185810b0a12b429a81aa804306fc20e4011802215740e088be80232a2c20981c1150a04c42ce8151002227dc4fc91eb18c10046545916d1026205c0088021098e104c2ae81c115020bb4500859d227a14d446189a116e62ef44d18bb9173a2d8418984590b2a13ac90189590dee046c279800485db04c40e0855d01960bb445f876723f605344d089a30f2d17b61bf8d1e8b830e441c78d688827104c2638021002245b440b88130aba070489e8a8b150a01cc50085c1026207042ae80cb05da22fc3b391fb029a016c4ec87968b830d04634441388ce104c0e085ed0022157489e859d1516230c50081310bde22fc8b8824b029a17022f7c131098e00448b688171026070417686f712a6160c2c285ef23e244144018299095917be09889530b0607040628a810992265464980948bdb00841a08a85038245b440988170022131c2338a8109d616c4033859d038228044ee89df0625131e0e08a8102120042146c4710df610aa010c01103822a04084802082fb053c4874021838245b440b859d151616c44618a0102620a340be80cb12a64bb43968021098e0d146b744c780ce10be1a28c6482fb05f48b6428d940207042ce88c3002245b440b88130aba44f45458a9b153a0a3406582ed117e1d9c217814d10d20e263e28304851b04c454d8a9d06260a340048dd51b96480c6ef83e91bce37ac3558a9d153604c446191eb23de006c8fd85ef19b2192c84043138262410428d91eb05d90a362ee825102d108460398b0c80fb355c0398c5e80b7291c03989da804300846254011826201f48b68817102615740e0913d15162a04008851b23f605440b581030a3a016c22082110012032c4a984eb0afe160c25687ef152d08460e0828d06262c22008c1c1150204c4008810302d105f640b8008802315740e0916d15021674409881700fa00440988a01118644f45458211208222fc3b391710bda05344668029043e05f2108c1310b3a070410886c7018a254c976817b051a0c4c4ea89d700510c4e0e0885700e633e2146c2bf177201cc58e4211826216c400480c50196254c4f18b7900ce2e0a010ccd900ce333a008c0b1016a004482086c70011004605080b1016e00940118021002213ac10888ed0fd6362c45f42118a6a22fa03ed16d102615740e0913d0b3a2a2c540807d1186280409891e3208222fc3b39171119a47ec0a68211098e1cb40ca4211843e17b409884eb016e00a40bec5f5060a0c4a054cb1100ce2de203ec07d0382)) (q (ReplayFast.packedGroup 6 0x37222d0c3a519d9143e3c188112479139625d8b8e89af023c33b92b28643204430d40c985361ff204dc0c90136156c19084d70b42274c3c689b489af026c26b80110636156c28743218136156c26b8321019204242d084e50a1f1e0c59744e58ab613944e088d912d913963e685f10bc6119c22b859509ca273436584590d5625644078ecd1bb913964b6838f1326050400b801f104a27b428784e5137a26b404b84b1126a08dc78545a18022026a2b3c0c11335026e04d80c913924a7c52f833d142e1cb44cd44d7813603243cb83d113910c8604d89f1019200444d4409b8212026c2d9832109ae46344fe44d78212026c2d9832107c21e0c96d8141104e219487988eb120e429426b8a490b7216848ce86be89af0f842b3858d043e2b740028abd23be135c36b92e715510c8696d814107c613dc2b1929d0f06163c1bf87b70f2616b41f08017004e009400f867116b20e3435789071212244c45388e5106a23043eb8eeb078e1d2419e86d913ae203409b894313ea27bc4f486ff09e614f420392e711f215b419083668d5f163c50385b913d212bc95289708ce3163c1bf87b7071e05dc413886321e622a441a890711760d9c1b487d71dd642942dc87410d1a1814259875b128a1aba2d9c09b019204244d4817714c61edc1bf858f0f0619c448385b321e642a44da4671940e19c42dc45b3876e16ca531c0c9013626a40bb838f07c2274c53985a1138e487c653814b076e26d204dc0c90212298c04d8edd13a5026e2c78a630f060b0c4e38a89121220d4553809b13992a9e22c89b101962702544ca071a4619c64de84af097619c44e64a498212281c55b85b9095e12ec52492a5177529ce08484bb14922732531c14f25b5292608484b7095e48743388ab693db137c33848d9838a44b235fc4bb15b1032608485ad13da1edc35f838f21ee05dc431885d106a03241618ad509e6164c46c8457259903262ad880f2222079c3a48ce70586032235fc6bf13da29244f8880f0ab644444b84a498a92163c66f8909106a3bac3a48a49195620344fa845913d6032c4ed4a498f0629246ed834913ad29260b08017004e009400f815f017a292419f8b5894930e3c0bb885d067e297a4f6c6bf0f060584013801f13da057c59780bd0aaa29241c691d113fa2b8c56e8a5b82ee4612524d1d114cd27b654886bf13fa050c41390f3120e0b0c56e90a515c6156c4079111134d1afe19f86be938b0f841f285a7091923363c1809a8d7f0d241dd924f12fa2d1c4ba450ba39a266a04dc80d01350f462ad880f158904261e888cd138a2b3c407855b0f061afc53980bd0282042454483e1158a27b441391d110c62b4441a850b1592462c51bc74919cd27161e889c502120d345444a118f9216740bf84d893271e1c05e4953835e0652466c3d1138a042454488cd069a2b3a466cacb07a227144668a7302122a2459f833f14b523361e889c502122a2446689ed067e296c8e68992919b0f444e28109151205dc1c7885d23a22b4235fd16b1c7e2cba2e3c83519cd0f461e8801115950f460848a8907a22b3c2e38ad1255627b44a989928b8f0f4456781091512206c4f681ad02122a2440d89ed22620d0452d43d187c2087c5648109151213dc1f1856325b64a740a78a5b13da0e448c2817502ee29cc3e484d90b8e28da199c18509b1042619981091e9a2b42141c54702322332084c28315960f4456786bf06664bec1418acb07a22b3c35f833302fe163c2a38ac90ea6292408c81950b4e2ae42868aa70212264c1e88acf07c2488491b89c5069e2842084c33302fe0a0c56583d1159e1afc5248119032a169c55c8ac90ea61f342fa85e30efa17c456692d30d961304355908f021213b2524c3d1159e2b241418acb07df151c46642838666071c2ce828286674b5c1e88acf0666296c01385f5060a0f341a389c4879b0f842fa821f07990cce1998acb07a22b3c35f83a114920f3a09bc557026d0cce1d08332817b156c05e43d187a22b44651899287a30f443ac8a7287a30f444f681b11dc90f461ac881d159617d4013817710220f4452d83050726298c95f81bf07de0f62531c85d13890f4640883a107a229261668a368dc30f8410f46df82b602f235fc03b036227b22bcc5792571175636f85d50dc11ade35f86b6942b120c44e483d8a7e191c791481f8ce61ce23b2c82911a903ee258840709e616441f480fb10791d1e76f82231f551a0e17283ce8c6f0cfc1a08bec86e30dc40e383710c6e1a0c06b47318ed61f82341c1c50d062cec1a080088d0747445a6437181ae0dc4341881f0b3620243de913d0a52455c8c0437181ae453406b863715e22cec1b8866f868e2d3231bc90501ad188e3b287468a1f1e1c31140d78202355406b8d11076e18dc6ad866f18c60ccc5a783d7838a358a199c1c7066504061eb800902022fbc28786f58692029a287c0d71a22143c6ad8b5b07ae02346b18b4e8a1f143c69083d70012035c688810117de2d1c63190f721e60b0c48390a51a9d143e06b90b11a210f5e1eb80d71a220e7c63183bd0202292c524808d010e1bd46ad43d7969e035c68883a105b2143c6ad881107ad143e06b8d1102022fbc5258a49069e029c7838dda81af035c631810117de1cc46aa8a151ab6298c1618d4f230a05dc2874a63942a356c06b8c630726) (ReplayFast.packedGroup 6 0xa3402d81091132030428681af13ea27f44f584bb0f7a03b4486893b1f8a1b5c38889db05be275a286c077113202fc89889da89bf01dc08e805b10360dfc3db83e10cb21d243a9842513de4734002428d8212047402d8077051a137c28683e10a961ea44d387b706fe19643a48753084a00122a5c11d00ee137c084805b051a14342a5881b134e23f44bc454b89be047403b810900b60a344b8850d8182473444c89eb0a8e16346e48909106a23844fe81210e8227ba26fc28d00ee016c26f814f0a1a030455f91cd00ce27c2286c4df00b6053c4cd44df8a1a016a146c07700b6047414684df0a1b3b5495a899a89bf16640a7d26d029d0a3603b811d0212005c0138025003e151c1468341136a137c2dd8907121243cc41a90f716b24aac53387b706fe163c09087d50e92234226fc4b312fa030452c449593524aac4e944258aa64a2a146c07700b6047495a834112f905f695589a6829f0f8400b83e3003e156424a84df0eb503ee2b0929c80ef026c08e807715c2042402d80fb139e1d0456d90a5120e43cc87b89f9067e29948e689a281f71d0456d856101f62b9495a89a281f72b841f284f707c612ec6918909106a4abc53280c313f24aac0bc814f21f22bac3fa84590b4e2b0a061c38d14b501de04d805b24da268a02dc11d0136042407d805b018601dc0be828d15c22acc2a286e1139e037448390f321ee4aac4fc428d80ee1b8408e80fb00b6030c03b842500b6030c955828d09cf27c4246c067157d1096084809b02fa151c25d85bb120e43cc1a6842502820d041a589b51bb626b2212c827255626a20becaaf15ca2b7c2a584b70dc227342dd890721e643dc95589f480ef016c07d848d254e139c0be852301360bac1f08077155e2b7c56c8ac10b160fa4212850c80ef016c07d848d254e139c08e80c302fa026c17587bd0aca1b5c03b83e10c8e41e42b383e91f8a0d0452e45679f8a0d0452c45658136159c95384e70a460bac08483e1002e009c012801f0b4a191c83c908b0fe61fbc839838f071a171c2ed89eb1f66296469186df121a159449d930d0e22283a2edc0ed237e397a2e3c61115a9169604d8567254e139c175810915562aa45518d2308ae243449d8711141a28c416585a52062422c3f983c320e516965558aa91a46243449d8a310e22283448488dd0b160b2c23b870920661fcc3f79029071e0e344f48a550dbe4c342b24567a54e139c1758109211a22bc323864915522a8c5068d230b16115c48488dd14620b2c81a870908ed01de55592ab00ee27a2246c0fb00b6030c2d283e107ca0304277848d0d9225e2146c05b0acd05f604d80de826f12ec691890b2342242446e858b0a8a101c22b83e9051a20ba06fc9a3017e291a061c05b013603ec175811d02120f6c41580c3026e05f45708967156606845758adb0976280c3db837f121220d477587d70eae1d3c3528a4701be192c32087091436176c0f5886b03ca0b2c7dd417d8bea178c02d809b023a03ec41580c30efa0bac0be88af15c64b0c56a417d8bea178c02d81090136047407d882b018604dc3be82eb07c205f455b8add0c8e420c84b84ff1e8e04c41a689d282fb042404d811d01f6016c41580c3026e12ec29182eb06fe163c2da8909106a3bac3a98aa90c8e419a09bcaaf15ca2b7c5748ad9096e348c3a985c71211030e04d810907c2030c5578ae515be2ba425b858f1406242441a8eeb0e9204dc1a689cc8187026c08483e107ca05f45708ab315d612ec50187b706fe163c484883508b21f5c56186a3148e167c24680c309dd05f62d1834d01360bac96092b713a6037e1bf906680b7047407d809b02fa037c3ca81c5017e016a3cac59d0f7a202485c87e281bf16743ca80df036611040d3852b0fda2b120bec011013605f207dc11d013603ec430801102fb25b41a689a281f7047404d80fb15662aac03b89e901362acc9558ab706fe1edc1f086590e921d4c3c68aa880ef023403b898c81f703ec43281090a8a372448388e525ba033c879858d08ae047404d886911b223e4532838d02fa434c4fc417d82fa0cfc4e748f991f227e40ad890e91f312844708aea91b315146e4890711ca4b740678909106a16342fa85e311b2243c0be852b02b64aac96f877d11f21edc1bf87d50ea6234449ac33f138d23e64e988eb868e299a46cc5451b92241c4728e5f0dae4b740678909106a23ac03b88d891d70c4c46cc8d913fa23f44ed48d98b1a1edc1bf87d505d20d043a488d890d303ec432810908ce047404d84e90a8a372448488350b1a21a44d387b706fe1f544d18749134e0f843a9878d000923661f088d10d7e1e344f748d187c21e3452e486990d2268a463c15b118d21a625b92ab100e23444b84865821203ec08e809b10ca2644084809b023a03ec4988865896e03045618869158e1edc1bf858f1406242441a88650fa921a63b0890721e64aac65788e113d60e2c8698a5890cb1d241f08ac30ea62af43c6c13d18d903ee966809b0212266c570806713e221a4570854b0b5a14ac0a0815b14be1e0407d92df15a91d6e048844a8e83154c96f411d823a262235fc3b9127d15462a892de892b0f841f1855909be1252357c53d0a1919c67b489b71ec9026e04d867112f219de40885a08ce3026c40881c3074a183204dc09b1312026c08e45b3920e))) (q (q (ReplayFast.packedGroup 6 0x26e41a3839f149d01de0a7809b00b601dc5348099069a26e204cca85029d024604c8aa880ef1f2419985a301ee4aac2fa809b0f26178c3be8163076616c408483e107c643e414684b300ee14ac29b8e3f1f0220ac36b87210e3620bc2248091068e295203bc10901364aac3e483330b12151c2db890711ca058c1d985b121f20a3425984570bea1e4c2f1877d1216240c0c285f10356033c20e807716461ed415086d30efe20ac37c92dd24aa1264205840d020228ec2a385bd0ea624541f5879b0ca2246c88488ff1fb21b6c3438ff6851b29641a389c082c74aac3e485b101361e4c0e5414f829e016c4f087c9004e005c00f8025051a2d6404d834102c62792146c28d00b6278404d8c0b255a1e4c1f085f50bc6087c3be428d8136016c4f089a9002e009c012801f02fe0d1c8be8b58829f0b644d4814f0136016c4f08017004e009400f916b05190b660a7809b00b627844fa879307c217c42fa85e3043e03dc95689ef0d960ca44fe877d2591053e084814f13e227d425d805b13c20f8416c821f13de162c691890911ba03dc95689eb0652443a16cc05b13c2026c4d482d9002e009c012801f075a0a3216cc09b00b6278400b8027004a007c3f9834724460be45ac428d868e2d620a7c05b1422278204dc14f0136016c146880f0ab644444c2428d829e1d7404d414f829e016c53b83b1029e016c53b87c9207a28fa0cdd0cd147d053e14682f7029e066c02d82d914e1066e04d814f07f6016c084845d03361e0c3e18a7f25ae477c6538a690dae0edc1e48a4f0abe0cf459784d71411066e04d83fb08ba04240cd87c3219a035a22ec10900b629e43ac8a9909661e0c1ef86d7105e2abc2af845d167e2cba22ec55f09ee0f8c94e84d70aba0cf450c43fb80b6026c14686eb070202fc51243c994e229b42a28e5f11ca16ca1c0c783101a19aa194c9eb0d5627f216cd0cd14690a3602d8985219a25e20e6d2ad134d053e07b80c10243016c4c240f78f920f9427b817f08b9026e02d8a7b219a291a03bc7c906660ecc514405b80b64b5c03b805b013603dc4fc92d9134503de0e68077013604845708aeb00b604240bb814f139e21741c980f6829f05dc3db83e1043e2b6c279853d0dfa053c56141cd80ee026c0908ae115d6042457281cd0f862b0a0e6c0770136053e0658a468243016c0e38077013604840a78817248a268a0a7c09b00ee016c2a88adb038e167457585f10bc62b0c365881715ca1aac1f09225124e2aca090c05b00ee026c41488d5134503de23f8a64812f0d1450e409187c227044de89d3138e12c43a983e920f901de02d809b021217d42f585e30122025c03b81210b3a053c0e38551105203dc46a85cb0efa12bc3ef83290cfe0734002898d0c9a269c3a98f9a839b28345098a0f11662872090c1cd024101de0e6809700ee016c4108067051a221c55f428d838e03dc46a8990839b01dc0468097039a0d6401385f5060a016c40a8f67051a0d6c7bb428da2c2016a0e6c09708fe016a04bc09100ee05dc02d8097039a0a3456f89cd011a202c574885d072615744cf82d907390b7e3db8c42851b0b7c1c08109051a12ec03b808d039a024402d85f10bc61d8448390f30792270440584570b1a274c3658ddd0d5639721e4c05b22a60e2c96a42df82120a3403b808d01220b7c02d438182120a3403b808d0122016c06082df92da12ec3b0890721e6454c1c58faf12f10a3604b8121824201da0e6c09700ee0484084805b00ee025c0e684bb0ec2241c87990d9051a25f49588a20851b01dc04685471cc604240bb805b07421e3c3fe87b10dfa016c1d0860d126226420e6c3bd001a2b04060899e8243019c9664115822a191c3268a18822b2abc3248a0c812f016c04d8097102e045208ecad90ea62ba208ac5510bea178c3be81c70b3a489417589d481331d4c55b4097a5ae016a048c05b013606fc1ac85f5004e178c01083050262313c1e685a910161ef49a383d915164c2203bc11d00ee026402d407780b602440dd809b00b602442a885f50bc627d44f7809713fa1df43a9807713d20bac3238817212d01de0e384d500ed025e4fa809b00b602440e3859d104648941758115038e1674411922513d2191c0e689a9002e007c4eb809707f50246048811d93b602fc4b8409180b606c408e83a70f5e026c2f185eb0cf6016c955828d074e1d140908359004e17d41cf8305077a0f8400b801f05be024493384ef138a43bc1c09073208a0d6c82c438199ba23d428142dfa5b2016a146c5f10bc61b2c0bec0cb0d99048602d81b122b904761fa805a80ef27ac4fa85f10bea178c2a889fd0efa1b2c4f787530791016e0be8121051a01dc02d811d01360b7c1c0850b13e10e06963913912e10b7e03392cd258e264426a81c1069a25b20bec121051a016c04d817d14be4b1c4be417d823a0d0403b4121851a01dc02d811d0212151c0be82df09be048454285bb120e25c487990d912f9048626f85470b76241c879812121ee43644da41218a8e04842dd42df82fa01dc2a3811d051a016c08488990182235c09087611b9212ec560412182421d0416f4121921220d42c58121069a125216fc93514b905f602d838105be25b403b8547023a042414684df0b76241c87990f702f9137e25d899e82fb25c426f817c85bf137c03b8547023a) (ReplayFast.packedGroup 6 0x13c31581f71d02109c0378847221207fc18f83091cf507de02781d51cce0c34721802d09ea0d4c20c830900de0b2473d41f584520754733857d09ea14b42b985251d16089c0fa8217047e09347358e850bfe1e640fb804906a61144240824a83ef3a143158e19009e07547338e81084e194c48d910903fe0c7c1838e7a83eb075473380471d163864296852f0a4a43f40fa8e810c2e3a143d5844f0f3208f40fb422784523864721802d03aa399c27a85310a4a05940b78227042e08fc1268e6b1d0a013c31585ff0f320c2c740835308322a02113c2291c3205940ea8e670afa13d429790fd1d0213fc5e88227052508a60ea8e670afa15cc114830d1d160d7c545861d049739f43f283971d0d08a60ea8e670502390c0ea8e67049613d429785251516451487e86211d0a3a0474587ab09fe1e6467782291cd6470c99080ff00090d7e0ea82811ccd0cce27a833285270a4c73541d59cfa075473c83c50456106c1af436f87963a321afc1d51cf208ac0f181e506be1824743435f89ea00dc8948e8083ab0754735857d0a5e0a4a199c419084e10a474086431d050a6e026806c83ef109c67041d589ea0dbc0fb829b05320d7c0ea831f1cf613e418d84fb060a39f41ac887111620cca14dc35f03aa0c7c73d84f9063613ec1828e7d06b221c4458829b0667445c73c429b84360d7c1998e81006e38c44228e89053607da0eac35f10d644240fb821b03a90abe70c8e810a5a1494741844b08462caa0eac85903aa18b40298e89055e38c21cbc7cf01ad0cce43a890110e6213410d84f5008a0e6474183971d0a3e945358e19083200bc027806f06650e6602284f5087a120c7428d7507fa18ac74584190f32194a1cbc4f522523a1c022862b0e0e194432784190f323db4745435f86be13d41b741f789ea07dc1b7c60f0c123a048948e8683ef07dc43c886d06bf252c01983339c860c8e0c78e5483ef39fc191821b09ea07dc891886b066646240ff8e850b9e252c01b802f1d020d3e7d28e188667086c27a8001009e252c4568e190c1e3a147d28e8083ef39f473f83230a5e14c40fb8339043615fc2be84f909f60dec1828e7b10b20d6c2eb82f2865300e427b84fb0142236a16dce4902ca387a16cce4502ca386a169c5250b0d0b263d98846858f0d2c1a08c48851b14fc8b4428b8a661fe4252427f9b9a0fa46f0427583aa210448841ed8bfa18a41b788950ca1073e01a82c6836f06dc94740238302008a00cc025003107362c686ae8337203c29a41858c1620b2039c7cd00e505ae143827e815f02bc2314163a54200ea090d1a90075046e2cf835e822b1dd43dd402382fe1d4200cc023003103762a280dc822705dc2c7837f04e90426107833880df059403741018202086c11082291f710406080822b04663f82080cfa704723eb207cc4b3174903de2b0808502d5026e21a85371f01025e1658c3e80ef1bdc08d405b87761bdc078844d02361fa433e403b8202016c07b805b00ee026c090803b25f6026c03b81210a8e0454089805b01f204240b18185012e163c3a98abd08ae12cc6e4890911ba0e5c05f81ed08ed025e01d828b14ce0e6c3418096830b00ec0c289d3051623aa0c2c3bd030a30ac146418580760a2a0b1c09b00ee048401d811500b625b41a3828b12f9053e3a980048243044c03b848d01350456910811500b621bc0df811302fe03e404d8109002e00944d3899b000a0734450811913fe15dc4e5411580b606fc34541018202016c03b809b0226019c07b8abe8227284402d410181f201dc04d81010012206c5254101a19a016a07cd2ad00b50266294918080b703e404c809b00b6202c08989b902c6016c04d8077013203e44058101022626e41a78a09130a0b941ce41138f2617d40138021060a0f32080c817007629da07cc0770136016c0908d63038a358c0468a768133016c07c809900ee026c53b83d7130903e604c80770136226409040998242016c07c8a7700ee026c01d809900b603e453b8109020229b427180c11ac229c2080c0990136016c07c8a77021204044dc84b707c23e5c7c784dd14e20fa410f8a74820312dc0808a7109ba3e5a080c4b7105e1b5c1a38ed9149d03e604c87650241026604d805b01f204044c281cf0131040604d805b01f201dc53b803b013103e607c811900b629e404d879302120f842fa85e3020229dc25d92d714fe0b24450842514e904062ac86a8813329e43c9809881f303e402d8a790be2026c0848a77097601dc01d81010bc6048405f80c10da6290c7d041018b523e5c0ca8579090e42e427640f980b629e404d87930d52071c2ac809994da0bac92340778136026402d80f9137201dc1a68a6880ef053c02d807701f206ec53b40f99422066c03bc14f00ee0fd402d80f925b2261207cc1b107323bbc476887701f2007c00b80930b62026c3c981090bd6178c1e782d305b60a54166867f0202045427784df03ea365a080ca05068e26b207cc101030a0e8c07c874907c2109408941cd89662642089c10101f2026c0028753039903e63a081010732026c084801703624ab4777811313a6271c16c89c10966228408c89ff079e4a0c07c90f085b303044b64113873e026c089834714b9044e08081b101360e7c0c28547022604644ff83470aee48a45104163868e293a080c05b0136)) (q (ReplayFast.packedGroup 6 0xb1488d8fb08c730164124861c8c6f00c4300829b12423f72315c6ed1711187601c8103217d1856046819481f303e45cd46118c561944480887e8c1b27cc01440fd81fa02522ffc5ff09824d02304cff317a517fe5cd84c3170d176e2ed8bc089bf2ecc26f8b7e8bd300e42ef45e1897e2e62034cb6700d22c9a2edc95d184d175e1a68b728ba30cfc5b045cf935633d22e5c34118d5171e0338b988acb05dc2b245c1869a2c7a2d6c5ad15ed16f65ce83e9172116ee63b8c78885f10bc62545b39b46369c3a98da882131e4408445ad965201a45bb45a59bb62cea2cfc04f03fb18b40fe8bd50db5044e1c781128b33011450a42ed901a0bb22c8c3fd24f916263b886c4869f0ef41a745798e02402a055c2a50155101e1f184068133202404c4323805e0c8a0fac61303e9089e4078226887b011421e4081876e0202176c3fd05d912c625888b288af2c1c0398aec8217115c08544078bc617d4203456787c60f9422e42af855e459a2b2c38f10cd08260ae8209066d042e258810a8a971cfc2a2c4f307bd14fe3748ff08a771e1c3d544a7894e00ea25bc6ab096d0fae1f583108a6b0a94825450d826a07c4187440787f60f9490a803a876b101c25887be80e319544908070866b0ed419a833905f60834500447387d211ca15ac0a105690fae515830e83530eec0d4925b00760faa0d4c3bb00ee03c429b81a88a173c847b584ff1ee9140e083844a890b11ec242858689e71bdc01d8d5889c723cc8ee44df857e2cca26ec51519e111f687a8663253e0edc598847c89af048c2c28f2c89a7081c47944b98eda079a25bc4c10e1d127e7e28b450f7a20aa24cc78b0669022e2b0808b137512563c18a411fa5123631787ac890312e438643d3810e0f4a23fc1c310220e84306447d8f0e1b620abcd4b261a4c1a06cc15701b249d223bc6170c421eaa22ec4ad00751146133841c88930bdc00244359a7e02fc0024425838a00121ebc3bd07ad108e0468d6300090d7e1d489f306be127c23e8f04883717842f443f187ca0fc2206c2430c6a31ea205c5cf0ba21b721fec3e307ca129401d428d8b220a321f8c3e307e200ea1fdc6ed00761b921fac5ad1f3d0fc626984a687d7039486f43cda2123ff21e5c177149a43621e4c5310a5e0cd21d1c6170cf5026604c913a873b05b40a6930887330c3c9848195003614ea1cbcb35165a1aac59c4383966a130459642938ce2270c149835d1e9d0dbe2ce85ca86bf0be4106833086b716043fb84ac86b3163c22c84c123e90d5e3de88050fc50d462e08c6f071a31d21a7c333178e0d3a0eac1d50c6e343a1a7c349067a2ffa075c15b076a03aa199c33317962f1c5eb4333866632cc1a38cd886670cfc5e38cba848f01ac1238ffc8647180c11a909a861700ec93842c9987648d429e854318810abe3e287c71ab249da149c9c31ec5092e2aa824b0ede1e92136c1771865093631c87d08497185430991268027004c04a423f876e413a114c5fd0d0e3d1432742278f06156c0f386130f5907fe9968bba83eb13e427a900483db394476584ff1d7d07561a6863717b50726734822f1d5904963e78ec881ff13e427b8c548173170c41540b38f9e387a037c3231cfa01bc73c83c5024a075473390b701661f3409281d51cce010c73e806f1cf2076c2bd84f909ee13d427d852d02d63a1c3e780091d163a340f983090efa07fc3d08e8504721c2466b8825016a032c05f80291aea016402e82af03ea1ccc27440b3824a39f40378e7903aa399c0ed857d0ae603fc74383c5001207ac0f981c90fca1f8c18481ff044e3a1411c870919ae02cc0fa8e1906663332059c06f1cf23a1438481d51cce010c0ed84f709ea13ec296852500b200a40598095017210646ba844903da1c8474442278a3218d435041c980de39e40ea8e6703b613dc27d8cdb044208dc7358e1900b202cc5c240ff83aa399c0b581251cfa01bc73c852f0a620f1407f83091cf6089c1208e6b066e0c7c0e48d78844f390c07f81251cfa01bc73c83c50a62149470c816f02ca30740e4c7db1d1903fe73e806f1cf20f1427a91291d020754733816b050e049472185310a4a3a2c07f84ff0c16305411f816e824b390c0ea8e6709ea14c429283bd044e0c24745812501fe08a474084ff0c160724143816b047e05bc5f3423f842e075473381db065245141208e311d0a39ac3cc8fd112821d7a0e4ce4303aa399c11383091d160ef409280ff04523a0427f857d09ea15cc3f28c3d26420724002422983aa399c1848e8b1cfa01bc73c84f909ea13ec024912908ce120c7438e830c0a1c2c35989291256228c458838306b20c1418d8351047208dc1a78e8481ff3a2c2be84f50a5e15cc29281651c32395407f82291d0244a47d287e51d0a1eac3cc8bbc84533a2c0b28e191caa03fc27a84ff0009049674583bd1cfa075473384f50f9e3a1c143812502c2021c72a412583aa399c73e87cf1d0e13d48948e8109fe00d40b582171d1a1f34092885b1076233c45283f106ae119c3cc826d0e4a3a12113ce7d1c860ef473d8227063a0d6c3718326844f39541b78e7e83ff39ec0378e790a5e14c4735833703ef088418f8cb283eb13d42968525089e1144241804880df0754733828103aa399c0fa81a3045238640ea8e6703ea0c34721802d042e08fc1268e6b1d0a) (ReplayFast.packedGroup 6 0x2bc418ac34d001106ee0e08133037206ec20c901085c706e420c873e8377165c36a415782ae352418a80090376316c1718004862b055c6a4801117ce0c5462d81b322620cfc684431582ae352421281571a9216741b8866500e6353217fc3b30135055e0ab844918b5055e17f8d4d02ae002418a8d0908fe001218ac2ff1a9a055c00487591a32474406b826d17ce0c062b18fc1037e04c43148c4e82af0bfc6a68a3b1472055c684839123a2035c1808d1921b209b41bf87b721e62f9c45d8f091a950c0617f8d4d02ae34243c18a39067e0cf45f380a70ac616242a24157967e34641c782ff1a9a2a4406b81130bde2f9c5af815685ff108c6f4800485c7352440e80c10ea23532170c4f3085d003600682e10d250b7e26692c4822b17fc5c685e1176500763c2848c801b4b5c006801d038e403206dc4c701b5003633b800d003a0e7c08a8b1e859b131c06280b50592183419c42c9818a3c9a08ac115001a19dc5da4115801a045433b8bbc84df0b0c00240db8c1a036a0d0cae70e65045633b801d167e163c0d0926f120e0e8426382e30f1e00344d18bb916e61edc0bb82cd022a2e9c25d826f019611d45ce84ed24721aac76186ce84df00741d084c71346163c9378b3f16e60b3408a8ba702ee1edc484800507ea032c5ce41a1801a068208ac9f30dee031408a41a1803a2c140df900c801b00345db800d003a0e7c0d0808d16410036065801d073e171c00e82e3019606841cf83bd0a8e163c0468cdf121220d4866800d04de11d43a48b1505be2c3a137c3bd003a0e7c06582e3034202342c7854719be242441a90cd0eae2c5458780050d561edc18a41a1a01a00762d0801c827704ec43e4189851a107448f401d8cee0b2437d8bb50df62ef437d818903422d842a48cdf120e43cc00e87b30a8631d20c4c7950df62c1200ec13d1306168c27a817f06f21f241cd88310196031418082ff09b209bc6e084b503121dec00e8c968df70b243d38b1b0f4e1bea3c5c08d18e106860d08bb50592068437d8b1a83430684164c1b10f1506863ca82c90f4e06842db890721e61ea46ce8c9921b243346e147a98f4e2c7c3d38b610f2a1e9c16481a10b6e241c87987a90f6709b48668b728f532ffc86c90cd181d1e9e3c5808d0f4e0d1c58647a78f161e540468aec8f4b168c96087c08f2b06fc3c5424d8d56093407647918f9e3cfa129c7850abe094a2d0c8170b411e2e1d28fae8eff40641b08ffa8eeb16342c58434801b003464545c78b8e2c6a20ac08d176d04ee099813b08291d1e6df874718e5069640881a48eaf00345cd474780ce36d237dc0cb0b8d150e86c8b1e882b146c86d44118822105427545058a861412370cc951c16019c70a45cf8b9e3132364cb150d562c720c4cce30311038e01d80e308b9118632384611215004e00d80128c7b1e0441e46378632253c144445d8bc611721f5c1e103b60faa082c63d020918a68a28228822b03a408a45e98ee20c6226bd0bd2611126617e8498896f1b5c25b441d8e92305a04dc09b0e8e1072217c3ad09ad0b1e163842e807f00fc46540f18c5203c22e9c3490ead129e40686e088cb08ec31b440784821b2207ac0f50bd10e762fb84068163040c07a84a7017602c40d78464873327fc1cc4335a63a0cd2114c5d3073904562b3811481e31bec11440e581e200ec07240858ac202123a7c4bd16ed19ce1c781770f6e163c29e90a5230a07e448389090e9e43cc4538835104e06741b483670fae051c81f8a568c9b1d4c0fc454b8c9a2cd226ec7710f4d0c9640687830ede19cc19244d38e923bac26e81f8864b427c3b891e715261fdc26940d986ce14540a3832503f102060408da501b2376a2a2c7830a8a1d8c2a543cb87260f2a0fcc58f03f249ca3b7c80d107d1a9e1dc88c689af0edc3c782031e061a9a226c3bb0dee03c4226416f8dee2fea09ac1b309ad02160a98135010a05ba3b2c863106a28dc0f3475f86862d4a325c02d0c9518ee56281b302f214ac8c844d389a618ea3adc15b12a11c1e2c987068e9722a41db874b1c45137626e89588eaf058448a83431aed1d460338434815302a45c1474785523bba3a0c75308691cfe65e90768e4b314c0398d1e88af115c582471797da01cc5df471182861592386c71707f91c2e89c8d848e0f165421a4701838a2bc237ec91506651b962c98f4a8dc713045bc40f981f22eca321c6431119149e29385331481129e1f183e5094d1b86152861a8dbf142c002428b894a0a2c20a92048ca73dbc7b98f491fc63d6a328c53102dd0d961b286511fbd08d63298fb71dd208d480f46d98486111c01e8bc28c2f1a1c0fe405780ae25521b2c6510db23eda064c7830192477218ec31d06ca3572229c61708a511762fa83e509e61172118cb250462086c76f46dd8ec60fea08fc11f1e551b6610e8ee888cb259422041ab92ca06aa1c4c19108ca193a1b9c37307111b2601e91e48d67107c19b46af8196444a354c52f0afa1fea352c52f0c9d18ee29385290c76481233fc55b222119ee04a800f0ac62a5a338cb091666023459b46639d6e3aa427f8e488cab4434131460d841a1832329c6531dbe08ec7e34653845e08b477946518e8e08b410c8ee288bb0f8c22e4637884e18da327c1912155192e0b288528c8723fc2ea40fd80aa03f2320c70b11d2)))) (q (q (q (ReplayFast.packedGroup 6 0x22c51a8f8b07d228c2069c07d214a242441a858f01a61da408c80c10d8e1cb4053810300123bac0b58135039a350c68b8345113206d459f8c5082d706f43ee413580fa345469c81b51132315a081c72d014e01f485280d30ed2046436381bd0182242432b8181269204d41a28d43051a34e2069c1310ea61d240de807d09fa03043638d430e5a1af40b4831901a634e4081816b0a1612f43c8416780fa42946cd82e302ad02ae2a2809b8ee211dc18c401d803a2cfc04d401d813602ac00483a102c2007499883d31699007604d80ab0012058400e80870742059a00ec0ab0012026c03e83a1035e00740468166803b026c05580090b4600741d092d5169900763c783a11022155419085cd04960074263830a835f026c055800907420e7c58581c308fe318434191bc834f1ef44028730815702ac0d3809b00fa1bd40d880d70bde06ba0d8c6f50156026c0d881af835e1e3c3ad8b0a8363026c03e8143104e43cc48390a502ae30948b941af813647341db81ae81571bd4055809b167a0ef403e88991a3e288c1db8203144e06e20d3c1a7071e2cf40d3838f144a288c1c5809b1e0e06c20dcc78f0b120b5417082fd1c4506c63c783490812029a0d3c38b0136069c89581af813602ac142878f13b201f42a48ca701ae0dfc0fc87490692029c10182d51c46289c36282fd05c1069e585809b0dea056c18d85a4834b126c2d48455153502ae629809b239a2cf204dc0ab00120cfc04d8b3a816301040d4409b8156069c04d8cff01620bdc62840b1801201f444c838f1a1e17bc8e880d68137069c055807d239e314444c8d0f0892069c055807d214a243449d80b101823414004807d0716026c62888991a1e1e0c8e881b123560f7c06b84b70ab9026e0d7809a816301f4852890d1276244c46081a7143e02ac00480b10ed2069468383151a1e1e0c8e881b101ae0f1c1a487cf014e0e042ae84bb07f21c3a0d2c07d0182341448f81d91a0502c603e81a7143e288405580090232069462888991a1e0d2405380b10a8906c63c187c902fe287c15e91ab0a8a0ec41ef855d06f64c1c1518474834f02ac1d741a5876613820aac17912a5034e02490ba815706e40aa8cff0156034c0d8837900fa17bc1c581678f5e46f20aac34701a502ae069807d0a9206e40d8834700fa314467f8745074e246429b8155034e035c0558cdf0f6e0a4c484830502ce20d43a181570ea61b947aa835d1f05034e0d880d3037631446878a21143e05e41d381a5080506ee06981b10376204477283d903aa2c2a0ddcc61148a291c1d384e11699034e0dc81b10376034c0ab807d0586347c13682e701ad034e03e90a5120e43cc86c80d31a3d0756172921681a7204406941bb836206e403e8d0f19fe20447bb88c502ae429448390f322a60e2c1ae850f07aa0a447ab41b18372070c0d881bb03aa2cec0b083bd010e070c03e8b4d167a09b406b876b1a5d07560e181b102c20ef404381bb118a31820ddc07d011a2c2a0dcc1bb1a5206e20ddc3bd02c201f40dc81c3010e061c2d184f502fe0e6c7cc41b99e9a035c0dc81bb0686029c1cd87ae83771d6468741b980fa06e408c83ef25f6055a0dcc07d0a92337c48488dd250e27fc0ab85a7068e1d4c68284310aba343414b80a282db04f42d18557043e06fc58c927907c205b43aa8540825b06bc0bc85a302b206544d889af025a27da09acd0500fa14f42c585b71212237427e8d0323de0fa40e684bd04263daa058c1ef0bd1028e29e858b049901f6058801100fa071457880a304ae0c52051c0b100fa0714051880f169901f605882570012028c409880f026a0dc43e6807d03aa06e46308b3f0e4a17b465b41b983720dc40dd807306c631640608b0a83ab00440ea4135802206cc89881d4814702c431d813504ae0024051823f050b0d34630423f814602c433f8b0a814704d412b800901620dc411f80a306fe3ddc19f81c51675028e11f8135050a028c67f83471a3d028e058823f026a0e943e4817f0b3a0714888836f1cca14a416980a30cd61a6c26d43a58cde2cea142c0b10eba19fc59e423f84ae0024058916b047e2cf41b881c50cfe1c9211fc257001202c41b8837f071e08fa09ac0b10022095c00481350e0200442ce83710cca1c5a09ac0110b3a04d40d9866503a9095e14280b0830706bc05d868102b627cc8e940b1969202c40c18009083a0bdc62e4183874a02c45a48d530306317420e82570011060e5a48a3d147e060c0aa89f683072d2434081af01622fa451e8a3f030602ec01489f321d102c65a481bd147a28fc09880c11a8205a436380b11aa6019c62e44238ac6054c09882c3117e055c21187490eda339c06b44238632451429d425784ae109462e4257947a28fc0d88257169110765f48423083a035a211cbe9091a2cfc68d90f710c622a41c781770f6e0dfc1a4836706d2029c12e8423076e270a246cbe9067e342a1c0c80d107e0e0426e86dc88eb19b48ed44498586055a217c37f0e210e9618083a517d10c063ac8300874b0ef40b083a507a510960338bd888472d2421180d7037a2fa40d78c5d0386002459f8d1b02ee0e3c87b87b706fe1d2c4314423838600240de8be9083b0d348e88d5287a70024161881107a50de696b80d685c7327c06b41c787c2011407541bb82ae06ec17181c5038e) (ReplayFast.packedGroup 6 0x38440d80e481c300ec1f18cb501c1038e06b8023004e025c1ce8103004200ec37683e5122e038a081c0211586206c4f540e381c62b6c0e68ab2812f009c06b8021010e003401d882b012e2b9440d844d13e9025e010800d010e20ac2f180230be21b2c01385f50efa00ec1f28103012e40e484c87090d56425c4c8884305d5025e081800900420034043882b0bc6008c2f886cb004e02fc3558096817f00843a08ac2812f40dc83682bf06fe047405f80971309047605f89748207002401380230bc6021c2f886cb0bea00843be82cb059e248c4ba89a31322001432486ab0ea6424a066c2cb0011009e06b80870042003456e80271056269c05f80cc804f021c0118ac712d22b740108aeb01ae00ec1f083db002e0f940138025003e0e7448b86ed13f62adc1fe8313039a0fa43a68f8f1f1a1ca43978f8b0f723e22071c0d701c6151c1fe84af0b6a242441a87770682040c0e68a75075a2972081ca6d075a2952072c75313dd038e043858b0b1e2b72070c0211345035e0438ad515c6266c0108ae100760f94060808b157e038477883f115560d8c56f40d3810e008408e8ae4819b2ba42f885e30d9a00ec1f080c114862b1c84284c107d242442668ab681973e242e19082817b00ec053c4cf2241027e05f8008810f17dc07187bd09ee0f942d4858702ea4aac956808725ae002404f80cb0115027e4b8803b0bee1bdc22e83fd1f8a033c257809f120e43cc0cc80a702962942053c19d2152293a04fc0210ec2348c56d409991fa0022045c02109ce2b82043c7bd00760f9427b86f70c9e0262010c0210bee038a010c021010e00ec04f899a8043022c0438021001a00ec2fa85f70bc6203429f83fb0f92186c1c58989130a0cfc2f7897d168a25c2010c02112d9027e2ce8ad2810f008401d8027003e021c2ce87830cca203c05e81b302de057a043c0091336032c4c8826f001a26248528909106a267c043898508b2022e8e889a6810f127401d400d801a002203ed0cd00110086010802381960022010c03b253e005c01280cd00420ff4011859d038213242b18131073207ac4244023804a005c06690cd004600842b380cf07fa12bc0128017019a0f8410f929f004e17ac00f813126120a040f5827b042a0acc1c592db028225c40cf8907003a266a011c017004e17dc072841280431bdc01d401d8eea16e200cc487218900566d18d9f07d23682004c07d003a005406b85a9001200845788f4d22f6473c5df80c1113200645f64021802a035c00485a9118616a403e81ad037a2c2c046818722f62d3400cc80523be0d5c8aa85088013005406b85a9003a01f400c897912ee2bc43de885716160024046808b1699002600c8b3d003a2bc400a80d710ae2c2c0bb807d00122cec1c99185193e055a004c019003a2bc400a80d710ae2c2c59e8a9112b62d340048021104e43cc48381668043007400c8af10262147c03e801912f20074578801501ae2a445a6854712ee059c60c916512162d2c2b0816923422d0403284c3188d006604381bd0042005406b807d23a204c48a58023003205ec44c8a45148e42840b4408b900a0e143f040878042005406b85a9003a01f40438157034e2fb40468cb8810f005406b801d17ba008403e90a5120e43cc86c8bdb12b622645488bec80430074045801501ae021c010885713b1021e95589da8043005406b85a9004247840aa4021826201f400e802102ae4294484865711ba162c0de801501ae03040b58c5918ae0a341f484bd1031008609689d91279005600a81570042087c0ac83e1010e2c2c4ec8714810f00540ab8021043e0f8403e80870012206c1618b4d148a1c52043c01502ae05b4010c01502ae007403e8af1136226bc0968bbf00422fb46cd808d1132241c486846921e624ec97d8bdd21b22f6c2a0878f074205742c280c110720f3c401839517c62fac15e86d71aca2f82010c449002b007400a89af13622bc403e90a5120e43cc48484fd00422fb404f8bdb068a0d040538009010e1a0c05d81b70736034a04fc9af1362060c59f8bbf17ba11ac5304021803a00544d789b115e201f48528909106a241c45390f30b1e008418d818308fe2cfc5df800917ba05dc413838f0f6e0dfc77584a1033a0da41b381470fae027c80b911f05e9008600e8015135e26c4578807d214a241c8798bdb0042002405d81b70eb2034e5df90d917b9008600e801517b62bc403e90a5120e43cc0108bdd15fe022e17b8bbe80431e0c00e801515e201f4852890721e6163c3e491cf177e42a4060856d0ade2f8c1398beb0d5600843a480a2804301f4852890911ba0cf426080a708e2250c1f48be0802b01f48528909106a00544bb8131004206b40df8b0b001202345a687830ac6026c0458b3b0186151459e408b9952108c59e4021802a25dc4bc807d214a242446e890721e6163c0458b4100422d3471291710f2e0c047848a6f167600e458580091696054485484c323da15b42398b42804300540458b4100fa429448390f305d22d0c935868b16162cf440d90d90012008459d408b8ac24bf48b280a71676022c1a28b4c81170c0419e8008802b1f340de808b01a6235c2f980150bca13f451784010206030451941038f9a01f423383e9039a1b4c7b587cf1f15022e0de84fd0bc617c400b83e1007603040b18a430d9a)) (q (ReplayFast.packedGroup 6 0x11b43848e4d088e393a170c52d0a4a113c22582cf05b90b7e1118cfb19b50b761cb8b85057e2eea166c4fb0a5a149403c844b020e0b3216dc02303b615fc27d852d0ae61494158819500f2140a16ac05905a700ec01442d189ea027c00242cf8e3a196c350429d853a3ac474882db1d6a1bfc69242cd9cb6390427f8e60855f0e0c59940638a6214b427d8062822304444ef415d896647520a2c80d0f0616742ad814502ba1eb2154c5a90f7a201407287e0833f14fc2c0880d0dd20bb42528527033d0a4e40791dc844b0e3415741dd8b1a0b720d5c7c70525051e01b8d0080ff07741544075837a01fc03a80cb032a049c0a341a7844a18420cfc1ab033d05f60ee81a682b7056c0be42c9967e2dca157c37f14f902b640980ac82170abc00240ad83664a6400282c9036616747e7800d015a1b0408582cb869a2be2085c2c900460034056810b0b3a06cc7e7834d15f5042e16481b30b3a17242958441019e3f3c4ef922b001a02b408c852111de2394085834d15f90b2601181b30b3a1b04915800d015a43940d992990b3a3f3c2e4852b0882033c00289df02320b24613833f0e150b265ce83b5174d0abe0bc81b30a8102b601182af015a2e12157c59d036643945c186c116ee05e4157854100090abe0118b79096244d45bd42a38ea64a8c00242658dfa0d3c19985d31835018e0318028827339d473b87cf1cdd04962be857b05460494756412b827204ac014401f825604e400f416d82da02fc334873a8017443489182f105e6002c2ec82648553028402e802885473b1c2c3429d8a4a194214bd0fb0fcd0a4e34c91dc852300145bb83e916f10a363a78b7e850f0a2c14380b085172dfc2608b80850f0a1c14484c50dc6374a144c28517010a1e6a88dd1098a0a165bf84bb16f50a06402847c84fb15242b5427b89a64cf213bc6070d6109ce090873884db13bc823414182820bbc6f7418d801a2262004c18d001106de0db8008836b06d4004426b8c6e0022134c50d0011099e228800882db05b4004412f825e0022040c0810011047608e800884b740bc00442578a2e0022126d0eb001108fe143800883e307c4004421384f600220f9c28100110316062800883df09f400441eb84ee00220ecc26b001107560f5800883870b4400441bf83e600220d8c63f0011026e098809b093206c20ddc695001106e63cc90628327442432a418d83d60c3a09dc1930319005e00b813a836f005c16440db802e036a0dac017059903a600b80e881cf005c07341b1802e16ba0d7c017064904fe00b813e8357005c14541a7802e18320cfc0172525067600b86b2830f005c4ca4183802e06aa0c0c01709c505f600b833482eb005c3ec4171802e0d7a075c01701d505be00b82ae82db005c35b416b802e16aa0b3c0171605058e00b85be80f3005c03c415f802e1ae20aec01706a9055e00b825a82ab005c1b64147802e46e209ac0170ccd04be00b82688103005c040412d802e3062088c0170221048600b865c823b005c35d4103802e107a07cc0170cc1039600b838481c7005c78440e1802e435a06fc017025d035e00b915881a7005c47940cb802e436a05fc0170bf100a600b8028817b32340338e0c816b099c00440b192ae2dfa053ce932362391204bc0f91746025c25d8b98812f2e8c5ca40918f1e07740f083b902b60cea045c7c91acd021e1448008807702d40044027836602c44ef4025a07a0022010c1bd002e05c200fc01703be21ea00bc027003e269c00b839d003e00344c4800d004a0f8410f801f0aa2021c0e8807312e1007e0b18017804600340438021007617c42f585e30d96005c00f867901162a0c54f8a87153212fc32386ab2112024484a408b802e008c0068087004a00ec1f0821f25be154429586d1011622641a689a881231344415401f804a008416f803a802f00941f0821f004a1544011800d004a008441592df004a00841f080170bd6178c00f85530126045433c84f1211a41fc0488f0a810f008406f4027804a0f843bc878c804b025c01d8027004a483c04380bd134d025e01d8027004a483c8b68017003e16744a680930bc617ac04b80210cf217d4043877d07c2425c78890870123109c4c64025804e00ec0128091099e1c32048c0250bc6021c2f880d70d95009601380210242025c048802505d5024605380870042025c01381210bea178c3be803b106e02fc0658aaf15662adc3558091142241ac1bf8a6c8197009c0908097010e008405f83e11422034c5758add15d2191c1f484bf019641e2069c0a700420f84070837f01a61aac89f905307d22b6a069c5f50042178c043877d07c22b64069843281c3008453c8a7b06c629d205fc5e3004e00ec41b80a70bea0084043877d158e02fc5618ac11546191c832837f142229c205ec021029e268a053c087014e003454f40a7804e00ec05380bd01ae003454340d7804e021c2f885e302fa048205ec467012e009400680bc804b178c04385f10d96009c010803b07c2005c1f28025258e438c26490c9106e0ff414e82a91246093c56b40bd80422a745468a8306c62a6204bc0bd004f021c010803b07ca003406b8023004e2a7c54e8a8d150e1d4c0e68a83122e021c0068027153e008454e8a8d0ea6008c54385f50bc61df42f886cb105642bc54c402781ae009c04b839d01c6) (ReplayFast.packedGroup 6 0x39407f813903aa002c22940e5901e1e0c2ad87ac8033079c059810f101e156c00c80e5092905163af80628283166c1ab41398d3a1a440434125804613aa059c3d1101e156c888881d0972261c4d282c30116203c2ad911122da018c002896f01662602087c59d0cca05140c789828173018c161800501660cfc58640b38eca43da03bc077016602e4407810f06fe413c1c7896f02e9043e4d281748173018c03b80b30f06203c378861b194a167425786f70f6202e44d28b21175205bc87b81770496218c00283f5020f008c5cf40b9901e0dfc112904f071e2c32059c1b3033501de031833f00c601dc1a68b6080ef018c89c85c100c6238c03b834d177901de87b8863106a0d345dc845900df008c5ce406380c62c1c0068af700de2c14053807d15ea1edc1bf8077160206cc576838f02ee0d2c1a08aef15e6080c1db8ddb02820cc2053c00d15ee018c0378b0508ae44c45f24077801a2bdc0318b0706fe1edc0378b0512d6206c32c8aed0e921d4c0bc800506821e3409e8af310be071a037c00d15ee018c583806f00ee46ac466880d15ea07441054077814e2bcc6928063160e003457b806f1602163c3c1807d15ea1edc1bf838d117643cc7be8aed077601dc57e84bb0ae22424489883511821f541e387491efe250c13640a791be003457b806f00c62c1c580878306fe0b0c002853d03f219cc3a48aed00f309340ad406f8eba2bd40068af7101e156c5628aed02ee018c58387b712d60b0c0ba800515e642a4431883500de349489a802315fa0fd457d406f801a2bdc0318b0708b2008c57d4063801a2bdc4b582a9160a16a41a0812f15e5012602a8028808f15fc02b80ca806b0dfc587400b89ea002c0118048801715fc2be8035061a0c1c00681d503e6018c02380791d223a3c478821300de0df41b08da919960e1c19e800b115501e601a830d060e018c02386a3037e076c2bf84f90ae601e40538239046e088409281390c6a02fc05980b903b21a82059c0b31c5502e681d82ad0791029e03c8063008e07540068035060e0c34011857f0afa13d429780a7199e1aac66b8213057601bc1be8cd3197e3adc1b08ea6814f02e401a4079804600d4186830703aa018c023800d042601bc03c80b919b501e60068239046e02e46eb8079014e3a7c7518e1d08da111c75040799d5201e470f846d088e3aaa05cc3c5031e3962053c361070e27444554063806a0c342be8573047e1f92023c035060e14bc298804707920cdc031829f00dd018e0f98063047e3a5a031c035060e011c031823f1d6101e675b84f50a5e14943d580791d59018e18d8063047e3a9203cc23919a5018e1e28361001611ba023c1f3037e07540068035060e0c340ed857f0afa13d4023806f06fa08fc7588ecb1d2e3a941e28361063a041c2d98da91aba3aec763865f063e1a841568138808f07cc0df81d5001a00d4183804703de3ac474b8ea5078a018c0fb8e7480c713e427d8256806b018c03c81d5001a029c298803521ba018c184857f0afa0b6c0d1806f06fa39147478e1b05b20d846018bc9067a02e43254035847e00d416d806e806b029c03181d500f200f418481db09f6075c0d183291c8a3a4c7478e971c66043c01a83dd06c202744d988851066012c16940b98016214203cc1f31d21018e05383090832076c2bf857d09f6018c16d806f06fa0ca411f81d500f202e422381851c923aa471a8eb11d5600d43038a5708da3ce4442418580de00341848023030a0d8474f8ea51d4211b41e28b78830b00342be857f06120df41e28b64817308fc00681db065202e40c28e4f1c8e0d84083418583b60ca40c2819d1d3e3a8c7528e6d0c021a3438481a6833b00341b0819d020e38e20cec361001a097c442889b064e041c18f8e72830b076c01e84fb05a9041e1e28239197d02e67248ea91d5a3a7471a8eb1006a1c242fe8a570d1a069c4428e6f10aa26fc203406385b6029c292852d0896113c03182bd0c42076c0ea823f059e0a7428c8eb880c701bc0f881d5001a029c184853121ba1494296844b089e188401181db09f614bc11f82cf013e018c050807f0052067402580b9046e0f140838bcb02ca3942083c237078a099466b8b790eda1aac13b40b99c3a38a470b836104420c7c13a4063814e1494296844f089601bc0ed8621047e0b3c04f81f103aa008c27c803b00c618d405f83a30d0a1db43d08e2d017238ec11b83c5058102e611b8396814f07cc0538e991d6e07540068e530a6202e471590dd046e05941e28bca817307cc0538ec105b601bc74c8eb7047e3b2c3038e53006a10640ed83291c7a295c442910d119222341f6846d1d8a111c76487090472189a053c2db00de008c20c84f5020e029c7498435001a39140c28897125a182c748857f0afa15cc11f87e51d2e1f3c346846d039e1ab474a87930df23a6c05c8194820f0b6c03780430046076c2be852d0ae614940838ea9001a08fc0ea81bf0fca3afc30287cf05a20b3413b90c1124a443452b8e37065207b422542778df20b720f6c4fb0a5a1494194807f089e388473882cf05bd041e0f6866304ee0b840838e5885c3076c27d852d0a4a01e4225427789ea00120f6c60b05b601bc01181db0afa15cc006823f03aa06fc16887e503da13fc3e7868d059a0b841948e2f14ae222c49782770d5a))) (q (q (ReplayFast.packedGroup 6 0x16602c887880c300dc02a801f00c2418c128861c80c33f24301803703ca21ac14a828f1fd6064c801401f806e3f2400f822b043600be81082951fd5007e7e4801f1e7600cc0178061006e0a847f58fc910d64424049402f9f92007c79d8033005e21ac030409383f614d2017d10d221200dc8018087052a098c7f5401f806e00bc77a80550262007c07a80cd010d01860f18fc8805f018481080371f920a547f5802f051e400a017c21d005e064c43581e280c30af40438fc9045a416c38280370542059a01bcfc91e32035481080371dea08b4030905b09261c141628891111a43ec47f840b1f7d0166436805880c33c6406a80371dea3f242579021045a00bc04f805910e621b4426888f05360b1420c86f923f2008c27840598646074c831843d20a500de06a90211f9200dc049804b00b23fac10c8fd910f221b40e99053087a01848314093806e060401c80d520423f2404f816b20c6051c049810b007240847e4822f010e0294014810d02c2037c79d8033115a00cc8bb403783020354043902102163c647e486d70e76008c37c80a50d2e00dc02c897f1fd500de829860f006e00e404f8029021a06140b080df09163cea0c2c039012619d48e54181807203548108f190dae027c0c0905b09261c145d290cb095612a408a841713ba024a0c0c0d520423f2404f84af0302085c0cd824900b2418c3018023007e414c0e9887512023f7420c81848337060410b8f191f923fac0298fd910f221b4257809f03a6414c241843f030b47e4278418181aa408478c8fc9013e06047f5805304323f6443c886d03a6414c21f8599001d060601c80d520423f2404f86391786418c0a3c419087e180c1178fdd20a6247401b8a0a81ab3c647e4809f01aa3bd401c81eb2006252444290fb1c4e051c82d81811fd618e41229063087e180c82982332419051e06a8ef503d6400c78c8949111622dc2bc9063110a389c87d80391f92027c0c282450886051a0c2cf191fd6060610d8fda828f051c82940d59e3201348368181013e07ac011900301aa123c249905b0e6a13b20c0c04d03d6400c06a849323f105d67eb9002809f088c027824682d71cbc83641679fd6227c49b415b993e001207cc0f9165902860e19248809300e4050804882a3070c39e4141814a062c327848508c504e681090630e0641a2099c0b7025503960728de4821f06f4087412581ae200a08dcf6b1ee63b5c7b78f5b08ca3c4a085c1db03be021a077cb7f16a6008c5bc81251706046c002810b130e03bc00b411b96a60d1c08d80ef00c504965bc82c3000a04cc0928b768267261c071806316a607341a187490ede2ca2092c80d0f0622d208dcb530ea607345bb8347068a018c8208b28821f03bc5c14017a67a087c00b87ca820b04145a9810b868e018a082c0e10b52261c09740ef835a0704588808d16fd03865c080e1014e008c5bc40e1970a2dfc077800505062dfc5c28793170220ac070874901de00142c78547020a4292077c0e10e922e045bf8b850b1e151c2d180ef0266087c1f3810b16a61e041958b7704f22de437180ed1212237441a8718821705fc1d58615162103be3c9882b00c60d1c8b58b5281c30384002933d01dd03863c9882b01c23b3c5c08b7f170a163c2a3810b0232041408785b4820b24244858657120614048b583e716a61e041a383450c7a1e6c0318b29020a2dda087cb8116fe008c371410b82fe2dfc45082850dc6117c2d3889281df0384031854f027a168c5c08b8516fe326c28880b116ee0f9c230928481c31e4c4158b850ea6001409e85a31936122405880ef023613c2053cb850b2a1aac233879316ca1edc37c80a701c206cc5bf828b1056077448488350fa21d243a98005027a326c23c84f101dd029e5c285950d56119c5b287b70df2261c053801116fe0a2c2a385b5121220d406287d10f4a053a053cb850b2a1aac5b287b70df2029c2a7810b16fe0a2c076890911ba20d43e887490ea600142d1813d1339042e5c286ab08ce1e4c5b285b10152042c3db89e31e7903fe4048c8e81f32cac25e8b3281d307447bb880d04c903960468c80817f27cc05f40e196220c4c5c140c981d2164205fc17901d502e606380b702f902ce163808d06262fcc6e840698f16367200cc01906a231fc1c98d7680330d446d3400b901e002c0f380b3003201a4070880f0de21c4c0878253024901a63e380c88033203c378855b00161c4c0f380b3021e1e0c92686f710020a4c14c87c706b61044070400b8b3a079c059800b0ec61dc4279400b8032002c043880f0ab617143c18801054a008c14985810e2602cc087880f0f06156c11387ad02d6060431988888017203c2ad87830f5a079c310880f0166059c005855b0b8a1994389810f0ec6039405f80f90e4e18bc31982530b0201a415284ad0d5e13aa034c1e70ee6203c05986210ec6156c389881d003219942e2800b061a039405f825306a61c9c3e481670c5e0eec318863501f20c242578141021e1e0c021867b01fe06dc011813900d216b45bc80b91e1e157466b83431a4902e65bc85ad177609dc13f8efe80d300640a08713021e07fc4078069078a3be2034c71300d21c4c05c406980d22bd209cd01d1e663bb43bf816515e903fe0a8814d056a00a2072c7c70356160c327400b83ce02cc087880f0d52) (ReplayFast.packedGroup 6 0x12400a804f0032132c057813b063100663758fc5000e003400080e903860314011808703b2042c274889d19ca028431280d710060a9409880190341013e0e1810b010e008c06286eb1f8a001c006800101d2012400a804d831e0c62024d325002e132c0a040158e921bac7e28007001a000407484af0386031401180991fe2021c05a8131002a050426588fb003a08d40099308803b173c00e8775121220d40598cfd24e6332200ac6eb1fe204c40e18087002a13a400c88fb0142068401fc51d054a2a3a00cc417012a441200ac1310ac208a2000c0010386021c152810b0dd6076400a86690242049200ac1c3010e0a8412a40018386021c37582170df2000c00a829f007600048118f1b1fda095410b86750cd21cbc82e864108ce11b47a090548003085c37c868700323c5478b862d03fa1b6c000803d852e24ca00cc2170df200647ef803d1fce1cbc12a403d8926190c162403ba0de3c747f7801980a6185a00ac1c302161bac00a82730ffd005637581c30572081465782d7010e0294085803b000e1be440a803d0aea16042c1869f100619f406b85290cd21cec23d80af091e2a5401f85fb010e029412e810b042e000c0c781d11ef605842cc884f01064ce4014810d00321a24024892912661ab42ea87b72046413482a83c30029012687d88550bce047a01ec8150dd6070c15c8205195e0b5c04380a5021600f402488030a661ccc37581c30216021c05282b9040e081402486eb10061e240e180870216001c0ec802302da1cbc27484190ca501262bb8585007f04ac0ca403d814a0974085803b000e000c0c7818b007a1ec409087c90046031401481830033085c0e8814d022e0bbc47381bb24061d2401f8019209a03c4824403f807e10d405e83130cb2324201fc03f0dc203941a08068807f148c38386590faa1d1c4ac8963114e23dc1b5850102ee172c2dd403d8d4a200a01dc80d103d00de3758150800f004400380370016204c0318f870ba100de00380318022007e1a68062800f02b4005800d004616c40544003800e007c001402f8b3a03fa016c1d5166d000e016800320d21fcc836402d813e001c0088063001a00bc016800320d21bdc0188b8116522e0c5bd834716a644e458890b1013e001c008806302860034001859d01fe2e1401b87490fa6258449d848116ee0d1c5a9895921e641a483687ef130e3abc7598b65014e1edc5bc813f09aa001499581770332164c2484037800e027c151906a806341b40038011013e167407f8077000641a4031802f0fd6027c01285d6805f002c003402d813e001c00880630692027c003800d0b3a00b410b800320d22e0400580ff17062e1432490630c5e017c2ee906b0ab21cdc0a7402d800e007e409906c800f00347b8800720da000c834801f0e461c6c810823920c5007e011800320d2027c016801f20b500b600190690046027c2224007804641b40019069013e001c82d87210889001e04f8023000641a4003801f8dee025a003c09f000e0744011906d000641a438d9063003e031444e932520a600142108b87171a4aa4315401f800641a4836871b20c61be404f81d102c21064374801f1666171c04780711de9007e20c8161013e1cac0478ef500e2023458b84b31629001e011906d032200ec0bc800320d23ac41fb4003805a416c01b801f03e6084c81090030e0a000c7eb8f188007007c0f98213005a416c02180370dae027c0018ef5000e1cec0ea85df004627741574007803e093c0174003803e07cc810821320061a3c016905b0e0a010c01b8fbd058a000c0038891111a212c886819300da09847f58429055601fc8318fff05f61032016cf71001a00f477a803f204200dc04f803116520f0c825818f1e7600b40b2804f1fd60aac78c804d00d6211c14f910d1292400a018c00d007e1b5c0248031013e04e45c08739102620344038b7f17062e142a381b903f203bc1d68b64806300c400f4049807e007c36b8049006204e2024c01f009200c61218feb1ee200f477a803f204210f40c790531e7600c40b2804e809300fc81083c3209600f477a8037003e027c831825905563c64232905309060ac40ba403d801a007c0ea80491fd6017402a803f20420164801868f003e00f436b80fd0c3a106421f90630272414c30081a68093007c0ed803f00b201740248055007a408401b809f1d6209042038bc30ac2053421c8a2d0a720aac196904b06ea3ffc1e18cbe80bb00fc02c9003003e00f48108037013e3c6404e8d711fd609045e186d9083210fc83190530c023f74809891a80b3084c00f4037806e00fe0f9801e806f007c0219021006e085c36b809f1d6208e411b822120c63bd47f58213080e40ec5e182b70ac2054c21d832f0a7100de00f80371dea00fc0f99020807f010c10b823b0446418c7f5805d216627cc03f4037803e085c0f990210472418c109802f803e07cc04f803d0bbe076c024814d00aa02542b08eb1087614e400f86d713e641b420687f10565007e7e48037003e00fc0178ef500aa085c30e823320c500be116821d005d00fe04f8037003e018404380591dea0154152904b01263fac31690211f92008c01f905303a621ac884879e80b3024c02c8fea812700dc03082a1010d01660309021003e3f2402c893680c33f240308ef5003e00dc14a8feb1ffa)) (q (ReplayFast.packedGroup 6 0xbe3a48947000d00a629e8050803704c458c84370196021400d8268804300344f98195013e00f421b81d0802b1ef4262801503610076289802f101218640b74007803a008400388cd05ee2e42003c0330096001c0144033803a00848cd8c388043001c019401d803a001c64282f7003a2e3a003c07d003a012c0038daf071e0084701804d0082044c2f782bd1a4a013c2ae83b7077e06f45c7404f800e007402580211c060134020881b1c0201f46d78177071e461402a404d800e0074025800b002238041a68d24804300740038aad023a0074003802123a23802010c007003a01040c68b8e800f0264027804d000e01040258c3910360082027c04b000e010404c809f00b2013c40d8b9280b32c64071404f813e2e42010c04b071e001c020837f0bde309c16186731845001e4308006803b012c010809f003a0cfc5428af88043027c0108b12803b00740108c6705ee00745aa4021803a012c0108b55009e010400583d71b09013e006801d00422d5402588991b0a01646c3803f009d016600e8a5305510086025834100ba00846138b91067a1cb4670402180fa01848e880591632008202cc05d00b2012c614805f180901864c5806105522e4a030c04b00b2017c03e8b6680bf0e44550405d867e012a02cc041001600440258197067e016457c4053910245c43b3805c809f01f46af401d809600740278053103601cc0208011038a0b2a029c01d009600a4027c05300be013c019405f801644e464340538096007402980110016309c5588b3f1b6210bc15f8b9101023382029c01d0636012c020803f009b01f404f8b66807f044c1c7817706fe1edc15f85ef117643cc45380d9104d00ee1c7827c803b007402685a9131604ba00ecb3f009a2414027804b008216a43de83b719a2329c00e84bb007e321c6d8838f04fa00ec613403f801a013448280411132013c4f3803e809b012c029800b1c0a01341eb8b92809b3224026913080a7014c0278c891726003402580411132381459f8db321ee43cc48382c3214a37fa029c00d156a30a400888830082322402f889900a5017e5c982811722013c58982810f7a010437c808d261a33442ee8b2b003a13bc32484bb1f21017603d80ca80a70084702403b837a00ec1408ab1026201d40b4403b97262ad401d8e04809f003435380cf2262220c8e681790636012c02086f9092e013c00e84ef15f2392c48388e500ba4184755834900a6127c41586d703490176353817906ee47345b3809100960dfc01f8b9280b303042ed4055858637f2029c00d03a22cac5a38b5480930ea46718049223a02e40b8404f8082139424b801c809b06cc644404b801a027c5bb40498f0e0ea478282710176036a022c1d504d5010604f8b8c807f16a4097403d818a0b4a01dc1bd00ea05ca014c0290067027c5894029805200cc0d6815911060a9c291803b007a0dfc1a08d5e807b0d046bf864d1abd00ee1a08d8080670d040198037812200aa019c34d17e900a61a68011178206cc898834117e900760068dc5003a37cc0088c2100520d346fb4029803a002c6f9401d954a0074641802902ae2e22015c0c5017d00a66fc80291b5a007464191cf171100a60068dc5003a320c0bc8aa506fe00a46fb854703f21d243a98df10f1a0d046be804513e603aa014c00d1b8a0dfc00e8c830f2e0b0c6108405067e07e46be87490f0e01e200ec00d1b8a01f46d680291bf2206c00e8df6805300348e88df711322e2200ec01d01822e2200ec00d1bda3714552838f02ee47446fc835910ba37d40718c20803705fc45c40198f0602aa00bc3e91ed5005637786f302c5004e1a08b0c800701f45b940018002001c37c80030dd6070c0858087002a005c00c801b002603d41b2801d00523f2c76f86870b3d00a637c802b17a600a443583cd204500ae77b8ed30d0e18b4019803d0db500a637c8608803b0d9437c8fdf1f561824771401b85721fb48128fcd1fde086401d4013800e070c0858087014a02d400a8001002e006401487bd0f8a16142c0857703b2003437584a706320c3c3a4837300360654009802325da03cc55d920301f20072009c2310202055400940298f1e0edc28340198dd6070c043829f0542001c000810b002a005c05a800d003200a426b80e880531afc1078319041a074406986130c3e472c08d40198386021c14f80190f1e06d200cc1c3010e0a8400a86eb000e000408580170b0215f405a80a5005612b401180c50032006c9844019821600a48598215029a1cec100856109d1005e2c280a50082005c14f82a1030604c4006817d01d1005e020800d031e06a409880e90f1e0edc0818338802b1bac7e28ff10386021c05a81d9001a02940858001000e026401180c5002a00dc39d8019009203a40258017007e02bc09d804d0052146c47d841b062d01363758fc501d2005c7f8817b022e439c1ff86de807f1bac064817b024e06542ba854d23fa00fa025c023018a02643758ff1031606441c4818f02be032408b804d0c26439c06b8c7d2649012649c83890351006632281f5062100560e180c5010e029408586eb0df2000c00a852f09f63ae47488eb5100600a4397829f0096072430b8e6e802b070c0628023010e0764085801502f2016c0d48191132d00560e180c500461bac7e28087001a042c000800701d2) (q (ReplayFast.packedGroup 6 0xaf403d825d106a0112007c01b0022008c2e3400b80162d72000c0010016000400d800f00da2c6401f400f80021e1c00f801b003a005416192cb00c6008458d8999001e00941a48b33128e005c0138b6f0f6e0e3c0bb90f710c622a41b382ef04b5009e17c9163041204ca012c0010042005400f801d06fe01245b7400f802a008400f801d001e0dfc59f8b6e801f003c3a480012596018c00d801500422c6c0a182c3000a00742c9801f1dae059428288ef167e43cc4138b6e801f27cc00a802100020b0c002801d0b261d24965806300362c6c0a1806508b6046401c8787003e00942af87a30112033400740259332011c0ca857300ae00f2010c00b0001005600f800105864b2c59f800500c6429448390f3002a43dc0108349164d008600f801d00020b0c00290a5120e43cc9658063002a43dc2c7853d1212195c1f58b3f035e2dc4012838b004100960ea82c3000a429448486572596018c92b802316d2028c0c4802e804303341df4015803e007400082c3000a42944848835167e006c587837f1eee203458e845900462c52000c01f0006008400a801d003e000c039801b006a2c3c3db802d0a8e16c47bb86590dce00cc3a487530d460014000813d00461ad2010c02500c600440108003003e0d2c9868b328043000c00d802500c60044010801f003a02342c7854719be242441a8eeb00f22c3a012c003069a007e011801b00a201c400e8055003e12bc012806b0016017404284b3033e0102012c05500ce16c42598085010e0104049840f01a2245c37480610af6160436180fb071617bc031401f80aa006c028801f0006019c0018547003a4a4448485b10122024c00d8051011a2cfc030846b000a15042c28074803f01c400f8069007e006c0288b3f00c205dc1618005001601743c180630286487c1c581b4803f002c02e82c3000a348c48390f30036014486c80288037007400d831b003e01c401280930046021400e801f00360c6c038802501260174048806b05860014691890911ba009c014c07d00c1009e00e801f00360c6c03880250126012c02a86ab012201ac02e8027058600142c781790f6e028c27f815d00b60102013c071004a01743cb80630a920b0c00280930096163c01380c700aa03b448486570a0a1d2412640278f0601c4012809300520204042808300fe027401380b70946157c27d818680530b0c0028071004a01743cb80630f06163c69180291212195c28287490046023c04b89430099009e042808301ce027200fca8500360cfc031401b806e25ec0138267006e00745ae801b16a20b0c002801f119a157200fc069214a242441a84590061006e01b80690006006c0d6801e80370074001803700362d746cd8909106a01a40bc8541000a0f0417f8b50803705e40cb81b30a82006a00bc007000a2e648f78016804b002c012401d809e0074031802b067e2d8a00ec02b16c600745db804f150a2c841a0800300fa2dd4061826e805700ac986803a805700ac0278b2100c6017c1c7830280bf00ac00e8b21176e2cfc5ba915321e6241c9998106803b002c00e402b934a00aa01dcb39009e00ec1a48062807700ec00189a5007f0edc0a981090ac61e3c04d403b96720d2c02740158f2600ec8988015003900ee5db807322622c6a00ac015007500d659f82ff006900ee039801a806b0d04108403180462d5a016c073006900863a4806d267a00143a98415164100764d2801c802b005436a80030b62019c03988bd00a9006e0018005002a277c08c8d130f3a257c012808b00e20f044c040158022006c010805112de005458740258036044200ec01b003a00440278021002a2dd2010c7c90049006e00d80310005006e008806300060edc1a380688007006c1db807d16e6000c00889a1002a01aa00dc0030022028200ac01d00ed000e00d8063002a2c7c0018bb9176a01ac03e8b7301322ef42c7837f0ce609ec002401b80d617441648015163e000c5dc8bb500d643dc8798907029202645de4015802a2d844d0802a802b01ac19f8a8500c5000e001806300d6174400a8b1f003616a44d0812e80372ed400186f9006602848b5806e802b000c03186f9176a01ac00d8b61002a00cc5de916b007d0056010806b134200ec25d84c109862e9c5ce8015000d006e0018063067e01aa001c6f9176a00b448390f30036017c0018b1e80bf215c02f400396c201ac7be8002805b037485280a480371be44418b1f00be008c00d802191a62dca00dc17700d60e3c0cb8bb5173a13040ee858d0e3e241c484890b21e6195c8d088270a2a056c5ce85a9176a2684311801b000e16f42158189085a08f4016401b8262006c010405f976a2ee40358033177a029c58f807d007f2dcc02f803e814f01ac0d682a71eee0dfc5b940a5800a001c0ee83f3173901be5b9806b02461ef45de835900dd028603185d100d502160428054813b020c868807e801b00340874097801a051204ac00d0209024e00680ee81230034070408f801a0a42043c00d05190216006828a810700341444081801a0a1a03fc00d016101ee00684de80f300340f44075801a072a038c00d130d01b600681d080d700345c14069801a2d4a030c00d16c901760068b7e80ab00345bc4051801a2c42027c00d170901360068b28809700345c04041801a2dea019c00d1055) (ReplayFast.packedGroup 4 0x27c03e80010f7a002c0018011001e018c0118857193e0014004800d002e04b42e3808d162a2c740098007068204dc5868cd1162d004e00580030012003c031800d0262004c473834b0029005e0048001001e018c42b80110016000c4cc808d12dd0026007806302620004009800b000616a40048019002e01c41a589728013003c0318131000216a402981e1001100660038001026a002c00185dd00324a242a5401980460044000813509e204547c84017832a146c07b80ca802b003c03181ad0022002c3384013801e018c0a6813102a64c24007806300021ef40ed80430b52057a007c00f0023002c00180010b6215a408e896f0046019c4c7400f8016000c0b0834d0002002c0018071025a0252005d1d1000301f4000801b00222c34007801f003a2d441a690f7000643cc483814900150046007833f003d003e031800f0022000a007c00f0002006c00f801d1036004a008c131001e01641618005214a242432b8017029a04a4011801516d200440ea88e70312001a00bc059001e0b0c002856302622c6401180150032000498481d50021005629e801f003600741bf86730d920dfc37340118002007c5a8833d164d003e00d8011163600045ae800f0006016400e801f029604c416180050b2601f45b787b706fe209c2b283cb10c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32369 : (runProg 6 (evenMask 217) (s32369,get4 s32369 0) p32369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h28 h64 h70 h78 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3262 u111 111) 127),(R Z7600 u94 94),(R u1 Z3 1)⟩,⟨(R Z962 u23 23),(R Z4256 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1781,Z5000,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z5811,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z179,Z3517,Z7823,Z179⟩,⟨(R u70 Z1133 70),Z4554,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1981,Z5275,Z1981,Z1981⟩,⟨Z2679,Z6422,Z2679,Z2679⟩⟩,⟨⟨(R u70 Z391 70),Z3735,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u90 Z1287 90),(R Z4746 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2176,(R Z5444 u22 22),Z2176,Z2176⟩,⟨Z2846,(R Z6868 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u109 Z657 109),(R Z4006 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4864 u8 8),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),Z5675,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3009 43),(R Z7374 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3305,(R Z7656 u94 94),(R u65 Z28 65)⟩,⟨(R u28 Z994 28),(R Z4324 u22 22),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1849,Z5022,Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6002,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3582,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1186 87),Z4590,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,(R Z5318 u22 22),Z2038,Z2038⟩,⟨Z2731,Z6510,Z2731,Z2731⟩⟩,⟨⟨(R Z483 u26 26),Z3799,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u28 Z1364 28),(R Z4782 u8 8),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u43 Z2224 43),(R Z5462 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2874,(R (R Z7179 u16 16) u94 94),Z2874,Z2874⟩⟩,⟨⟨Z750,(R Z4038 u8 8),Z750,Z750⟩,⟨(R u127 Z1605 127),(R Z4883 u8 8),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2361 109),Z5709,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3089,(R (R Z7394 u16 16) u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,Z7708,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1018,(R Z4354 u22 22),Z1018,Z1018⟩,⟨Z1877,Z5048,Z1877,Z1877⟩,⟨Z2634,(R Z6170 u16 16),Z2634,Z2634⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3619,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z4636,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2063,Z5364,Z2063,Z2063⟩,⟨Z2774,Z6646,Z2774,Z2774⟩⟩,⟨⟨Z512,Z3842,Z512,Z512⟩,⟨(R u28 Z1420 28),(R (R Z4804 u8 8) u22 22),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2245 43),(R Z5483 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u49 Z2902 49),Z7280,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z816 78),Z4092,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1627,Z4928,Z1627,Z1627⟩,⟨Z2480,Z5748,Z2480,Z2480⟩,⟨(R u109 Z3139 109),Z7439,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R (R Z7786 u64 64) u94 94),(R u65 Z130 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4498,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1924 109),(R Z5219 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2663,(R Z6286 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z335,Z3675,Z335,Z335⟩,⟨Z1241,Z4700,Z1241,Z1241⟩,⟨Z2093,Z5387,Z2093,Z2093⟩,⟨(R (R Z2812 u23 23) u63 63),Z6787,(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨Z565,Z3877,Z565,Z565⟩,⟨Z1471,(R Z4846 u8 8),Z1471,Z1471⟩,⟨(R u107 Z2277 107),Z5655,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2973,(R (R Z7342 u16 16) u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4212,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4957 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z5777,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3207 u94 94),Z7507,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3293 127),Z7608,(R u1 Z9 1)⟩,⟨Z970,Z4272,Z970,Z970⟩,⟨(R u43 Z1792 43),Z5006,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z5826,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z184,Z3524,Z7833,Z184⟩,⟨(R Z1143 u94 94),Z4564,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u70 Z1988 70),Z5283,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u49 Z2686 49),Z6438,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u70 Z395 70),Z3759,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u90 Z1342 90),(R Z4768 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2202,(R Z5448 u22 22),Z2202,Z2202⟩,⟨Z2853,Z6872,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z664 109),(R Z4012 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4869 u8 8),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2329,Z5681,Z2329,Z2329⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7378 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3310,Z7661,(R u65 Z34 65)⟩,⟨(R u28 Z998 28),(R Z4330 u22 22),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1856,Z5027,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6014,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3591,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1190 87),Z4600,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2046 u111 111),(R Z5322 u22 22),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2745,(R Z6574 u94 94),Z2745,Z2745⟩⟩,⟨⟨(R u90 Z488 90),Z3813,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1371,(R Z4789 u8 8),Z1371,Z1371⟩,⟨(R u107 Z2229 107),(R Z5467 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2880,(R (R Z7187 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨(R Z775 u111 111),Z4056,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u87 Z1609 87),(R Z4887 u8 8),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5715,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3101 u92 92),Z7400,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R Z7771 u94 94),(R u65 Z71 65)⟩,⟨Z1025,(R Z4362 u22 22),Z1025,Z1025⟩,⟨Z1884,Z5196,Z1884,Z1884⟩,⟨Z2646,(R Z6198 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u70 Z292 70),Z3635,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4652,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2080,Z5370,Z2080,Z2080⟩,⟨Z2780,Z6682,Z2780,Z2780⟩⟩,⟨⟨(R u43 Z530 43),Z3849,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1430 28),(R (R Z4808 u8 8) u22 22),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2249 43),(R Z5494 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2946,(R (R Z7298 u16 16) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z820,Z4104,Z820,Z820⟩,⟨Z1659,Z4941,Z1659,Z1659⟩,⟨(R Z2484 u111 111),Z5757,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7457 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3467,(R Z7791 u94 94),Z161⟩,⟨(R u87 Z1071 87),Z4516,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1944,Z5250,Z1944,Z1944⟩,⟨Z2667,(R Z6314 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z342 87),Z3683,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1246,Z4716,Z1246,Z1246⟩,⟨Z2097,Z5395,Z2097,Z2097⟩,⟨(R u127 Z2821 127),(R Z6820 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z612 u92 92),Z3966,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1490,(R Z4851 u8 8),Z1490,Z1490⟩,⟨(R u45 Z2300 45),Z5660,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R (R Z7362 u16 16) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4220,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1742,(R Z4961 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z5784,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u127 Z3238 127),(R Z7534 u94 94),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3297 127),(R Z7629 u64 64),(R u65 Z20 65)⟩,⟨(R u87 Z981 87),Z4288,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1818 107),Z5012,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z5860,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z188,Z3547,(R Z7839 u64 64),Z188⟩,⟨(R u87 Z1178 87),Z4572,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2000,Z5301,Z2000,Z2000⟩,⟨(R u113 Z2708 113),(R Z6458 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z4774 u8 8),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2206,(R Z5452 u22 22),Z2206,Z2206⟩,⟨(R Z2865 u64 64),(R Z6883 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4020 u8 8),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1578,(R Z4873 u8 8),Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z5687,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3045 107),(R Z7383 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z7673,(R u1 Z39 1)⟩,⟨(R u28 Z1003 28),(R Z4336 u22 22),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1862,Z5036,Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z6118,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3602,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1195 87),Z4610,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2050,Z5352,Z2050,Z2050⟩,⟨(R Z2759 u22 22),(R Z6586 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3818,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1407 u92 92),(R Z4793 u8 8),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2234 107),(R Z5471 u22 22),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2884,Z7232,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z806 78),(R Z4064 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z4892 u8 8),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨Z2435,Z5722,Z2435,Z2435⟩,⟨Z3105,Z7412,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,(R Z7776 u94 94),(R u1 Z92 1)⟩,⟨Z1034,Z4476,Z1034,Z1034⟩,⟨Z1888,(R Z5210 u22 22),Z1888,Z1888⟩,⟨Z2651,Z6218,Z2651,Z2651⟩⟩,⟨⟨Z315,Z3652,Z315,Z315⟩,⟨(R u87 Z1231 87),Z4668,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2084,Z5375,Z2084,Z2084⟩,⟨Z2784,Z6742,Z2784,Z2784⟩⟩,⟨⟨(R u107 Z547 107),Z3861,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R Z1434 u26 26) 28),(R Z4838 u8 8),(R u28 (R Z1434 u26 26) 28),(R u28 (R Z1434 u26 26) 28)⟩,⟨(R u107 Z2269 107),(R Z5499 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2957,(R (R Z7323 u16 16) u94 94),Z2957,Z2957⟩⟩,⟨⟨Z828,Z4114,Z828,Z828⟩,⟨(R (R Z1673 u92 92) u94 94),Z4946,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2491 49),Z5763,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3179 u64 64),(R Z7467 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3493,Z7798,(R Z166 u8 8)⟩,⟨(R u87 Z1082 87),Z4524,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1964,Z5256,Z1964,Z1964⟩,⟨Z2671,Z6374,Z2671,Z2671⟩⟩,⟨⟨(R u87 Z346 87),Z3708,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1275 u26 26),(R (R Z4736 u8 8) u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2101,Z5406,Z2101,Z2101⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z6850 u94 94),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R Z616 u92 92),(R Z3984 u8 8),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1509,(R Z4855 u8 8),Z1509,Z1509⟩,⟨(R u45 Z2312 45),Z5665,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2987 90),(R (R Z7366 u16 16) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u90 Z926 90),Z4236,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1756,Z4991,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z5796,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u127 Z3244 127),Z7546,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3301,(R Z7642 u64 64),(R u65 Z24 65)⟩,⟨Z990,Z4300,Z990,Z990⟩,⟨Z1837,Z5017,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z5978,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z192,Z3555,(R Z7851 u64 64),Z192⟩,⟨(R u87 Z1182 87),Z4576,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2018,Z5310,Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z6486,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z4778 u8 8),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2218 43),(R Z5458 u22 22),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2870,(R Z7141 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R Z746 u16 16),(R Z4030 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1601,(R Z4878 u8 8),Z1601,Z1601⟩,⟨(R u109 Z2357 109),Z5698,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u28 Z3067 28),(R Z7388 u16 16),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R Z7687 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u28 Z1007 28),(R Z4346 u22 22),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1870,Z5043,Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6150,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3614,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u87 Z1199 87),Z4624,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2055,Z5358,Z2055,Z2055⟩,⟨Z2768,(R (R Z6598 u64 64) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3826,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1411 u92 92),(R Z4797 u8 8),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5478 u22 22),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2888,(R Z7259 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z812,Z4080,Z812,Z812⟩,⟨(R u127 Z1617 127),(R Z4898 u8 8),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5732,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3124 45),Z7429,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,(R Z7782 u94 94),(R u65 Z117 65)⟩,⟨(R Z1040 u92 92),Z4484,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u45 Z1898 45),(R Z5214 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2659,(R (R Z6258 u16 16) u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u87 Z329 87),Z3661,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1235 87),Z4680,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2089,Z5379,Z2089,Z2089⟩,⟨Z2790,(R Z6773 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z556 107),Z3873,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,(R Z4842 u8 8),Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R Z5504 u22 22),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2968 u26 26),(R Z7332 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4194 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1677 u92 92) u94 94),Z4950,(R (R Z1677 u92 92) u94 94),(R (R Z1677 u92 92) u94 94)⟩,⟨(R u49 Z2499 49),Z5770,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3184 u64 64),Z7493,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z174,Z3500,Z7818,Z174⟩,⟨Z1125,Z4540,Z1125,Z1125⟩,⟨(R Z1969 u6 6),Z5269,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2675,Z6402,Z2675,Z2675⟩⟩,⟨⟨(R u70 Z382 70),Z3716,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u90 Z1281 90),(R Z4742 u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5412,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R (R Z6855 u64 64) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z3992 u8 8) u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1515 u94 94),(R Z4860 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2317 109),Z5670,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2991 90),(R Z7370 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z957 u23 23),Z4244,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1775,Z4996,Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z5800,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u127 Z3255 127),Z7567,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R Z3263 u111 111) 127),(R Z7601 u94 94),(R u1 Z4 1)⟩,⟨(R u87 Z967 87),Z4266,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1782,Z5002,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z5812,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3519,(R Z7826 u64 64),Z181⟩,⟨Z1134,Z4556,Z1134,Z1134⟩,⟨(R u70 Z1982 70),Z5278,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2680,Z6426,Z2680,Z2680⟩⟩,⟨⟨(R u70 Z392 70),Z3739,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1290 90),(R Z4747 u8 8),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2177,(R Z5445 u22 22),Z2177,Z2177⟩,⟨Z2847,Z6869,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z659 109),(R Z4007 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z4865 u8 8),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2326 109),Z5676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7375 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3306,(R Z7657 u94 94),(R u65 Z29 65)⟩,⟨Z995,(R Z4326 u22 22),Z995,Z995⟩,⟨Z1850,Z5023,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6005,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3583,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1187 87),Z4592,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2041,(R Z5319 u22 22),Z2041,Z2041⟩,⟨Z2734,Z6514,Z2734,Z2734⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3800,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u28 Z1365 28),(R (R Z4784 u8 8) u22 22),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2225 43),(R Z5464 u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2875,(R Z7182 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R Z772 u111 111),(R Z4040 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u87 Z1606 87),(R Z4884 u8 8),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5711,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3090,(R (R Z7397 u16 16) u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R Z7711 u64 64),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,(R Z4356 u22 22),Z1019,Z1019⟩,⟨Z1879,Z5049,Z1879,Z1879⟩,⟨Z2636,Z6182,Z2636,Z2636⟩⟩,⟨⟨(R u70 Z289 70),Z3620,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4640,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2066,Z5365,Z2066,Z2066⟩,⟨Z2775,Z6657,Z2775,Z2775⟩⟩,⟨⟨(R u43 Z519 43),Z3843,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1421 28),(R (R Z4805 u8 8) u22 22),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2246 43),(R Z5485 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),Z7281,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z817 78),Z4094,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u28 Z1630 28),Z4933,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨Z2481,Z5750,Z2481,Z2481⟩,⟨(R u109 Z3141 109),(R Z7454 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z139,Z3462,(R Z7787 u94 94),Z139⟩,⟨(R (R Z1065 u22 22) u23 23),Z4500,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),(R Z5220 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R (R Z6289 u16 16) u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z336 87),Z3677,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1242,Z4704,Z1242,Z1242⟩,⟨Z2094,Z5388,Z2094,Z2094⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z6797 u94 94),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u28 Z573 28),Z3878,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1472,(R Z4847 u8 8),Z1472,Z1472⟩,⟨(R u107 Z2278 107),Z5657,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2976 90),(R (R Z7344 u16 16) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4214,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4958 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z5779,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3208 u94 94),Z7517,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3294 127),(R Z7611 u64 64),(R u1 Z12 1)⟩,⟨Z971,Z4278,Z971,Z971⟩,⟨(R u43 Z1801 43),Z5007,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2530 49),Z5830,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3525,Z7834,Z185⟩,⟨(R u87 Z1175 87),Z4566,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1989 70),Z5288,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u49 Z2687 49),Z6442,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z404,Z3760,Z404,Z404⟩,⟨(R u90 Z1343 90),(R (R Z4769 u8 8) u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2203,(R Z5449 u22 22),Z2203,Z2203⟩,⟨Z2856,(R Z6873 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4014 u8 8),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1572,(R Z4870 u8 8),Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z5682,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3041 107),(R Z7379 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,Z3316,Z7663,Z35⟩,⟨(R u28 Z1000 28),(R Z4331 u22 22),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1858,Z5030,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6022,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3598,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),Z4604,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2047 u111 111),(R Z5323 u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2748,(R Z6578 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3814,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1400,(R Z4790 u8 8),Z1400,Z1400⟩,⟨(R u107 Z2230 107),(R Z5468 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2881,(R Z7193 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R Z776 u111 111),Z4058,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1610,(R Z4889 u8 8),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5717,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3102 u92 92),(R Z7402 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z88,Z3353,(R Z7772 u94 94),Z88⟩,⟨Z1027,(R Z4364 u22 22),Z1027,Z1027⟩,⟨Z1885,Z5198,Z1885,Z1885⟩,⟨Z2647,Z6209,Z2647,Z2647⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3637,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1228 87),Z4656,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2081,Z5371,Z2081,Z2081⟩,⟨Z2781,Z6694,Z2781,Z2781⟩⟩,⟨⟨(R u43 Z531 43),Z3854,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1431 28),(R (R Z4809 u8 8) u22 22),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2250 43),(R Z5495 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2947,(R Z7301 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z821,Z4106,Z821,Z821⟩,⟨Z1661,Z4942,Z1661,Z1661⟩,⟨(R Z2485 u111 111),Z5758,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨(R u109 Z3150 109),(R Z7458 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3488,(R Z7792 u94 94),(R Z162 u8 8)⟩,⟨(R u87 Z1072 87),Z4518,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1949,Z5253,Z1949,Z1949⟩,⟨Z2668,Z6350,Z2668,Z2668⟩⟩,⟨⟨(R u87 Z343 87),Z3684,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1247,Z4724,Z1247,Z1247⟩,⟨Z2098,Z5403,Z2098,Z2098⟩,⟨(R u127 (R u87 Z2822 87) 127),Z6823,(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨Z613,(R Z3974 u8 8),Z613,Z613⟩,⟨Z1491,(R Z4852 u8 8),Z1491,Z1491⟩,⟨(R u45 Z2309 45),Z5661,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2984,(R (R Z7363 u16 16) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u90 Z920 90),Z4224,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1748,(R Z4962 u22 22),Z1748,Z1748⟩,⟨(R u113 Z2513 113),Z5786,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u127 Z3239 127),(R Z7535 u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3298 127),(R Z7634 u94 94),(R u65 Z21 65)⟩,⟨Z982,Z4292,Z982,Z982⟩,⟨(R u107 Z1819 107),Z5014,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z5864,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3548,Z7844,Z189⟩,⟨(R u87 Z1179 87),Z4573,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2006,Z5303,Z2006,Z2006⟩,⟨(R u113 Z2712 113),Z6466,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z4775 u8 8),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2212 43),(R Z5454 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),(R (R Z7059 u16 16) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4024 u8 8),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1584,(R Z4874 u8 8),Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z5689,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3052,(R Z7384 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,Z7675,(R u1 Z43 1)⟩,⟨(R u28 Z1004 28),(R Z4338 u22 22),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1863,Z5037,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6122,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3603,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1196 87),Z4612,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2051,Z5353,Z2051,Z2051⟩,⟨(R Z2760 u22 22),(R Z6587 u94 94),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u78 Z498 78),Z3821,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1408 u92 92),(R Z4794 u8 8),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2238 107),(R Z5473 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2885,(R Z7237 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z807 78),Z4074,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u127 Z1614 127),(R Z4894 u8 8),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2456 u64 64),Z5723,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3111 45),(R Z7414 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3413,(R Z7778 u94 94),(R u1 Z100 1)⟩,⟨(R Z1036 u92 92),Z4478,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1889,(R Z5211 u22 22),Z1889,Z1889⟩,⟨Z2652,Z6226,Z2652,Z2652⟩⟩,⟨⟨Z318,Z3653,Z318,Z318⟩,⟨(R u87 Z1232 87),Z4674,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2085,Z5376,Z2085,Z2085⟩,⟨Z2785,(R Z6755 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z548 107),Z3863,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 (R Z1435 u26 26) 28),(R Z4839 u8 8),(R u28 (R Z1435 u26 26) 28),(R u28 (R Z1435 u26 26) 28)⟩,⟨(R u107 Z2270 107),(R Z5500 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2958,(R Z7324 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4116,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1674 u92 92) u94 94),Z4947,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u49 Z2492 49),Z5764,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3180 u64 64),Z7468,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3495,Z7803,(R Z167 u8 8)⟩,⟨(R u87 Z1083 87),Z4528,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1965 u6 6),Z5263,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2672,Z6382,Z2672,Z2672⟩⟩,⟨⟨Z348,Z3710,Z348,Z348⟩,⟨(R Z1276 u26 26),(R Z4739 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5408,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 Z2830 127),(R Z6851 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z617 u92 92),(R Z3986 u8 8),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1510,(R Z4856 u8 8),Z1510,Z1510⟩,⟨(R u109 Z2314 109),Z5666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2988 90),(R (R Z7367 u16 16) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z927 90),Z4238,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1768,Z4992,Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z5797,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u127 Z3246 127),Z7547,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R Z7652 u94 94),(R u65 Z25 65)⟩,⟨(R u28 Z991 28),Z4304,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1840,Z5018,Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z5982,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z193,Z3557,Z193,Z193⟩,⟨(R u87 Z1183 87),Z4578,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2020,(R Z5315 u22 22),Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z6490 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z463,Z3793,Z463,Z463⟩,⟨Z1360,(R Z4779 u8 8),Z1360,Z1360⟩,⟨(R u43 Z2219 43),(R Z5459 u22 22),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2871,(R Z7142 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z747 u16 16),(R Z4032 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1602 127),(R Z4879 u8 8),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2358 109),Z5703,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3073 u64 64),(R Z7390 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,(R Z7700 u94 94),(R u65 Z63 65)⟩,⟨Z1008,(R Z4348 u22 22),Z1008,Z1008⟩,⟨Z1873,Z5044,Z1873,Z1873⟩,⟨Z2626,Z6154,Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3615,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1200 87),Z4626,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2057,Z5360,Z2057,Z2057⟩,⟨Z2769,Z6614,Z2769,Z2769⟩⟩,⟨⟨(R u78 Z503 78),Z3829,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1412,(R (R Z4801 u8 8) u22 22),Z1412,Z1412⟩,⟨Z2242,(R Z5479 u22 22),Z2242,Z2242⟩,⟨Z2889,(R Z7261 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z813,Z4086,Z813,Z813⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z4899 u8 8),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5734,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3125 45),(R Z7433 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3420,(R Z7783 u94 94),(R u65 Z118 65)⟩,⟨(R Z1041 u92 92),Z4488,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u45 Z1899 45),(R Z5216 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,(R Z6266 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z331,Z3671,Z331,Z331⟩,⟨(R u87 Z1236 87),Z4684,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2090,Z5380,Z2090,Z2090⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z6775 u16 16),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z557 107),Z3874,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1467,(R Z4843 u8 8),Z1467,Z1467⟩,⟨(R u107 Z2274 107),(R Z5506 u22 22),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2970 u26 26),(R (R Z7334 u16 16) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4196 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,(R Z4954 u22 22),Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z5774,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3195,Z7494,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z175,Z3501,Z7819,Z175⟩,⟨(R u70 Z1127 70),Z4544,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1973 70),Z5271,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2676,Z6406,Z2676,Z2676⟩⟩,⟨⟨(R u70 Z383 70),Z3718,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u90 Z1283 90),(R Z4743 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5413,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z6857,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4002 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1516 u94 94),(R Z4861 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2322 109),Z5672,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2992 90),(R Z7371 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z958 u23 23),Z4246,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1778,Z4997,Z1778,Z1778⟩,⟨Z2522,Z5802,Z2522,Z2522⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7577 u64 64),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3291 127),(R (R Z7604 u64 64) u94 94),(R u1 Z5 1)⟩,⟨(R u87 Z968 87),Z4268,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1784,Z5003,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5814,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3521,(R Z7829 u64 64),Z182⟩,⟨(R u70 Z1137 70),Z4558,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1984 70),Z5281,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2681,Z6430,Z2681,Z2681⟩⟩,⟨⟨(R u70 Z393 70),Z3756,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1306,(R Z4748 u8 8),Z1306,Z1306⟩,⟨Z2178,(R Z5446 u22 22),Z2178,Z2178⟩,⟨Z2850,Z6870,Z2850,Z2850⟩⟩,⟨⟨(R u109 Z660 109),(R Z4008 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z4866 u8 8),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2327 109),Z5677,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3033 107),(R (R Z7376 u16 16) u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3307,(R (R Z7659 u64 64) u94 94),(R u65 Z30 65)⟩,⟨Z996,(R Z4328 u22 22),Z996,Z996⟩,⟨Z1851,Z5025,Z1851,Z1851⟩,⟨Z2574,Z6006,Z2574,Z2574⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3586,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1188 87),Z4594,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2043 u111 111),(R Z5320 u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2736,Z6518,Z2736,Z2736⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3810,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u28 Z1368 28),(R Z4787 u8 8),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u107 Z2226 107),(R Z5465 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2877,(R Z7183 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R Z773 u111 111),(R Z4042 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z4885 u8 8),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u109 Z2363 109),Z5713,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3099,Z7398,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3341,Z7718,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1021,(R Z4358 u22 22),Z1021,Z1021⟩,⟨Z1881,Z5052,Z1881,Z1881⟩,⟨Z2639,Z6186,Z2639,Z2639⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3632,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z4642,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2076,Z5366,Z2076,Z2076⟩,⟨Z2777,Z6666,Z2777,Z2777⟩⟩,⟨⟨(R u43 Z522 43),Z3845,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1422 28),(R (R Z4806 u8 8) u22 22),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 Z2247 43),(R Z5486 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),(R Z7282 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z818 78),Z4096,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u28 Z1636 28),(R Z4937 u22 22),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R Z2482 u111 111),Z5754,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7455 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R Z7789 u94 94),Z141⟩,⟨(R Z1068 u23 23),Z4504,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1939,Z5248,Z1939,Z1939⟩,⟨Z2665,(R (R Z6290 u16 16) u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u87 Z340 87),Z3680,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1244,Z4712,Z1244,Z1244⟩,⟨Z2095,Z5392,Z2095,Z2095⟩,⟨(R u127 Z2815 127),Z6800,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u28 Z579 28),Z3881,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1477,(R Z4849 u8 8),Z1477,Z1477⟩,⟨Z2294,Z5658,Z2294,Z2294⟩,⟨(R u90 Z2979 90),(R Z7345 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4216,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4959 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z5781,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3209 u94 94),(R Z7531 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3295 127),Z7612,(R u1 Z18 1)⟩,⟨(R u87 Z979 87),Z4280,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z1802 43),Z5008,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2531 49),Z5854,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,Z3545,(R Z7836 u64 64),Z186⟩,⟨(R u87 Z1176 87),Z4568,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1990,Z5298,Z1990,Z1990⟩,⟨(R u49 Z2688 49),(R Z6446 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z406,Z3761,Z406,Z406⟩,⟨(R u90 Z1353 90),(R Z4772 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2204,(R Z5450 u22 22),Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R Z6877 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4016 u8 8),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1573,(R Z4871 u8 8),Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z5683,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7380 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R Z7666 u64 64),(R u1 Z37 1)⟩,⟨Z1001,(R Z4332 u22 22),Z1001,Z1001⟩,⟨Z1859,Z5031,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z6026 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3599,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1192 87),Z4606,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2048 u111 111),(R Z5324 u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2756 u22 22),(R Z6582 u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u78 Z492 78),Z3816,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1401,(R Z4791 u8 8),Z1401,Z1401⟩,⟨(R u107 Z2232 107),(R Z5469 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2882,Z7196,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z804 78),Z4060,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u127 Z1611 127),(R Z4890 u8 8),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5718,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3103 u92 92),Z7406,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,(R Z7773 u94 94),(R u1 Z89 1)⟩,⟨Z1028,Z4470,Z1028,Z1028⟩,⟨Z1886,Z5203,Z1886,Z1886⟩,⟨Z2648,Z6210,Z2648,Z2648⟩⟩,⟨⟨(R u70 Z296 70),Z3639,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u87 Z1229 87),Z4660,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2082,Z5373,Z2082,Z2082⟩,⟨Z2782,(R Z6697 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u107 Z542 107),Z3859,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1432 28),(R (R Z4810 u8 8) u22 22),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2251 43),(R Z5496 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2949,(R Z7314 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z822,Z4108,Z822,Z822⟩,⟨Z1671,Z4943,Z1671,Z1671⟩,⟨(R Z2486 u111 111),Z5759,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3158,(R (R Z7460 u64 64) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3489,(R (R Z7793 u64 64) u94 94),(R Z164 u8 8)⟩,⟨Z1076,Z4520,Z1076,Z1076⟩,⟨Z1955,Z5254,Z1955,Z1955⟩,⟨Z2669,Z6358,Z2669,Z2669⟩⟩,⟨⟨Z344,Z3686,Z344,Z344⟩,⟨Z1253,(R Z4734 u8 8),Z1253,Z1253⟩,⟨Z2099,Z5404,Z2099,Z2099⟩,⟨(R u87 Z2823 87),(R Z6828 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z614 u92 92),(R Z3976 u8 8),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1492,(R Z4853 u8 8),Z1492,Z1492⟩,⟨(R u45 Z2310 45),Z5663,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2985 90),(R (R Z7364 u16 16) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 Z923 90),Z4228,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1754,(R Z4963 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z5789,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u127 Z3241 127),(R Z7536 u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3299 127),Z7635,(R u65 Z22 65)⟩,⟨Z986,Z4294,Z986,Z986⟩,⟨(R u107 Z1827 107),Z5015,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z5866,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3551,(R Z7845 u64 64),Z190⟩,⟨(R u87 Z1180 87),Z4574,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2009,Z5305,Z2009,Z2009⟩,⟨(R u113 Z2713 113),Z6470,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z4776 u8 8),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2214 43),(R Z5455 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z7073 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4026 u8 8),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1599,(R Z4876 u8 8),Z1599,Z1599⟩,⟨(R u45 Z2337 45),Z5693,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u28 Z3056 28),(R Z7386 u16 16),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R Z7677 u64 64),(R u1 Z44 1)⟩,⟨Z1005,(R Z4340 u22 22),Z1005,Z1005⟩,⟨Z1866,Z5038,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z6134 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3604,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1197 87),Z4614,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2052,Z5354,Z2052,Z2052⟩,⟨Z2762,(R Z6590 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u90 Z499 90),Z3823,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1409 u92 92),(R Z4795 u8 8),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2239 107),(R Z5475 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2886,Z7242,Z2886,Z2886⟩⟩,⟨⟨Z808,Z4076,Z808,Z808⟩,⟨(R u87 Z1615 87),(R Z4895 u8 8),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2457 u16 16),Z5727,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3113 45),Z7423,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3415,(R Z7779 u94 94),(R u65 Z115 65)⟩,⟨(R Z1037 u92 92),Z4480,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1890,(R Z5212 u22 22),Z1890,Z1890⟩,⟨Z2653,(R Z6242 u16 16),Z2653,Z2653⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3654,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1233 87),Z4676,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2086,Z5377,Z2086,Z2086⟩,⟨Z2786,Z6758,Z2786,Z2786⟩⟩,⟨⟨(R u107 Z551 107),Z3866,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 (R Z1437 u26 26) 28),(R Z4840 u8 8),(R u28 (R Z1437 u26 26) 28),(R u28 (R Z1437 u26 26) 28)⟩,⟨(R u107 Z2271 107),(R Z5501 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2960,(R Z7330 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4190,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1675 u94 94),Z4948,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2495 49),Z5765,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3181 u64 64),Z7474,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z172,Z3496,Z7813,Z172⟩,⟨Z1093,Z4532,Z1093,Z1093⟩,⟨(R Z1966 u6 6),Z5265,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2673,Z6386,Z2673,Z2673⟩⟩,⟨⟨(R u70 Z380 70),Z3712,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1278 u26 26),(R Z4740 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5409,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z6852 u94 94),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨Z618,(R Z3988 u8 8),Z618,Z618⟩,⟨(R Z1513 u94 94),(R Z4857 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2315 109),Z5668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2989,(R (R Z7368 u16 16) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z932,Z4240,Z932,Z932⟩,⟨Z1771,Z4993,Z1771,Z1771⟩,⟨(R u113 Z2518 113),Z5798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u127 Z3250 127),Z7552,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3303,(R Z7654 u94 94),(R u65 Z26 65)⟩,⟨Z992,Z4308,Z992,Z992⟩,⟨Z1841,Z5019,Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z5986,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3559,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1184 87),Z4580,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2021,(R Z5316 u22 22),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z6498 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z474,Z3794,Z474,Z474⟩,⟨(R u28 Z1361 28),(R Z4780 u8 8),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u43 Z2222 43),(R Z5460 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,(R (R Z7144 u64 64) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R Z748 u16 16),(R Z4034 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1603 87),(R Z4880 u8 8),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5705,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3080,(R (R Z7391 u16 16) u64 64),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R Z7701 u94 94),(R u65 Z64 65)⟩,⟨(R u28 Z1009 28),(R Z4350 u22 22),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1875,Z5045,Z1875,Z1875⟩,⟨Z2628,Z6162,Z2628,Z2628⟩⟩,⟨⟨(R u70 Z285 70),Z3616,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1201,Z4628,Z1201,Z1201⟩,⟨Z2060,Z5361,Z2060,Z2060⟩,⟨Z2771,Z6630,Z2771,Z2771⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3830,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u28 Z1418 28),(R (R Z4802 u8 8) u22 22),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2243 43),(R Z5481 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2890,Z7278,Z2890,Z2890⟩⟩,⟨⟨(R u78 Z814 78),Z4088,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1625,(R Z4901 u8 8),Z1625,Z1625⟩,⟨Z2478,Z5739,Z2478,Z2478⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7435 u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,(R Z7784 u94 94),(R u65 Z126 65)⟩,⟨Z1042,Z4492,Z1042,Z1042⟩,⟨Z1913,(R Z5217 u22 22),Z1913,Z1913⟩,⟨Z2661,(R Z6277 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u87 Z332 87),Z3672,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1238,Z4688,Z1238,Z1238⟩,⟨Z2091,Z5382,Z2091,Z2091⟩,⟨(R Z2810 u23 23),(R (R Z6778 u16 16) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),Z3875,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,(R Z4844 u8 8),Z1468,Z1468⟩,⟨(R u107 Z2275 107),Z5653,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2971 u26 26),(R Z7335 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4206,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4955 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z5775,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3205,Z7496,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z176,Z3503,Z7821,Z176⟩,⟨Z1128,Z4546,Z1128,Z1128⟩,⟨(R u70 Z1976 70),Z5273,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2677,(R Z6414 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z386,Z3719,Z386,Z386⟩,⟨(R u90 Z1284 90),(R Z4744 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2155,Z5415,Z2155,Z2155⟩,⟨Z2843,Z6863,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4004 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1517 u94 94),(R Z4862 u8 8),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),Z5673,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2993,(R Z7372 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R Z959 u23 23),Z4248,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1779,Z4998,Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z5803,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7583,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3292 127),Z7607,(R u1 Z8 1)⟩,⟨(R u87 Z969 87),Z4270,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u43 Z1789 43),Z5004,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5824,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z183,Z3522,(R Z7832 u64 64),Z183⟩,⟨(R u70 Z1140 70),Z4560,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1985 70),Z5282,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z394 70),Z3758,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u90 Z1341 90),(R Z4749 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2201,(R Z5447 u22 22),Z2201,Z2201⟩,⟨Z2852,Z6871,Z2852,Z2852⟩⟩,⟨⟨(R u109 Z663 109),(R Z4010 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z4868 u8 8),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5678,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u107 Z3035 107),(R Z7377 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3309,Z7660,(R u65 Z32 65)⟩,⟨(R u28 Z997 28),(R Z4329 u22 22),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1853,Z5026,Z1853,Z1853⟩,⟨Z2575,Z6007,Z2575,Z2575⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3589,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1189 87),Z4596,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2044 u111 111),(R Z5321 u22 22),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2737,Z6526,Z2737,Z2737⟩⟩,⟨⟨(R u78 Z486 78),Z3811,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 Z1369 28),(R Z4788 u8 8),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u107 Z2228 107),(R Z5466 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2879,(R Z7184 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R Z774 u111 111),(R Z4044 u8 8),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u127 Z1608 127),(R Z4886 u8 8),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5714,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3100 u92 92),Z7399,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R Z7770 u94 94),(R u65 Z69 65)⟩,⟨Z1022,(R Z4360 u22 22),Z1022,Z1022⟩,⟨Z1882,(R Z5193 u22 22),Z1882,Z1882⟩,⟨Z2645,Z6190,Z2645,Z2645⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3633,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z4644,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2077,Z5368,Z2077,Z2077⟩,⟨Z2778,Z6674,Z2778,Z2778⟩⟩,⟨⟨(R u43 Z525 43),Z3847,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 Z1423 28),(R (R Z4807 u8 8) u22 22),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u43 Z2248 43),(R Z5492 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2942,(R Z7286 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z819 78),Z4100,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z4940,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2483 u111 111),Z5756,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7456 u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨Z156,Z3465,(R (R Z7790 u64 64) u94 94),Z156⟩,⟨(R u87 Z1070 87),Z4508,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1943,Z5249,Z1943,Z1943⟩,⟨Z2666,Z6298,Z2666,Z2666⟩⟩,⟨⟨Z341,Z3682,Z341,Z341⟩,⟨Z1245,Z4714,Z1245,Z1245⟩,⟨Z2096,Z5393,Z2096,Z2096⟩,⟨(R u127 Z2818 127),Z6812,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z587 u16 16),Z3962,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1489,(R Z4850 u8 8),Z1489,Z1489⟩,⟨(R u45 Z2299 45),Z5659,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2982 90),(R (R Z7352 u16 16) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z906 u22 22),Z4218,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1731,(R Z4960 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z5783,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3210 u94 94),(R Z7533 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3296 127),Z7628,(R u65 Z19 65)⟩,⟨(R u87 Z980 87),Z4284,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1815 107),Z5009,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z5858,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3546,Z7838,Z187⟩,⟨(R u87 Z1177 87),Z4570,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1996,Z5299,Z1996,Z1996⟩,⟨(R u49 Z2694 49),Z6450,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3762,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z4773 u8 8),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2205,(R Z5451 u22 22),Z2205,Z2205⟩,⟨(R Z2864 u64 64),(R Z6880 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4018 u8 8),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1575,(R Z4872 u8 8),Z1575,Z1575⟩,⟨(R u45 Z2332 45),Z5685,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7382 u16 16) u64 64),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z7667,(R u1 Z38 1)⟩,⟨Z1002,(R Z4334 u22 22),Z1002,Z1002⟩,⟨Z1861,Z5032,Z1861,Z1861⟩,⟨(R u113 Z2602 113),Z6102,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3601,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),Z4608,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,(R Z5325 u22 22),Z2049,Z2049⟩,⟨(R Z2757 u22 22),(R Z6585 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z496 78),Z3817,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1404,(R Z4792 u8 8),Z1404,Z1404⟩,⟨(R u107 Z2233 107),(R Z5470 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2883,Z7209,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z805 78),(R Z4062 u22 22),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1612 87),(R Z4891 u8 8),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5721,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3104 u92 92),(R Z7410 u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3388,(R (R Z7775 u64 64) u94 94),(R u1 Z91 1)⟩,⟨Z1031,Z4472,Z1031,Z1031⟩,⟨Z1887,Z5204,Z1887,Z1887⟩,⟨Z2650,Z6214,Z2650,Z2650⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨(R u87 Z1230 87),Z4664,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2083,Z5374,Z2083,Z2083⟩,⟨Z2783,(R Z6710 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z545 107),Z3860,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1433 28),(R (R Z4811 u8 8) u22 22),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2252 43),(R Z5497 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2952,(R Z7321 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z823,Z4112,Z823,Z823⟩,⟨(R (R Z1672 u92 92) u94 94),Z4944,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2490 49),Z5762,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3176,Z7463,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z165,Z3491,(R (R Z7795 u64 64) u94 94),Z165⟩,⟨Z1077,Z4522,Z1077,Z1077⟩,⟨Z1960,Z5255,Z1960,Z1960⟩,⟨Z2670,(R Z6366 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z345 87),Z3707,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1254,(R Z4735 u8 8),Z1254,Z1254⟩,⟨Z2100,Z5405,Z2100,Z2100⟩,⟨(R u127 Z2827 127),Z6833,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z615 u92 92),(R Z3982 u8 8),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1503,(R Z4854 u8 8),Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z5664,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2986,(R (R Z7365 u16 16) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z924 90),Z4232,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1755,(R Z4964 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z5792,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u127 Z3242 127),(R (R Z7538 u64 64) u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3300 127),Z7638,(R u65 Z23 65)⟩,⟨Z989,Z4296,Z989,Z989⟩,⟨(R u107 Z1828 107),Z5016,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z5974,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,Z3553,(R Z7848 u64 64),Z191⟩,⟨(R u87 Z1181 87),Z4575,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,Z5308,Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z6478,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3773,Z455,Z455⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4777 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2216 43),(R Z5456 u22 22),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2868,(R Z7086 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z724,(R Z4028 u8 8),Z724,Z724⟩,⟨(R u87 Z1600 87),(R Z4877 u8 8),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2356 109),Z5694,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u28 Z3061 28),(R (R Z7387 u16 16) u64 64),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3324,(R Z7684 u64 64),(R u1 Z45 1)⟩,⟨(R u28 Z1006 28),(R Z4344 u22 22),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1867,Z5042,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6142,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3613,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1198 87),Z4616,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2054,Z5357,Z2054,Z2054⟩,⟨Z2764,(R Z6594 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u90 Z501 90),Z3825,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1410 u92 92),(R Z4796 u8 8),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2240 107),(R Z5477 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2887,(R Z7258 u94 94),Z2887,Z2887⟩⟩,⟨⟨Z811,Z4078,Z811,Z811⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z4896 u8 8),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5728,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3115 45),(R Z7425 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,(R Z7780 u94 94),(R u65 Z116 65)⟩,⟨(R Z1039 u92 92),Z4482,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z1892 45),(R Z5213 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2654,(R Z6246 u16 16),Z2654,Z2654⟩⟩,⟨⟨Z328,Z3656,Z328,Z328⟩,⟨(R u87 Z1234 87),Z4678,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2088,Z5378,Z2088,Z2088⟩,⟨Z2787,(R (R Z6770 u16 16) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z554 107),Z3868,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 (R Z1439 u26 26) 28),(R Z4841 u8 8),(R u28 (R Z1439 u26 26) 28),(R u28 (R Z1439 u26 26) 28)⟩,⟨(R u107 Z2272 107),(R Z5503 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2963,(R (R Z7331 u16 16) u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4192,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1676 u92 92),Z4949,(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨(R u49 Z2496 49),Z5766,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3182 u64 64),(R Z7492 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3498,(R Z7814 u64 64),Z173⟩,⟨(R u70 Z1124 70),Z4536,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1967 u6 6),Z5268,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2674,Z6394,Z2674,Z2674⟩⟩,⟨⟨(R u70 Z381 70),Z3713,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1279 u26 26),(R Z4741 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5410,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z6853 u94 94),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z3990 u8 8) u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),(R Z4859 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2316 109),Z5669,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2990 90),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z936,Z4242,Z936,Z936⟩,⟨Z1772,Z4994,Z1772,Z1772⟩,⟨(R u113 Z2520 113),Z5799,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u127 Z3252 127),Z7562,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3304,(R Z7655 u94 94),(R u65 Z27 65)⟩,⟨Z993,(R Z4322 u22 22),Z993,Z993⟩,⟨Z1847,Z5021,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z5994 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3581,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1185 87),Z4584,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2025,(R Z5317 u22 22),Z2025,Z2025⟩,⟨(R u113 Z2726 113),Z6506,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3795,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u28 Z1362 28),(R Z4781 u8 8),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2223 43),(R Z5461 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2873,(R Z7176 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z749 u16 16),(R Z4036 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(R Z4881 u8 8),Z1604,Z1604⟩,⟨(R u109 Z2360 109),Z5708,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3083,(R Z7393 u16 16),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7707,(R u65 Z65 65)⟩,⟨Z1016,(R Z4352 u22 22),Z1016,Z1016⟩,⟨Z1876,Z5047,Z1876,Z1876⟩,⟨Z2633,(R Z6169 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3618,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1219,Z4632,Z1219,Z1219⟩,⟨Z2061,Z5363,Z2061,Z2061⟩,⟨Z2773,Z6638,Z2773,Z2773⟩⟩,⟨⟨(R u90 Z505 90),Z3831,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u28 Z1419 28),(R (R Z4803 u8 8) u22 22),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2244 43),(R Z5482 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2892,Z7279,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z815 78),Z4090,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u28 Z1626 28),(R Z4922 u22 22),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨Z2479,Z5744,Z2479,Z2479⟩,⟨(R u109 Z3137 109),Z7436,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,(R Z7785 u94 94),(R u65 Z128 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4496,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1918 109),(R Z5218 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,(R Z6278 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u87 Z334 87),Z3674,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1239,Z4696,Z1239,Z1239⟩,⟨Z2092,Z5385,Z2092,Z2092⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z6784 u94 94),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨Z559,Z3876,Z559,Z559⟩,⟨Z1470,(R Z4845 u8 8),Z1470,Z1470⟩,⟨(R u107 Z2276 107),Z5654,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2972 u26 26),(R Z7338 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4208,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4956 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),Z5776,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3206 u94 94),(R Z7503 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨Z178,Z3506,(R Z7822 u64 64),Z178⟩,⟨(R u70 Z1131 70),Z4548,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1979 70),Z5274,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2678,Z6418,Z2678,Z2678⟩⟩,⟨⟨(R u70 Z390 70),Z3733,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 Z1286 90),(R Z4745 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2175,(R Z5443 u22 22),Z2175,Z2175⟩,⟨Z2844,Z6865,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4005 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(R Z4863 u8 8),Z1523,Z1523⟩,⟨(R u109 Z2324 109),Z5674,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R Z7373 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z960,(R Z4254 u22 22),Z960,Z960⟩,⟨Z1780,Z4999,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z5805,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7584,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32369 ok32369)
