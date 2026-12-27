import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s39704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634747998) (lf 9445795906519405789222) (lf 57349)) (node (lf 22542605918217) (lf 107213927219244) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 1144001175226794014) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 1099000917376532542) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370119) (lf 3424553) (lf 1062963873080770640) (lf 110511187370119)) (node (lf 131953275011216) (lf 954842291477118992) (lf 131953275011216) (lf 131953275011216)) (node (lf 15906611405) (lf 9372080991117006307372) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091627) (lf 8781496930589865377800) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697059465) (lf 3473749) (lf 9445669822222513602628) (lf 114908697059465)) (node (lf 12282388647) (lf 6863008534118911098904) (lf 12282388647) (lf 12282388647)) (node (lf 1744981) (lf 9298239990318203011150) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 801737500627714068) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4093878293) (lf 878285499884830736) (lf 4093878293) (lf 4093878293)) (node (lf 95509714816837451367415836) (lf 837768490630152220) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826971) (lf 116010289250342) (lf 1826971) (lf 1826971)) (node (lf 16577896681) (lf 7010609514903689986084) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597579) (lf 9408965512754617893054) (lf 7010609518202224869418) (lf 1597579)) (node (lf 1053944578930204834) (lf 100066497658934) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877768) (lf 1080950779504492574) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 7674512142180183867400) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3162419) (lf 8781496953679609561138) (lf 11476787339)) (node (lf 133603213598867) (lf 900799095143514128) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125297862) (lf 116554675683374) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167116) (lf 8707908112678497615880) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46731190542357) (lf 3195235) (lf 9445804952201567518828) (lf 46731190542357)) (node (lf 33539064487979) (lf 810734797835190300) (lf 33539064487979) (lf 33539064487979)) (node (lf 729111) (lf 1004406080123928584) (lf 729111) (lf 729111)) (node (lf 141303419117745) (lf 8707709960891962720276) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6509813789) (lf 918841536568459288) (lf 6509813789) (lf 6509813789)) (node (lf 4228309023) (lf 1135007169977434140) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1044951123436044330) (lf 8389369933) (lf 8389369933)) (node (lf 8523849851) (lf 8560226089090658467876) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1351813) (lf 141304291885296) (lf 8707908131370195288106) (lf 1351813)) (node (lf 11611234469) (lf 1135019269370642508) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 954873077803057192) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257865) (lf 6567788562548890320904) (lf 15638257865) (lf 15638257865))) (node (node (lf 112161729937540) (lf 3244349) (lf 8707718990081450033212) (lf 112161729937540)) (node (lf 64324987297813) (lf 83565568294936) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 9298113875234985246772) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 6936741461720796839950) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 3244399) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276699) (lf 109955994943516) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826967) (lf 1071979316391034894) (lf 1826967) (lf 1826967)) (node (lf 68727329169461) (lf 6567788577942053109796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 352291) (lf 100066497314844) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 927853678659469340) (lf 140200551866527) (lf 140200551866527)) (node (lf 843877) (lf 129756533489772) (lf 843877) (lf 843877)) (node (lf 70926889558125) (lf 801737501835673638) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11208417415) (lf 3293461) (lf 1062952877964492860) (lf 11208417415)) (node (lf 61026049810471) (lf 1144052856904466556) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 94564442816556) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 936845488643768328) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955783) (lf 3490121) (lf 9003056046445689634876) (lf 113810124955783)) (node (lf 12148056213) (lf 711652310450946072) (lf 12148056213) (lf 12148056213)) (node (lf 114912858284177) (lf 954865382027067450) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946257) (lf 792723704303091732) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677893641) (lf 3187075) (lf 1677893641) (lf 1677893641)) (node (lf 8389107771) (lf 94564442800156) (lf 8389107771) (lf 8389107771)) (node (lf 1777817) (lf 122607359000612) (lf 1777817) (lf 1777817)) (node (lf 139104664461525) (lf 846773497975242788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125905692565637) (lf 138549404860444) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 138546787385372) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1004407183125233724) (lf 1990851) (lf 1990851)) (node (lf 141304224719037) (lf 7674692302657953431590) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457101795695841518534718) (lf 846773498377895978) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 109964249595950) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13490512007) (lf 6863008537417445982238) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 1062972121565462608) (lf 15906676901) (lf 15906676901))) (node (node (lf 684626317392527492) (lf 3244331) (lf 1062977067220303976) (lf 684626317392527492)) (node (lf 32439284441139) (lf 1143993478645252112) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028331806735) (lf 100062001020974) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 7674701293364533772296) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14027202705) (lf 3424599) (lf 9445795923012080205892) (lf 14027202705)) (node (lf 12282290327) (lf 9297996766251510611992) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400632852) (lf 1144030862041153620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 1044931880506163220) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86441664369572064459407374) (lf 89619861667856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100905971885) (lf 954862082686615580) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056395) (lf 1004407181648838694) (lf 2056395) (lf 2056395)) (node (lf 2023657) (lf 8707709969688055742500) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1089541) (lf 70927023743073) (lf 8707709972986590625834) (lf 1089541)) (node (lf 1417261) (lf 918841538850160698) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 94564442800168) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 792723703497785352) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611021451) (lf 3522869) (lf 7674701316454277955634) (lf 11611021451)) (node (lf 8929061900174174208146) (lf 7600869285471334072336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092016033906830) (lf 1135039055815114798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298226494919463764140) (lf 9003074032256896827400) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371454885892) (lf 3178857) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94902964506261946789871642) (lf 918821190502694940) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974871) (lf 1044957718224109576) (lf 974871) (lf 974871)) (node (lf 9445818464107209818288) (lf 9002866873271107174420) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6509813777) (lf 1080971123154092056) (lf 6509813777) (lf 6509813777)) (node (lf 8523341855) (lf 927843783054671900) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1098994318964588586) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 8781695104366632828964) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 846774598292176946) (lf 13221798021)) (node (lf 103915728511141) (lf 116561319559252) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262138234951729288) (lf 1080976068271767592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 8781397851398063046664) (lf 16175145161) (lf 16175145161))) (node (node (lf 43432789811215) (lf 3440961) (lf 8560172059089269456956) (lf 43432789811215)) (node (lf 11363716799950764670996) (lf 819738698689249304) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 62128917192777) (lf 837769592691966006) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 1153018271160598542) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691241495) (lf 3375473) (lf 3691241495) (lf 3691241495)) (node (lf 102816351084699) (lf 6442778652) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 1004392886789505044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676543674628493180980) (lf 8707610890496253411364) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1400995) (lf 109962102112284) (lf 1400995) (lf 1400995)) (node (lf 1144019321196298398) (lf 1135019264605519900) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892581) (lf 134154580000884) (lf 1892581) (lf 1892581)) (node (lf 68727329235005) (lf 936845490657034278) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 936853187909517374) (lf 22541666230281)) (node (lf 34637770711055) (lf 7822104113566684741648) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432139) (lf 819749696624312364) (lf 14027432139) (lf 14027432139)) (node (lf 1941613) (lf 1098975075229401096) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764490) (lf 3359055) (lf 9445795918614033694780) (lf 927828394321764490)) (node (lf 134702859460773) (lf 918817891967893528) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178579089) (lf 1144016568389992506) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084186217) (lf 8560027921910960783380) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14563877013) (lf 3441021) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860077) (lf 98959536537628) (lf 68723570860077) (lf 68723570860077)) (node (lf 679963) (lf 1004406082002976804) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 1044931881579905060) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682161262724) (lf 86867861331998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115941660810297348) (lf 1144052852273938460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1044957721713770556) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 9002857875967457067046) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1335429) (lf 141304358887615) (lf 1044931881982558250) (lf 1335429)) (node (lf 32438747504683) (lf 131954482479150) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 9371783745845017919518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 1099008065611399276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900803498022609028) (lf 3457325) (lf 1071986465498316908) (lf 900803498022609028)) (node (lf 92487031319405306755432466) (lf 900799095143464976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929432590) (lf 102261024309294) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 7674728314962298044424) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 3375457) (lf 9445777915210640457808) (lf 3422724115)) (node (lf 12282405017) (lf 927825092565123096) (lf 12282405017) (lf 12282405017)) (node (lf 134704470204565) (lf 1144052852273938528) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 6936777493816350752788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999886538786652302) (lf 89620398440472) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138551150198956) (lf 1144013269854748700) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810525) (lf 116010289283114) (lf 1810525) (lf 1810525)) (node (lf 2007273) (lf 7674701308757696561188) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483200005) (lf 8658067569) (lf 8707718980185845383210) (lf 2483200005)) (node (lf 59927477723173) (lf 1135009371618508858) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035269) (lf 6442827816) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454227497) (lf 7231862342004387381256) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13758505093) (lf 3473719) (lf 9445588747533616136242) (lf 13758505093)) (node (lf 33538661834773) (lf 7527172381168909221904) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434573) (lf 819754094670823476) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 6272631653468280750094) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190661) (lf 3342697) (lf 99516071190661) (lf 99516071190661)) (node (lf 105016045559987) (lf 1080950779503951900) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777863) (lf 950352989393338382) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 8707800032884510294036) (lf 7852679219) (lf 7852679219))) (node (node (lf 237585) (lf 107212987154460) (lf 237585) (lf 237585)) (node (lf 69823216705583) (lf 1135009369000722460) (lf 69823216705583) (lf 69823216705583)) (node (lf 778319) (lf 122608164405308) (lf 778319) (lf 778319)) (node (lf 17114816755) (lf 9003074047650059616292) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 1044932981896839218) (lf 2617368583)) (node (lf 130304812916909) (lf 131954482479200) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302231115) (lf 116554675683368) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 7231889363602151653384) (lf 7315742763) (lf 7315742763))) (node (node (lf 81605370723245044590043146) (lf 3547567) (lf 9445615774628938547260) (lf 81605370723245044590043146)) (node (lf 16443154611) (lf 927825091356753944) (lf 16443154611) (lf 16443154611)) (node (lf 101553901283135817486237712) (lf 927841585239539766) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788374758) (lf 7674692289463813898254) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12282175639) (lf 3482023) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 94561087356956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288969) (lf 950362885400789012) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 792727003911766052) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29140078338053) (lf 113260637044764) (lf 29140078338053) (lf 29140078338053)) (node (lf 516157) (lf 1080977167783411740) (lf 516157) (lf 516157)) (node (lf 1876131) (lf 950362887414054962) (lf 1876131) (lf 1876131)) (node (lf 114852675792886373586534460) (lf 1098975077242667046) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 1098982774495150142) (lf 79790579942186610048679940)) (node (lf 11142112669538808283150) (lf 774698303697944592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510062301381) (lf 9298059827641410191404) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 8560090965708674318344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973577) (lf 3490127) (lf 7674728344649111994430) (lf 1140973577)) (node (lf 1499191) (lf 774702705234247704) (lf 1499191) (lf 1499191)) (node (lf 1080978823360118928) (lf 954875277631717452) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 111225898279995991999184976) (lf 792724803814735892) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3959660571) (lf 3383707) (lf 3959660571) (lf 3959660571)) (node (lf 8389107765) (lf 112155286683676) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 1062965521542905892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089207) (lf 1153018272636993572) (lf 2089207) (lf 2089207))) (node (node (lf 56628540203047) (lf 98966985670696) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 927828389891735582) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1098994320172548156) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131228) (lf 9445588740936546369574) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335431) (lf 9445881521099734106302) (lf 1153018273039646762) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 139651063988270) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 918821191845249054) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1153055659186454644) (lf 7449927719) (lf 7449927719))) (node (node (lf 1269899) (lf 3440943) (lf 1153055656837644404) (lf 1269899)) (node (lf 133603213615283) (lf 1134986279256391696) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858267791) (lf 109957605818414) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590605) (lf 8707800026287440527368) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 3490145) (lf 9445831958406169002064) (lf 12013723795)) (node (lf 12215287960) (lf 1143997876692320280) (lf 12215287960) (lf 12215287960)) (node (lf 9002984002601856041108) (lf 950352988990685192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 9445534687845413175316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140077751713934) (lf 819744752580083736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 927841584031383580) (lf 4228341807) (lf 4228341807)) (node (lf 6510321693) (lf 950363986388828202) (lf 6510321693) (lf 6510321693)) (node (lf 2105561) (lf 9445588739837034741796) (lf 2105561) (lf 2105561)))) (node (node (node (lf 10000343173) (lf 17249067261) (lf 8560226092389193351210) (lf 10000343173)) (node (lf 103915728511147) (lf 954873085252239432) (lf 103915728511147) (lf 103915728511147)) (node (lf 128106595131529) (lf 837768490630152232) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960348811304) (lf 8781388844198808289288) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112159850840196) (lf 3440955) (lf 9003074055346641010738) (lf 112159850840196)) (node (lf 64324987412501) (lf 1134986279256850448) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192783) (lf 7822338320538517733428) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 9445471634152094990350) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 810731505810817156) (lf 3309933) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 3087335452) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023635) (lf 950363984509779982) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699))) (node (node (lf 794649) (lf 10939121692) (lf 794649) (lf 794649)) (node (lf 69823216672799) (lf 109957605818396) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 116012436815952) (lf 2089183) (lf 2089183)) (node (lf 16846250171) (lf 792727004045983782) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355786375) (lf 3293455) (lf 855787295105073212) (lf 13355786375)) (node (lf 15906349229) (lf 139648916504672) (lf 15906349229) (lf 15906349229)) (node (lf 15772278987) (lf 1135039055815114792) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 9445498652451324379144) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 3293509) (lf 9002947960054632546364) (lf 87420906365063)) (node (lf 134702322573461) (lf 1134990677302804504) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858317001) (lf 1144014369366736950) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144045712696983758) (lf 9002857862773317533710) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282224791) (lf 3277173) (lf 12282224791) (lf 12282224791)) (node (lf 1548349) (lf 900814488306286620) (lf 1548349) (lf 1548349)) (node (lf 1777877) (lf 1062972117538930708) (lf 1777877) (lf 1777877)) (node (lf 16980549813) (lf 8560054952304818077732) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414891845003001860) (lf 10939531292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175930450886716) (lf 1080980466318344220) (lf 175930450886716) (lf 175930450886716)) (node (lf 1892515) (lf 1099000916571226162) (lf 1892515) (lf 1892515)) (node (lf 139105067245757) (lf 8560090982201348735014) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 79791760605869320014209030) (lf 3211559) (lf 1062957276011003972) (lf 79791760605869320014209030)) (node (lf 132503030833297) (lf 837748699420655632) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906513101) (lf 1080958476085887020) (lf 15906513101) (lf 15906513101)) (node (lf 110016824881924623630630956) (lf 7231970428395444469768) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956873) (lf 3342673) (lf 9445777905315035807806) (lf 9731956873)) (node (lf 11437512784544503578662) (lf 900803493190025240) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745107) (lf 954876377143345230) (lf 1745107) (lf 1745107)) (node (lf 13577380161132188991568) (lf 8707610881700160389140) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12550660251) (lf 3506559) (lf 12550660251) (lf 12550660251)) (node (lf 33538661785629) (lf 131948911902748) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056413) (lf 1099000915631702052) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 8560090981101837107236) (lf 16577880247) (lf 16577880247))) (node (node (lf 126456052375714) (lf 13087014952) (lf 126456052375714) (lf 126456052375714)) (node (lf 8412634141899923931268) (lf 819741997224280094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1044957721847988286) (lf 7852564517) (lf 7852564517)) (node (lf 9335178535360133824700) (lf 8707908129171172032550) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186634616894) (lf 9445804913718660546598) (lf 90117)) (node (lf 57727112241189) (lf 1135001675037114412) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912811079) (lf 6862999530218191224862) (lf 6912811079) (lf 6912811079)) (node (lf 15638241445) (lf 1153037515835310142) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 3457321) (lf 1071971072335528016) (lf 84122371432581)) (node (lf 16107577488) (lf 79171279880208) (lf 16107577488) (lf 16107577488)) (node (lf 8707854109071898132676) (lf 954862082686615598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 9002857859474782650376) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114910844559503) (lf 3490133) (lf 8707908145663846449220) (lf 114910844559503)) (node (lf 12282388631) (lf 819738701508034584) (lf 12282388631) (lf 12282388631)) (node (lf 64327135043605) (lf 9372026966613175435342) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 846773496901500948) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10478164998020038606868) (lf 89619861569552) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 103916399665325) (lf 900818886352863260) (lf 103916399665325) (lf 103916399665325)) (node (lf 1728715) (lf 122607359016998) (lf 1728715) (lf 1728715)) (node (lf 2023669) (lf 7231970443788607258660) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335443) (lf 2105473) (lf 7231970447087142141994) (lf 1335443)) (node (lf 1053936882281627786) (lf 107214598307894) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614661) (lf 1134993975838244894) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 8559955857719852957704) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3375413) (lf 9002857882564526833714) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 79171280027664) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191291231262545068174) (lf 131948912312366) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 8781695088973470040072) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801155093) (lf 3228003) (lf 9445831973799331790956) (lf 46732801155093)) (node (lf 33539064487963) (lf 819741997224149020) (lf 33539064487963) (lf 33539064487963)) (node (lf 680007) (lf 1004407179635572744) (lf 680007) (lf 680007)) (node (lf 9445818464107210014928) (lf 9002857866071852417044) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 253977) (lf 954870333587488792) (lf 253977) (lf 253977)) (node (lf 8523341879) (lf 1144014369366392860) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 1062965521945559082) (lf 6241755165) (lf 6241755165)) (node (lf 8389615675) (lf 8707800041680603316260) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1613957) (lf 3162371) (lf 9445777894319919530026) (lf 1613957)) (node (lf 130303739125925) (lf 1144026468625399884) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 109957605818408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145189) (lf 6936723444023752441864) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 3350935) (lf 9002866895261339729980) (lf 1171471)) (node (lf 11363464594523139899412) (lf 774702701744455704) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 62128917192781) (lf 1080962874132398132) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 8707628892800135020558) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087250813060) (lf 3285391) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138001528610995) (lf 112155286634524) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023623) (lf 1099000914155307022) (lf 2023623) (lf 2023623)) (node (lf 64328208916533) (lf 6936723459416915230756) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 417827) (lf 107214597963804) (lf 417827) (lf 417827)) (node (lf 140200551833759) (lf 954875276826345500) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 129757338796140) (lf 876647) (lf 876647)) (node (lf 70926889558077) (lf 846773498109460518) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 1071960077219250236) (lf 13356032135)) (node (lf 34637770743823) (lf 684626310076760080) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 1135001672419229740) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 1044931879700856840) (lf 16846250155) (lf 16846250155))) (node (node (lf 711647915559436422) (lf 3375437) (lf 9445777904215524180028) (lf 711647915559436422)) (node (lf 16443154597) (lf 9297870665461944008728) (lf 16443154597) (lf 16443154597)) (node (lf 132505178595473) (lf 9298113878533520130106) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926084202601) (lf 6567779561946705330196) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893333) (lf 3219847) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 1080958476085461020) (lf 33539064504349) (lf 33539064504349)) (node (lf 761931) (lf 950357388916310052) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 855780697230000164) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810742502000967812) (lf 138551552344092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 139646433230876) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 950367286131720252) (lf 1990819) (lf 1990819)) (node (lf 141304224653533) (lf 8560136018197622521894) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1106053) (lf 141304358985975) (lf 855780697632653354) (lf 1106053)) (node (lf 1333122667058085924) (lf 112163272884270) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15503843527) (lf 819742000042917918) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 1062977070374420584) (lf 16443547845) (lf 16443547845))) (node (node (lf 900799099506311300) (lf 3309867) (lf 1071984266475061352) (lf 900799099506311300)) (node (lf 63225610018867) (lf 6641539514444890226704) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644900102929465414) (lf 1135007169977434158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 8560145008904202862600) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559497) (lf 3359067) (lf 8707908152260916215888) (lf 114910844559497)) (node (lf 16577388711) (lf 7822320290746845429784) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726246480931749908) (lf 9372081013107238862932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363505) (lf 1062946279015677972) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87421577519247) (lf 878304191582781456) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916332548268) (lf 98962489376796) (lf 103916332548268) (lf 103916332548268)) (node (lf 1663131) (lf 1044957720237375526) (lf 1663131) (lf 1663131)) (node (lf 17248985321) (lf 8781496945983028166692) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1409359877) (lf 8658083953) (lf 8781496949281563050026) (lf 1409359877)) (node (lf 33538124898341) (lf 102261024309283) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 1144008871808172072) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 6567779555349635563528) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758505099) (lf 3359031) (lf 8560145031993947045938) (lf 13758505099)) (node (lf 8929061901273685835922) (lf 810727104206766096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712209) (lf 1144046255204073518) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 9445795890026731372552) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516071190675) (lf 3211625) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550665770) (lf 927828389891653660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038938879508502) (lf 1062972116733624328) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464106941382832) (lf 9445588731040941719572) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 794655) (lf 1135014318682636312) (lf 794655) (lf 794655)) (node (lf 34638576148527) (lf 954865381221548060) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 1153037514493132842) (lf 16980353229) (lf 16980353229)) (node (lf 16980599027) (lf 9003056033251550101540) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1105927) (lf 3350935) (lf 855781797546934322) (lf 1105927)) (node (lf 11879686309) (lf 131948912312355) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769480) (lf 113256140750888) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 9445480638052814864392) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43433863553039) (lf 3473729) (lf 8707746011679214305340) (lf 43433863553039)) (node (lf 12685058227) (lf 837753097467166744) (lf 12685058227) (lf 12685058227)) (node (lf 53331750363153) (lf 9371783759039157452854) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 6936777490517815869454) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893331) (lf 3408241) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 131948911853596) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 950352989795991572) (lf 6510288981) (lf 6510288981)) (node (lf 16980549875) (lf 8781397866791225835556) (lf 16980549875) (lf 16980549875))) (node (node (lf 1466531) (lf 109964249595932) (lf 1466531) (lf 1466531)) (node (lf 139650796044446) (lf 1144026463994478620) (lf 139650796044446) (lf 139650796044446)) (node (lf 1925349) (lf 134155385307252) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419772) (lf 1044931881714122790) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 40133852274697) (lf 3178789) (lf 1044939578966605886) (lf 40133852274697)) (node (lf 61027123585063) (lf 684626314640162832) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871749) (lf 9297978762848117375020) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 1153018270757945352) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927828394321764486) (lf 3408207) (lf 9003083068043453907004) (lf 927828394321764486)) (node (lf 134702859460757) (lf 954846689523728408) (lf 134702859460757) (lf 134702859460757)) (node (lf 132505178546321) (lf 1135017065582428232) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 8707601874500905631764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877001) (lf 3506557) (lf 14563877001) (lf 14563877001)) (node (lf 68723570860061) (lf 100059182383132) (lf 68723570860061) (lf 68723570860061)) (node (lf 1007691) (lf 950363985986175012) (lf 1007691) (lf 1007691)) (node (lf 8523800631) (lf 1062946280089419812) (lf 8523800631) (lf 8523800631))) (node (node (lf 8412526040113556504708) (lf 89620801650718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 86864505929758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1062965523153518652) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 9445579733737291612198) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1597573) (lf 140204578889967) (lf 1062946280492073002) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 138549404860462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 7600959365160463040542) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1099008066416705644) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3506477) (lf 1099008063262589036) (lf 1138699)) (node (lf 102816619602099) (lf 927820693310341136) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644899552838074382) (lf 1080966172666970158) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 8707745983091911983112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 3408225) (lf 9003074071839315427408) (lf 10134659219)) (node (lf 1499317) (lf 954846690329395224) (lf 1499317) (lf 1499317)) (node (lf 9003002018649834406084) (lf 9372081028500401651824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 7010564470111323176980) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 999903581552459926) (lf 107212584484888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138551150149804) (lf 837769590141796380) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321749) (lf 122607359049770) (lf 6510321749) (lf 6510321749)) (node (lf 2007257) (lf 8560145024297365651492) (lf 2007257) (lf 2007257)))) (node (node (node (lf 4630683653) (lf 8658067553) (lf 9445588743135569625130) (lf 4630683653)) (node (lf 1351112876580225060) (lf 1144021520219095098) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 114912455598217) (lf 131948911902760) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 7674584199774221926408) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13758734481) (lf 3522871) (lf 8707746006181656166450) (lf 13758734481)) (node (lf 64325524299827) (lf 7822320286348798918672) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412361) (lf 837768493180338228) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 6936714440123032567822) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235077) (lf 3178861) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559979) (lf 1134993975837704220) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023641) (lf 1004396184921784334) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 9445669795834234535956) (lf 16577896691) (lf 16577896691))) (node (node (lf 6509797393) (lf 10939072540) (lf 6509797393) (lf 6509797393)) (node (lf 69823216705567) (lf 1144016568389681180) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 116011228856382) (lf 1040479) (lf 1040479)) (node (lf 17114816747) (lf 9445795905419894161444) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 1062947380406353970) (lf 9597689991)) (node (lf 15906250925) (lf 138549404860512) (lf 15906250925) (lf 15906250925)) (node (lf 13893214411) (lf 131948912312360) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 7674611221371986198536) (lf 7449960491) (lf 7449960491))) (node (node (lf 81605370723245044590043142) (lf 3178821) (lf 8560226102284798001212) (lf 81605370723245044590043142)) (node (lf 134702859460787) (lf 954846689523630104) (lf 134702859460787) (lf 134702859460787)) (node (lf 101553901350691461298487312) (lf 954863183003811894) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1080995317913796814) (lf 8560136005003482988558) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671546515) (lf 3506545) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 810742494416699420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 1004406080929234964) (lf 6510288921) (lf 6510288921)) (node (lf 139104664576181) (lf 6936741473815424745508) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 55528894341157) (lf 113262784528412) (lf 55528894341157) (lf 55528894341157)) (node (lf 8657559613) (lf 1135020364117164060) (lf 8657559613) (lf 8657559613)) (node (lf 1925351) (lf 1004406082942500914) (lf 1925351) (lf 1925351)) (node (lf 141304224768245) (lf 1153018272771211302) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 1153025970023694398) (lf 79791760533807327459983364)) (node (lf 11142328850567594852390) (lf 79167924437008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323589) (lf 927836087681400876) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 8707664918298619166728) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 3539279) (lf 8560172060188781084734) (lf 44531361898505)) (node (lf 34638307680295) (lf 9297933715856727310360) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360086160) (lf 1135019264605683788) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577380161132323242088) (lf 6936723450620822208532) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3959676955) (lf 3408255) (lf 3959676955) (lf 3959676955)) (node (lf 4094009373) (lf 113254932529180) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 1062972118612672548) (lf 1827037) (lf 1827037)) (node (lf 2023655) (lf 6936777502612443775012) (lf 2023655) (lf 2023655))) (node (node (lf 88859811084653856798556166) (lf 100066497314856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 86867861372958) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1099000917242314812) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345131196) (lf 9445615762534310641702) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597575) (lf 9445881521099733975230) (lf 6936777505910978658346) (lf 1597575)) (node (lf 102815948431499) (lf 98966986031156) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 927828391100006430) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118569510) (lf 1153055659991761012) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1400971) (lf 3457327) (lf 7010609522600271380530) (lf 1400971)) (node (lf 133602810945683) (lf 1143993478645350416) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405666967695) (lf 112156629106734) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 8781587002582412951560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013756563) (lf 3514795) (lf 9003074085033454960744) (lf 12013756563)) (node (lf 1531963) (lf 86864103194652) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 116010289004552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314385) (lf 7231970434992514236436) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080612377) (lf 878301993096364056) (lf 2080612377) (lf 2080612377)) (node (lf 4228341791) (lf 954863182198259740) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1004407181917274154) (lf 6241820749) (lf 6241820749)) (node (lf 1908953) (lf 7674728330355460833316) (lf 1908953) (lf 1908953)))) (node (node (node (lf 11074084997) (lf 141304359002353) (lf 8707800044979138199594) (lf 11074084997)) (node (lf 11879686315) (lf 1135017070347386952) (lf 11879686315) (lf 11879686315)) (node (lf 128107668971721) (lf 98962489376808) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960214593576) (lf 9002749773083725561864) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 918828891648376964) (lf 3473723) (lf 9445831941913494585394) (lf 918828891648376964)) (node (lf 33538661720085) (lf 1143993478645809168) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412305) (lf 918833286473154612) (lf 53331750412305) (lf 53331750412305)) (node (lf 110620845065368920025317422) (lf 792724803412082702) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954846693886673028) (lf 3342701) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001394393267) (lf 98959536488476) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728663) (lf 1004407180038225934) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 9445831925420820168724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 794641) (lf 13086605340) (lf 794641) (lf 794641)) (node (lf 69823216607263) (lf 1080973869248479260) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826975) (lf 122609506582608) (lf 1826975) (lf 1826975)) (node (lf 9372081034555501134010) (lf 6936741474914936373286) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 10134610055) (lf 3326223) (lf 882808892869345340) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 139651063988320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 1144046255204073512) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 846773496096194568) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431687) (lf 3342661) (lf 9445669817824467091516) (lf 113809185431687)) (node (lf 12685058213) (lf 1143997876691763224) (lf 12685058213) (lf 12685058213)) (node (lf 132505178595533) (lf 900822186498523194) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 9445579720543152078862) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 3309941) (lf 12282159239) (lf 12282159239)) (node (lf 4094124085) (lf 918828887084204060) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 1004393987374891044) (lf 14564368537) (lf 14564368537)) (node (lf 16443547861) (lf 8781415881189735350308) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274414894044026257412) (lf 13087014940) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 1135023662652096540) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1153037515030003762) (lf 1990891) (lf 1990891)) (node (lf 139105067180221) (lf 9445534697741017825318) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 79791760605869320014209028) (lf 3227943) (lf 1098986073030033476) (lf 79791760605869320014209028)) (node (lf 11879678096) (lf 900799095143366672) (lf 11879678096) (lf 11879678096)) (node (lf 130306960629957) (lf 1135001672419639340) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 7674692286165279014920) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11879456911) (lf 3375445) (lf 9445804926912800079934) (lf 11879456911)) (node (lf 11437512784544503578646) (lf 83569326538776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 1080977167783559246) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 9445480644649884631060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550627475) (lf 3539327) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 138546786975772) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810587) (lf 1153037514090479652) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 8707664933691781955620) (lf 17114783975) (lf 17114783975))) (node (node (lf 126455045701766) (lf 139651063988264) (lf 126455045701766) (lf 126455045701766)) (node (lf 8412670170696942895236) (lf 837756396002197534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1062972120357503038) (lf 6778560549) (lf 6778560549)) (node (lf 9445872510601273245884) (lf 8781695105466144456742) (lf 9445872510601273245884) (lf 9445872510601273245884)))))) (node (node (node (node (node (lf 548869) (lf 115457138711704186097745982) (lf 9445831935316424818726) (lf 548869)) (node (lf 57727112241161) (lf 1135014320024813612) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 810734800788160542) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 1153044112905076798) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 3162411) (lf 1098992670099800144) (lf 110511187370117)) (node (lf 131953275011216) (lf 1080943082922541072) (lf 131953275011216) (lf 131953275011216)) (node (lf 1695823) (lf 98962489376814) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 9445579717244617195528) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11879456905) (lf 3539285) (lf 8781713136357328388164) (lf 11879456905)) (node (lf 16577388723) (lf 7822257240352062128152) (lf 16577388723) (lf 16577388723)) (node (lf 102762974726248130400632900) (lf 1080980466318442580) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 855780696156258324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 107212047613968) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 918833285130780700) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056403) (lf 950362886608748582) (lf 2056403) (lf 2056403)) (node (lf 17249001705) (lf 7674692301558441803812) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597587) (lf 70927023841377) (lf 7674692304856976687146) (lf 1597587)) (node (lf 8633913990596238000266) (lf 1135014320695902262) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 1144001175227203614) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 8707529810309797806088) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 3391797) (lf 9445579740334361378866) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 1134986279256440848) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092566125297806) (lf 138546787385390) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 9003056017858387312648) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801187861) (lf 3309923) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232307) (lf 837756396002066460) (lf 67624059232307) (lf 67624059232307)) (node (lf 974919) (lf 950373879711924232) (lf 974919) (lf 974919)) (node (lf 9445818464107210014896) (lf 9445579723841686962196) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6509813785) (lf 89620398997528) (lf 6509813785) (lf 6509813785)) (node (lf 4228243487) (lf 900822184887795740) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1071972721200316458) (lf 8389369885) (lf 8389369885)) (node (lf 8523833403) (lf 9445669804630327558180) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 8781713122063677227050) (lf 11074183301)) (node (lf 12684992683) (lf 113262784675918) (lf 12684992683) (lf 12684992683)) (node (lf 7969930299079227113608) (lf 1135017065582231592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 7010510420318724866056) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43431850270727) (lf 3375425) (lf 9445588753031174275132) (lf 43431850270727)) (node (lf 11363716799950764785684) (lf 83565970948120) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750395921) (lf 1135006070466150452) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 846773496498847758) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 113254932480028) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 1153044109683851278) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798452) (lf 7010510435711887654948) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1351843) (lf 102265520603164) (lf 1351843) (lf 1351843)) (node (lf 105015844192414) (lf 112156629106716) (lf 105015844192414) (lf 105015844192414)) (node (lf 942187) (lf 130856045117550) (lf 942187) (lf 942187)) (node (lf 70926889492541) (lf 855780697364217894) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 1098981674983522364) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 5829855753602429288464) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249052440094493458500) (lf 810742497369554988) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15772246187) (lf 1062946278210371592) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600770206283894702214) (lf 3391821) (lf 8781713131959281877052) (lf 7600770206283894702214)) (node (lf 16443154581) (lf 83565971046424) (lf 16443154581) (lf 16443154581)) (node (lf 132505178579145) (lf 1080966172667281466) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 6936714443421567451156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893321) (lf 3391869) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 1135001672419213340) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007709) (lf 1004400584444756004) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 882802294994272292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1026919682631049378) (lf 139648916504604) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 1135039055815114780) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 950373883201585212) (lf 1597603) (lf 1597603)) (node (lf 141304224653501) (lf 8707709970787567370278) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138821) (lf 141304358985967) (lf 882802295396925482) (lf 1138821)) (node (lf 1333122667058085896) (lf 10939531310) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 13893165191) (lf 9371765731446508404766) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 1153049062116687976) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803497552822404) (lf 3326251) (lf 1099005864239333480) (lf 900803497552822404)) (node (lf 92484965266054652776169490) (lf 711647912404434960) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100948774286038799349235726) (lf 1144014369366392878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 8707718961494147710984) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936845489248256136) (lf 3490139) (lf 8781695128555888640080) (lf 936845489248256136)) (node (lf 105015642841255) (lf 900803494800850968) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 1135039055815114848) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507191877809) (lf 1098975076034707476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 105014032031887) (lf 89619862126608) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135011022429913260) (lf 1080962874132037660) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056347) (lf 1153037514224697382) (lf 2056347) (lf 2056347)) (node (lf 2105589) (lf 9002857874867945439268) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483101701) (lf 8658083937) (lf 9445579735936314867754) (lf 2483101701)) (node (lf 59926403964965) (lf 102265520914490) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 109955994992680) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 6936714436824497684488) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758734475) (lf 3408183) (lf 8707718984583891894322) (lf 13758734475)) (node (lf 1482805) (lf 819734303461523472) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 1144052852273938478) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 9445804897225986129928) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 3228009) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550665754) (lf 954849988058529820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777875) (lf 1153037512211431432) (lf 1777875) (lf 1777875)) (node (lf 9445818463007429755056) (lf 8707745989688981749780) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 237593) (lf 1144021517937393688) (lf 237593) (lf 237593)) (node (lf 34638576148511) (lf 102261024309276) (lf 34638576148511) (lf 34638576148511)) (node (lf 138553297895628) (lf 103365904851004) (lf 138553297895628) (lf 138553297895628)) (node (lf 16980599019) (lf 9445777891021384646692) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 882803395311206450) (lf 1006706695)) (node (lf 130304007577765) (lf 131952334995552) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 1080977167783411752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 792727002032717832) (lf 1925227) (lf 1925227))) (node (node (lf 43433863667727) (lf 3506497) (lf 8781532987974186729532) (lf 43433863667727)) (node (lf 12148170917) (lf 900803493189877784) (lf 12148170917) (lf 12148170917)) (node (lf 62127843385361) (lf 900819987475267638) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 7010609502809062080526) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671562903) (lf 3441009) (lf 10671562903) (lf 10671562903)) (node (lf 7010609527555859234970) (lf 138546786926620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385289) (lf 116010289102868) (lf 5973385289) (lf 5973385289)) (node (lf 16443662549) (lf 9002758795676143108132) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351717) (lf 112161125400604) (lf 1351717) (lf 1351717)) (node (lf 139650796011678) (lf 954876376337989660) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990885) (lf 140751649767552) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658288700) (lf 1062946280223637542) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926016521) (lf 3195173) (lf 1062953977476120638) (lf 40134926016521)) (node (lf 61026049777679) (lf 711647907975233552) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980293) (lf 837764095133827116) (lf 13758980293) (lf 13758980293)) (node (lf 68727060930661) (lf 6936777487219280986120) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927828394254614662) (lf 3440975) (lf 9445804925813288452156) (lf 927828394254614662)) (node (lf 134702322458773) (lf 83569326489624) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080978823360118984) (lf 1144024264971386952) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084186193) (lf 9002749779680795328532) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 972861642219094152) (lf 3539325) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 102258474074140) (lf 4094074925) (lf 4094074925)) (node (lf 614427) (lf 1004407181514620964) (lf 614427) (lf 614427)) (node (lf 7986798647) (lf 1071953479344177188) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368103) (lf 107212987695134) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 819741997224230942) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1062972120223285308) (lf 7852597349) (lf 7852597349)) (node (lf 139104664395965) (lf 8560145025396877279270) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1138823) (lf 140204578824383) (lf 1071953479746830378) (lf 1138823)) (node (lf 90068884532267570048622626) (lf 138551552344110) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874309) (lf 900806793335734302) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1153052360651571310) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3359023) (lf 1153051258791133292) (lf 2885804043)) (node (lf 100617462112403) (lf 954842291477217296) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967755) (lf 1144016568389681198) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 9002893888271801679880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094675) (lf 3440993) (lf 9445795929609149972560) (lf 10403094675)) (node (lf 1499289) (lf 1080947480969609240) (lf 1499289) (lf 1499289)) (node (lf 8117540287063797563540) (lf 1004392885984198664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 8707664924895688933396) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999903581552459918) (lf 107212584632344) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 900819985864507420) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 950357389318963242) (lf 6510321741) (lf 6510321741)) (node (lf 17248887001) (lf 8707718976887310499876) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 4630814725) (lf 8657969249) (lf 7674728333653995716650) (lf 4630814725)) (node (lf 1351139265865949226) (lf 918844288233209928) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 128107668906181) (lf 138546786975784) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040680) (lf 8560027915313891016712) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13758734469) (lf 3359035) (lf 8707800049377184710706) (lf 13758734469)) (node (lf 29140480991253) (lf 954842292282884112) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434569) (lf 9297996781644673400884) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438094895) (lf 8560027918612425900046) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136316053) (lf 3195245) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559963) (lf 1144001175226662940) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777815) (lf 122607358820366) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 8707908119275567382548) (lf 16443662515) (lf 16443662515))) (node (node (lf 794653) (lf 94568939094044) (lf 794653) (lf 794653)) (node (lf 34638307647519) (lf 918844280247222300) (lf 34638307647519) (lf 34638307647519)) (node (lf 778271) (lf 122608298623038) (lf 778271) (lf 778271)) (node (lf 17114816699) (lf 9445804912619148918820) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 1098976177425383474) (lf 10134560903)) (node (lf 12684992677) (lf 138551552344160) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 138546787385384) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8560054936911655288840) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 3195205) (lf 8707800054874742849596) (lf 87420906365067)) (node (lf 99517816152213) (lf 83569326391320) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298454544) (lf 1080963973644025910) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1144046262788374734) (lf 8707709957593427836942) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12282159251) (lf 3178869) (lf 12282159251) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 819749693805658140) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973286937) (lf 1004407180440879124) (lf 5973286937) (lf 5973286937)) (node (lf 16980549861) (lf 7010528450110397169700) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414894044227608610) (lf 116559171977244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1056831) (lf 1144027563506122780) (lf 1056831) (lf 1056831)) (node (lf 1990887) (lf 1004407182454145074) (lf 1990887) (lf 1990887)) (node (lf 141304224768237) (lf 6936777503711955402790) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 79791760605864921497911300) (lf 3326245) (lf 936856486444400708) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 810727101253779472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027432133) (lf 9298086849239174463532) (lf 14027432133) (lf 14027432133)) (node (lf 68726792233005) (lf 9002812823478508863496) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435957263) (lf 3211601) (lf 8560226103384309628990) (lf 5435957263)) (node (lf 65424633258023) (lf 819738698689396760) (lf 65424633258023) (lf 65424633258023)) (node (lf 1080978823225868432) (lf 1144026463994642508) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577380161132323242064) (lf 7010510426915794632724) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10671579283) (lf 3441023) (lf 10671579283) (lf 10671579283)) (node (lf 8389107757) (lf 116553870065692) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 1071979317867429924) (lf 1810643) (lf 1810643)) (node (lf 2023607) (lf 7010564478907416199204) (lf 2023607) (lf 2023607))) (node (node (lf 88859811120685952352403462) (lf 102265520603176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 774706003769131038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 1153037515701092412) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513900345000124) (lf 8560226090190170095654) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204363) (lf 9445881521099197104318) (lf 7674647268860702900266) (lf 1204363)) (node (lf 129205167038635) (lf 107214464090164) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 8855364983772758523934) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 6936615357632695353352) (lf 16040927463) (lf 16040927463))) (node (node (lf 1663115) (lf 3506479) (lf 7674692309255023198258) (lf 1663115)) (node (lf 102816619585683) (lf 774698307187736592) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 113256140750894) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 9002947931467330224136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 9445795942803289505896) (lf 7748434236364146507923)) (node (lf 34638710399027) (lf 774706000279355420) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 122607358771208) (lf 729159) (lf 729159)) (node (lf 141303419314353) (lf 7674692292762348781588) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080612369) (lf 837759151089598488) (lf 2080612369) (lf 2080612369)) (node (lf 8523341883) (lf 100062001020956) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 950367284923760682) (lf 8389369941) (lf 8389369941)) (node (lf 1153056760913527000) (lf 8560172045895129923620) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 13221568645) (lf 17249067249) (lf 8781587021274110623786) (lf 13221568645)) (node (lf 130304007577771) (lf 927853686511222860) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013001) (lf 100062001020968) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175145191) (lf 9445471630853560107016) (lf 16175145191) (lf 16175145191))) (node (node (lf 112161729937546) (lf 3506491) (lf 7674701321951836094524) (lf 112161729937546)) (node (lf 64325524299813) (lf 9298239956233342550032) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843434513) (lf 927840485727911988) (lf 62127843434513) (lf 62127843434513)) (node (lf 110621361578709332567638062) (lf 6936723447322287325198) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087250813074) (lf 3162479) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103916399583387) (lf 100059182333980) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827015) (lf 1004417075643023374) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 6272640672762163413028) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 98966985670684) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 1135017065582231580) (lf 105015911309471) (lf 105015911309471)) (node (lf 8657838161) (lf 127557510234216) (lf 8657838161) (lf 8657838161)) (node (lf 2072701) (lf 7010528451209908797478) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3227925) (lf 936852088397889596) (lf 11208351879)) (node (lf 34637770743847) (lf 1144046259834699888) (lf 34637770743847) (lf 34637770743847)) (node (lf 8634004080183119200394) (lf 1144052852273938472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 855780695350951944) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 3408201) (lf 8707908141265799938108) (lf 113810124972175)) (node (lf 12685058197) (lf 711652306692849688) (lf 12685058197) (lf 12685058197)) (node (lf 114912858316945) (lf 9298059835337991585850) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 9445795893325266255886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124077) (lf 927836086473162780) (lf 4094124077) (lf 4094124077)) (node (lf 1777865) (lf 950352990869733412) (lf 1777865) (lf 1777865)) (node (lf 16443547829) (lf 9445498667844487168036) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517413499013) (lf 131952334995484) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1144030862041055260) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1153044112099770418) (lf 1925315) (lf 1925315)) (node (lf 141304224719085) (lf 7010609516003201613862) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 84122371432583) (lf 3309863) (lf 1153029268558577732) (lf 84122371432583)) (node (lf 16107577516) (lf 918813493921284112) (lf 16107577516) (lf 16107577516)) (node (lf 14832738501) (lf 1144008871808598060) (lf 14832738501) (lf 14832738501)) (node (lf 110016824868412175078228012) (lf 8560136001704948105224) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14026940559) (lf 3391829) (lf 9445831948510564352062) (lf 14026940559)) (node (lf 11437512784544503480342) (lf 6862999526919656341528) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990867) (lf 1135020364117311566) (lf 1990867) (lf 1990867)) (node (lf 141303419363565) (lf 792727002838024212) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550627467) (lf 3178881) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 139646432821276) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827019) (lf 1153044111160246308) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 9002812838871671652388) (lf 17114783927) (lf 17114783927))) (node (node (lf 1035927981061849222) (lf 810742501865848876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 86867861422110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1071972722542493758) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 9003056034351061729318) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90119) (lf 115457138711701987074490430) (lf 801737502104109098) (lf 90119)) (node (lf 57727112224777) (lf 107214597963822) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 9297969747952281223198) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 1062965523690389572) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187435657) (lf 3195179) (lf 1153035865628344400) (lf 110511187435657)) (node (lf 1466419) (lf 1134986279256293392) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 837769590141796398) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639757) (lf 7231979435594699227144) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940553) (lf 3359063) (lf 9003074065242245660740) (lf 14026940553)) (node (lf 12819292327) (lf 837753100017549336) (lf 12819292327) (lf 12819292327)) (node (lf 102762089264516544363790356) (lf 1135023662652194900) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 882802293920530452) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4228112399) (lf 878288798419763216) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021037) (lf 927840484519739420) (lf 139100906021037) (lf 139100906021037)) (node (lf 1728667) (lf 1004406082137194534) (lf 1728667) (lf 1728667)) (node (lf 2105591) (lf 8560136017098110894116) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 8658083965) (lf 8560136020396645777450) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1144021519950659638) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 9298239963929923944478) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 6272631650169745866760) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3506485) (lf 7231979458684443410482) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1143993478645399568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125265038) (lf 139646433230894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368015970476) (lf 9445777875628221857800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 83417800140907063963435012) (lf 3539303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576115755) (lf 900806791724777500) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 1004417075240370184) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 8560145015501272629268) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 253969) (lf 107212585041944) (lf 253969) (lf 253969)) (node (lf 8523341871) (lf 918836583665713180) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1071979318270083114) (lf 14832804045) (lf 14832804045)) (node (lf 8255266875) (lf 8707908128071660404772) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 9445795908718429044778) (lf 13221666949)) (node (lf 15906218155) (lf 116559172075604) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 112156629106728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 7674593206973476683784) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603766799) (lf 3408193) (lf 7674728343549600366652) (lf 25840603766799)) (node (lf 93091568025196665124454420) (lf 810731499300290584) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418129) (lf 1144013269855109172) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058063) (lf 1062946278613024782) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 3342703) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610987) (lf 116553870016540) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 950349691261059092) (lf 2023575) (lf 2023575)) (node (lf 13724904574675183108148) (lf 7674593222366639472676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1368227) (lf 107214866432028) (lf 1368227) (lf 1368227)) (node (lf 139650796044470) (lf 1080976068271767580) (lf 139650796044470) (lf 139650796044470)) (node (lf 106994141370981130044981282) (lf 130856850423918) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 882802295128490022) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1122313) (lf 3522845) (lf 1153024870512066620) (lf 1122313)) (node (lf 61026049810447) (lf 684626311284719632) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285802504266) (lf 9297969755648862617644) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9224444023324234301610) (lf 1071953477465128968) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927820697673220230) (lf 3490125) (lf 9003074060844199149628) (lf 927820697673220230)) (node (lf 103915996881045) (lf 900803493189976088) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912724066449) (lf 1135009369001033786) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084202577) (lf 7010501419716539875348) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268876937) (lf 3416479) (lf 10268876937) (lf 10268876937)) (node (lf 33539064438813) (lf 1144008871808172060) (lf 33539064438813) (lf 33539064438813)) (node (lf 1007699) (lf 950362886474530852) (lf 1007699) (lf 1007699)) (node (lf 9298262528114529304756) (lf 936845490522816548) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026915284114751620) (lf 139651063988252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 1144046255204073500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1044951124644003900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224522429) (lf 8781496947082539794470) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1204357) (lf 141304358985919) (lf 936845490925469738) (lf 1204357)) (node (lf 1400875) (lf 13087014958) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 837756398552432670) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 1153049062921994344) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803498022609030) (lf 3375405) (lf 1153049059767877736) (lf 900803498022609030)) (node (lf 92487031301390908245950482) (lf 79167924535312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 927843783054671918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 9445588724443871952904) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 3318163) (lf 9003056057440805912656) (lf 1204243)) (node (lf 9076653868811560468630) (lf 918817893310365720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 1144046255204073568) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347177) (lf 1153018271563251732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 105014031999119) (lf 107212048171024) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198964) (lf 1135006070465789980) (lf 138551150198964) (lf 138551150198964)) (node (lf 9224371956932425629850) (lf 1153044111294464038) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443580633) (lf 9445579732637779984420) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4630585349) (lf 70926889525345) (lf 7674701312056231444522) (lf 4630585349)) (node (lf 59927477723179) (lf 107214866743354) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013061) (lf 113254932529192) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 7010501413119470108680) (lf 1908841) (lf 1908841))) (node (node (lf 11611021445) (lf 3424567) (lf 9002866889763781591090) (lf 11611021445)) (node (lf 33538661834789) (lf 837748701971038224) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412365) (lf 6863008549512073887796) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 9445831918823750402056) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283283) (lf 3309929) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550600218) (lf 86867861291036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827033) (lf 1153044109281198088) (lf 1827033) (lf 1827033)) (node (lf 1990771) (lf 8560226080294565445652) (lf 1990771) (lf 1990771))) (node (node (lf 6509797401) (lf 89620801110044) (lf 6509797401) (lf 6509797401)) (node (lf 69823216705591) (lf 1080966172666970140) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 116011094638652) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 8781713118765142343716) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 936846590839750706) (lf 2617319431)) (node (lf 12685025453) (lf 131948912312387) (lf 12685025453) (lf 12685025453)) (node (lf 1663051) (lf 1144027563506122792) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 6936741458422261956616) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723237347941498886) (lf 3522881) (lf 9002893916859104002108) (lf 81605370723237347941498886)) (node (lf 12148170901) (lf 918817891967795224) (lf 12148170901) (lf 12148170901)) (node (lf 62128917192721) (lf 918834385984782390) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 7231970431693979353102) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893319) (lf 3457393) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 139646432772124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973385241) (lf 950357387842568212) (lf 5973385241) (lf 5973385241)) (node (lf 16443662517) (lf 9445480653445977653284) (lf 16443662517) (lf 16443662517))) (node (node (lf 29140078370853) (lf 112163272884252) (lf 29140078370853) (lf 29140078370853)) (node (lf 1144019321196298398) (lf 113256140750876) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876163) (lf 140752455073920) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672121417788) (lf 1071953479478394918) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 1071961176730878014) (lf 40134926082057)) (node (lf 61027123585039) (lf 79167521783824) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480331) (lf 9297996777246626889772) (lf 15906480331) (lf 15906480331)) (node (lf 68727060930637) (lf 7674647250169005228040) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 3457359) (lf 9445831947411052724284) (lf 1187857)) (node (lf 9002857884217955877012) (lf 1134990677302902808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 941365585509941392) (lf 9372081006510169096264) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 70926084153425) (lf 9445471637450629873684) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 109955994992668) (lf 4094074909) (lf 4094074909)) (node (lf 1007643) (lf 1044957720103157796) (lf 1007643) (lf 1007643)) (node (lf 2023667) (lf 1098975077108449316) (lf 2023667) (lf 2023667))) (node (node (lf 30239724216359) (lf 10939121704) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 837756396002148382) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1071979319478042684) (lf 7047258181) (lf 7047258181)) (node (lf 139104127525053) (lf 9002866883166711824422) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106334) (lf 1098975077511102506) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 139648916504622) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8855337962174994251806) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1153052361456877678) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171595) (lf 3408175) (lf 1153052358302761070) (lf 1171595)) (node (lf 102816485367955) (lf 79171279978512) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967751) (lf 927851479636181038) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 8560226073697495678984) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 3473761) (lf 9445804936808404729936) (lf 12013707411)) (node (lf 1482905) (lf 1134990677303361560) (lf 1482905) (lf 1482905)) (node (lf 9003002018649834406036) (lf 1004393985495842824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347121) (lf 9002812830075578630164) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 999903581552427150) (lf 810737553325326360) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341815) (lf 918834384642424860) (lf 4228341815) (lf 4228341815)) (node (lf 8389402717) (lf 950362886877184042) (lf 8389402717) (lf 8389402717)) (node (lf 2105577) (lf 9002866882067200196644) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1122437) (lf 14167680482238421401696) (lf 8560172049193664806954) (lf 1122437)) (node (lf 97318390292645) (lf 927851487487967304) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 139646432821288) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807456308923179341512744) (lf 8707601867903835865096) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 94567664795780) (lf 3391803) (lf 8707908135768241799218) (lf 94567664795780)) (node (lf 64324987412517) (lf 1080943082923098128) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523123217) (lf 900818887963639860) (lf 44535523123217) (lf 44535523123217)) (node (lf 110621361578709332567834702) (lf 8707601871202370748430) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117110136283269) (lf 3244397) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916399648939) (lf 94560953106460) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728711) (lf 1004406080526581774) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 9003056024455457079316) (lf 16577880243) (lf 16577880243))) (node (node (lf 204817) (lf 107213926793244) (lf 204817) (lf 204817)) (node (lf 69823216672815) (lf 927851479636181020) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827023) (lf 116011631509572) (lf 1827023) (lf 1827023)) (node (lf 16846315707) (lf 9445831934216913190948) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 1153019372953927730) (lf 11208302727)) (node (lf 15906218149) (lf 139646433230883) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 139646433230888) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 8707628889501600137224) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431691) (lf 3227973) (lf 8781587031169715273788) (lf 113809185431691)) (node (lf 134702322573477) (lf 1080947480969052184) (lf 134702322573477) (lf 134702322573477)) (node (lf 101553901350691461164236816) (lf 1135007169977778230) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144046262788341966) (lf 8781496933888400261134) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671546503) (lf 3228021) (lf 10671546503) (lf 10671546503)) (node (lf 9224227823600260169882) (lf 837764092583575580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 1062965520469164052) (lf 14564368585) (lf 14564368585)) (node (lf 16980549845) (lf 7674611236765148987428) (lf 16980549845) (lf 16980549845))) (node (node (lf 88255274378863047984037892) (lf 116561319460892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1056829) (lf 116554675683356) (lf 1056829) (lf 1056829)) (node (lf 1892547) (lf 1062972119552196658) (lf 1892547) (lf 1892547)) (node (lf 141304224768189) (lf 7010564480006927826982) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 79791760605869319544422404) (lf 3162407) (lf 1044942877501489220) (lf 79791760605869319544422404)) (node (lf 11142328850567594819598) (lf 819734300642738192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832771277) (lf 954857685445673004) (lf 14832771277) (lf 14832771277)) (node (lf 110016824881924623630630988) (lf 7010609499510527197192) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5435957257) (lf 3244369) (lf 9003056047545201262654) (lf 5435957257)) (node (lf 11437260579116744491030) (lf 837753097467314200) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 696403) (lf 9372081008709192351820) (lf 696403) (lf 696403)) (node (lf 13577380161132323209296) (lf 8560036929110215540756) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10671579275) (lf 3473791) (lf 10671579275) (lf 10671579275)) (node (lf 8389107741) (lf 6442827804) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 1098994318561935396) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 7674647265562168016932) (lf 17114783987) (lf 17114783987))) (node (node (lf 100066766635142) (lf 10939531304) (lf 100066766635142) (lf 100066766635142)) (node (lf 7822338331541218279556) (lf 9297933719155262193694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 1153044112770859068) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513899808129212) (lf 9445669805729839185958) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335435) (lf 9445881518900173848766) (lf 9445534699940041080874) (lf 1335435)) (node (lf 837764100167843978) (lf 918841538581725238) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135164195684672269221896) (lf 954849988864278558) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 7674485120582419595272) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3522863) (lf 8707709977384637136946) (lf 10403045515)) (node (lf 133603213631667) (lf 837748699420803088) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532684431) (lf 1135020364117164078) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 9445669789237164769288) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3162467) (lf 9445831971600308535400) (lf 1220629)) (node (lf 34638710399019) (lf 86864505847836) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 950362884595482632) (lf 974937) (lf 974937)) (node (lf 132506789224625) (lf 8560136008302017871892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 253981) (lf 878304192119652376) (lf 253981) (lf 253981)) (node (lf 4228309039) (lf 1080963973643681820) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 950373881993625642) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 8707745998485074772004) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1220741) (lf 17249050865) (lf 9445669807928862441514) (lf 1220741)) (node (lf 103915460059301) (lf 1080976073842098252) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035209) (lf 102261024309288) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 792724803009429512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112161729888388) (lf 3522875) (lf 8560145037491505184828) (lf 112161729888388)) (node (lf 64325524299797) (lf 711652306021744664) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750395977) (lf 954862083492184116) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332299202606) (lf 792727002435371022) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230218758660702340) (lf 3211631) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276715) (lf 102258474024988) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 1062972117136277518) (lf 2023647) (lf 2023647)) (node (lf 64329148440629) (lf 792724804888477732) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 319523) (lf 107214463729692) (lf 319523) (lf 319523)) (node (lf 140200551866551) (lf 1144024264971190300) (lf 140200551866551) (lf 140200551866551)) (node (lf 106390194929471084095537232) (lf 127558315540584) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 68727732084797) (lf 7674611237864660615206) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 1044938479454978108) (lf 13355835527)) (node (lf 25841409253391) (lf 1144052854756982908) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 810742494416715820) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 882802293115224072) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 3424585) (lf 8781695117560772362300) (lf 113810124955787)) (node (lf 16443220149) (lf 6346391613663047041048) (lf 16443220149) (lf 16443220149)) (node (lf 132505178595529) (lf 927843784262795322) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084202605) (lf 6125057704176870785044) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 954857684640038940) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 116010289233956) (lf 14564270233) (lf 14564270233)) (node (lf 16443416757) (lf 801737501701455908) (lf 16443416757) (lf 16443416757))) (node (node (lf 125906229502117) (lf 131954482479132) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 131948912312348) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 950363987596787772) (lf 1925283) (lf 1925283)) (node (lf 141304224719069) (lf 7231970444888118886438) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 110510650499207) (lf 3326247) (lf 1044949474571255888) (lf 110510650499207)) (node (lf 131953275011216) (lf 927820693310242832) (lf 131953275011216) (lf 131953275011216)) (node (lf 15906480325) (lf 9298239971626505338924) (lf 15906480325) (lf 15906480325)) (node (lf 110016824881924623227781164) (lf 8707709954294892953608) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 97316511015049) (lf 3424597) (lf 8707800059272789360708) (lf 97316511015049)) (node (lf 12819292339) (lf 810731502253277208) (lf 12819292339) (lf 12819292339)) (node (lf 1728659) (lf 1144027563506270286) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 6936741465019331723284) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 837756402512576650) (lf 3244417) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570745373) (lf 819754091852234780) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056415) (lf 950352991003951142) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 9445534696641506197540) (lf 16577781943) (lf 16577781943))) (node (node (lf 1035927981061849222) (lf 94568939520044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 1134993975837835294) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1071979319612260414) (lf 16443580645) (lf 16443580645)) (node (lf 70927023726655) (lf 9445777892120896274470) (lf 70927023726655) (lf 70927023726655)))))))
set_option maxRecDepth 524288 in
private def p39704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211462f916d1cf638840fa831b1c6606f48bd886f12ba23048e88e9d0f8e06041c051d1822e211462f916d1c6606f4710917b10de257449b8e7b108a38cc2fa81f50f221e3474b8e9f0dd21f1489f83d31ca60cfc7444c5f908a38cc08b8e21006207d414b8017063639840e581bd1a4a349c8d183370662394c74487470e920b0474e88491d32466c444895d10de075c3c887931d2e47444acc2031c8d212612887eb07251d264228e33037a076c4358961110a466c74c825118bd1d1e12e823983ee391a0face610396211471981bd03ea21248fa82a5054617342f0872f0e6a003c08b8e9d1c4217e401882c103b621bc438895d128624dc4ac87471cf60e2c1c7823904a21ef47298e990e92194428085030cfa47bc74847479cc2211471981f5039647d415287351d3a0a8c08b8e21058221243a351f583ea39848fa91f7849e0e2a8fac2ff23db3a241e88e7a987330e41af8b3aa3d7045c43bc03f027121260fa8e610396211471982291092394c1158876909308a44248877871639ea424c8451c6608c442441f59cc2072c4228e33059639ec0fa822b0462394c424ce990136196c8f541f5908a38cc1688e9d0bf20b3c7108031059639ec1568e61039606f40ed886b12c221dc44291ed10920aac17882ff06023a2472381f51ca646ee11d809b043d07d612e831f042a084c2e1800703e921264228e33037a17e4156803103b621c44a1885f0396043c08d8295109206040944849804a003c00e8d251a4e14042818e912376394c0c08848a37708ec8f591790b96198c1fe847d0b1d21262818e91108a38cc0de85f90062076c437895d118224dc8dd86010c0e3a5c74c87c7227e0e048f086e9063e212474d51bb8a063a442808025001e211471985f907fa46ec22f8e990f8e47ce328867ca3e3187c2f351ef88be0ff28f6c2d11d3a0ab41678e21059639ec3a38e60a3d708ec11251e18dba47828f4c409004d1d1e39785db0b9a211471981bd0bf200c40ed8871128625643a287470f7a1f0c3e385031d3e3a64748871708fe1a828f3c3db0a060fa28f2c1cb0ba6176c0ff8017055544ae329912aa3c7005400e81ff0baa0aaa8d1c845234638ca8f0c64f0cf1477e748847b07f9212674488491d3d468e2fc85f123463a728eec2032345476e2ab8548a3b31e6c2a451d7a2be192a8eac6fb0c95474e03181fca3a30c040e387350f060a9c00b811903fa473e3158548a2a7011c8a951cd855a071c4228e331cf645b415782bd1cde3a741808735225124b64ae892ca397195435151c982fa05ec01351c79112211c8b748438bb61b42004c8430011471602e82230ba607fa8e1c17b06a1470639a8e9c831f063c07151bf8cc6163a8dec95d126d1f6e3f787db225946ee28085031d2246e61ee847f07f946de1ed85f70a060faa4adc5570a2d11ee23d846b0b1d22864b088a0909320441e347fb8e9204a4424895a8fe71fcc2bc87fa908b211473051b587ba0ff28d9c0630a9146c630e864aa35f0b6c0e2804104aa078a8d6c05d03f546ae0fb81f9002a174c11351a98c1a071417181e48d57071435551a7893e1522425c84b127546964b08876a33f0714114919ea3471e4474b51a1838a012430781e8a33f01040f15175838a183402081e890f745d443b4847908e21ea8cec3df00be127c3138410a2ef45dc729519b8ca208528ccc6570cb2163a8cbc6550da1465600e821b055121161258844910f258c4435189838a464c0f385c90b9646228c9c00b001a07ec2e98222851b0444146519187ba012430783f8a31f0f74024860f07f546362ac851890932124430518b92c222128c4c1fb002a088a8c3c95d11ad255639a82a8908b01048c28e91038a078c0f382ad05c20b3417182db0b9617a43048e211cde3a7473d8e990222140c0e187310f8e1d244aa884511420a4418d83210442394a8c2c1c50092183c0f351838496460602080b6a2ff24dc8bec95d10dd45ee2fa803103b545e633280a7044945de19b8e7aa2eb21144948634a2e702848b8c66104451aae15182a5001e17340f546a78d4e172c355516f8382014412f81f281d7181c3f840e981d20054075516d9c6639ec15d8e209dd345b477482bf1f0d45b615e82c11e3d45ae027861703e53a561ed803507d60f9c74a84150a06388274ace9d082a3a52733ce4d1cba09947335169814e163a8b3c6290caa1b628b2c7210505451e2db9146a2c73dac2308f66a2c3026c11d80b6a2bf10d42128548a2bb1984369515b8cc6088a8acc35522af1ee43db85e6a2ab44ec0cc844d82ee009a223c44d0a62111a8a9c3dd0a22182c1fe51518cbe19742c7463b922618e64b388fc8b8318ec2e08638a29f259c489514d88a21192405c5b90a92202c2c7484d909a23c28a5c3bd191145262db840508a613642515147880a129a8a2c7b51039450e3d787f8a283114c24146d78cc2089a36ac6d70ba61b521b1c17106c60cb247ac6650b1d0d3e20b83e709ae23544b188f4869b0d3c2c6834ca27f194433c513d8c2a194c35d513b82a605d40cc46878d0e1a642f35139a2722eb41ae8b60a2730d7c1b98c6ca26f1a2434d85e6a26b05e40c95133872e0a2417d513185120d6c162512f8dca1b8486e512d813202742c7512b8382099418f8214a253045c1535127837a075a892c03f0171) (ReplayFast.packedGroup 6 0x1522047c08f0016024270fc6431c3d475630e85fd23a947e63a7875d0bcd478e41e87710b721d2c3aa87a923c547d62ff8766a3df0a2484d51ed85260d428f1c81723bf1b0436285e6a3bb05640c951d382ee03540c848b391a222ca8e8c65b0445473e48891cd92e225ba8e0c7af234716ac34987f6a33716cc3b583a3100530a60bc85bb226a0d440a98159054d2cde6148b36a2ef16cc3b583b9100545c6324872aa2db1dac1d18c82a29f1014225496592ce25924b4c969229e142247fc8ff0f9a257c4b448fd91fa23764b388dca29f257c47f512b877a056489a4c29836a30a2641c5b30f42209c641880312ca3a564b389729d23187440b4e47a29e259270fc7710b7218f42f387b30d82205a693c74b0eaa179a434c91b10d1218e4b388629a4b25c44624c83904e317e3d087cc9857053489a495782ee064a0ebc03503ad24ee2d383ed0a29248e04d917091b3198436848c18f6a22163be881a90df17b431a462b838e18ac8e94029838e21bc18585490c5600a2437c1c703f221863b991ce9093176c2ef811b05511f6e2ef85d300ae07ea3a4c03f017d1d1e04d80b68e8b00fc89680b68cfb228443543fd8bfa1a921c0c7ff0dc61ae21a1c0fb016d0d0632d809b048e089214ec0a50b1d03060e591e2817b02f400680c0850315742a442518cb60882087c1cb021d08e63298267012a085a10cc6232359084e02d854883eb1874368410f822e0b644aa4093812a097c10b402980c607ea002c0a10445000e00182ff23da000c1808e4705fe3a240fa829d05260c6c73088451c6606f46928d2723460cdc19d83391ca6097401480051d3219448cd8889111a2574461886f1276093c049810f007e0e4c05f81410b5244b2087c8451c6606f4710803122f60b040eb91dd1d39024e127845f0cfa1ef41c940059a4a349c128809302520012049c8451c66388442480311d3a0b043a4402980060bfc74481f5066e394c14988451c6608a41168e9907261f941ea8e9e800b00fc05f87db0725000e0fa88451c66001474c8003046208b48bb4003800a3a644228e33021e206474e85f903ea0c6c73081bd0052093c11d8e7b1ca61d143e386510006076c435886f12c2257444289371182086433e83810126025422f8e1f01f602e401f81811c41000e0028e991cc200a411d8e530ca2043c40c8e9d049e39ec3e38745108a38cc2fc81f50636072c0de8003006208647108889059e44a44ae872f047100a60028e99021e206474e81f5039621147198d251a4e084c014803500623a4471083dd059e44a42e68739050239ec3a287c718ce1fe42d585a907f90a061678339072605042d482158b1e44b41404213821e206474e81cb108a38cc6928d2704260854156874505820a9c73d8e210e7200fc0a08139072605a42d4858f225a144c140c46d017d08564228e33021e206474e85f903ea06f40ed82151ca60cdc19f91ec842b21bc4ae893710d6258444280051d322114719810f10323a742fc81f5063639840e581bd0ca2466c10c8747012a3a2470f833101f639ec14087c70db644fa109c0051d322114719810f10323a742fc81f50636072c0de833906920d0473d8e531d121d14328874703b608548c5886a800b2114719810f10323a742fc81f5063639840e581bd068600140be8339069205e41a08e7b1ca63a243a2822b0e8e21840ed886b12c2221410980951c3e094c07d80b70016038a430c8451c6600a401a8e9108fe094c05f481983960b4439a82a68e8f098c12e87471c3e01747234343821e07d473081cb108a38cc0de86570e720cec1a587af06860a9c73d8e531d120ab416782d10456388474e80310bf2076c435887312c2243c44288d922563a6c3808253108a38cc74e85f90d461a9c30385fd08be3a4474a8e96800b3494693812900091fbe48788d8800b398412980048e8b072c4228e33055a0af48e082a68473255c3a240058396001432d809b044507f68d2886a800b043c0fa81cb108a38cc6928e53000a002c0fe822b1cf60b2c1988043007e0a9c7448e911c4217342ed87350e8e1aa474e87ef0582140c28d8c8283fb0014014800b1ca607d418d8e61039607f413e88451c6606f438987011d2e3a6c430865310d62584442821504c208e20fec10f03ea39840e588451c660b2c19882a71d1217342ea85db0e6e07f435486a51c8e1f9438987011d3e206474b8e9b0ffe080c6154005821e072c6928d27017e001416582a70b9a176c3ed86a8800b02fc0498e5303ea0c6c73081cb108a38cc0de8e7b0456317c35387130e023a5c74d85f10ca6185410c888912ba21bc4918861000a00c42e38e210e5e0b3c8944861908a38cc2f881bd10c1317e73d80bf1a4a349c89687e307ae3a7a430c1db03ae47344ac410f83ea21147198d251a4e0074007811b021e08a44308e7b066e0cec729822d10ba3a62430c22903ea21147198d251a4e08ac1188e531d320d2c42ec0bf025311bc240858e821f211471981171c4200c40fa82a1052e046c0878025001e0c6c0de8d251a4e317c73d916d23a23a640c091ef1d3a181443087bd0f5e0e04460895d10de21740ed81290bf614048ef4861908a38cc01881bd0ece1e442808e97025217c443081db121e21ca8f7c8451c6600c40de85f903b621c44a1885f024e057c18c51d1822e)) (q (ReplayFast.packedGroup 6 0x24942e3490b9242171a2b8c90d0ae1242648585708a57242429552318b5e48c2168c2d10e6a046418182a6a407155c2d39202a59b05340c948078b66201a936c5a924d93a462dc8e90a543157c95049578b76255a8fdc1cb23f546de01991b68473070411c4005839200128d6c1c72359248e0e4892292ab072c4aa515b8392456a8a2c5b922891b5e0e486d683d707140f541e9838a07a21fac3dd07e90fee1ee83fa8e7713f439d411d89fe04720f2c1c503c9079e0e281e683c707140f141ff838e07fa10fc1c9043d07ee0e381fa83f3071c0fc41f7838e07da28dc4f90a35145627c85148a3313e428c445d87c211721fbc3dd07ed39be04c912487f30f741fc44a38b6e128a208c3df0821089e0e4822684430724110422583920892111c1c9044512962db84a4894316dc25044a78b6e129a254c5b7095120862dc8820902f16e440b481d8b722072719c8451c65000e0018e6e8553072c15442ab83960aaa153c1cb054d0a8e0e582a2854b072c1525129839644a20cbc5bb032d06462dd8190832716ec0c9481b8b72206a40fc5b9103d493e1de924ea4d71ea4935520f8eee483a1a0c1c9068108660e38218a2f307248bc5189846e462289dc5bb22754b2e0a5816ca59300f404441998b760662963c4070a914b168958318a587130c3379114a5831014270844aa57f157441f92bd8c921e7295dd1d3004d06562dd8194a57300dc04451dd87864772936c4f90ec249b2748c77b1d214ade340923aa56b16dc2028548a56708147a151d38b76474a8dec2891fa925a62168548929b140c6e4437d8e820df246bd1bd11ad237e37b894d11bd239e48d88e686fb13dc2d2837d12d12376200914d083e237447252b18c06192a4b4c7cd024a25a2956c1ef1fd523f647e841ca54b035406c8026a4c313ac043816d0a8a112a910c2dd0631227e93e8561113d25be0e29220913f49844b785b904fa227c9528b37255a0d7c0da8daf24ce0c540a68c6900523184957c1ef1f854ab60da8c6c92df49f444f9261036a31b463e839d06be31e441583d9118a25c44b78e95062a31a2955c8cf07b14aa63d687ab0bcd4a9e26e8482a53315ec2c687f8a52b257c46f5261a52a227c0da926113fe280494c52a5862e0e2a951c68d25454a5693e81b5113e31b40d89267153a31f43d2839d252a31cc63e814d166e318435a831518c231f42d985bb078e31a40cb876b03de030c92b880890cf234443352a38d02179a950c14d010e05b2933c19f24cd484e909896ea53f0b741c5529d92e216cc4b78802a53736e47e4862b0a913a563d285b3075e1dac40148b79d2a22da94cc83f0ac216e43d4877123c6205c3ce86fb062e0e2c3f952978f4a0ebc1b15295829a16ec06e819725270c541e352918b721b2440b881d0efa0f12904c5bb080a1384904528f8d6607bc7e752338ab648ca442c5bb07862212946c5bb0d92037440b8543244d4a2e05880268a0f13dc28345138a26480c1f786a488431004210494d92be253290fc559243d4a261f2841c913f067c44f52338eca48ca943c5fd0bcd145e27c85a90a2d23062dc88c0a50b157c043810d012e02fc021803f088a39262a2816c9207246c4814e399d4638e41018e4891d325c447452838f5e0e143ac87f4a5031ebc1c291eca4f700dc05b51d183924742615c3b724b1227e44f926691e31dc441c91e3115f1e749078e1e913f06d493085bb185605340da8b37077a31a463081ef078231f43b585b3072a05e42dd81b103222a7406180dd18e61ad413b889d1132227c48d895f11a223c4457897b24f62024293856b0925487e27c921ea4ff148428f82fca40713e4901493b89f224ea93ec1b524c149ee1ca82fd03de31824a7c951129d49e62d586930fe149de3b9863d0f3949d68388f63056e412a7f7cfd71fde0adc7a252738a921e7432484109d773ee475d82671f9d49c62d587f0a4df1ebc1e0926aa4db0fbc289526b8b7220e43b8881a92b713e42d4876512b545ce3be9173241549a61e085b91855499e0da8bf4a43f1d5c90f5265907e1ca2931c5bb185544d62dd9134a4c306b4578523389f216a4919525f907e468a92ec5ab0fed496e468889ea4b307bc17e525784ee49564bb889b92a2226a929c965118d45ce3da83bf02f2493c8b98352a4a304dc0978026a49f16ec0ac8179033149362d487f8a497114c2c752498ea2179a923c3650f9949162bc857b06a144ae2dd912a91830efc46051dd8af615cc8ee5243810601f4013417382e60bec920c32d115a48fe4b388b6a2ef1e848bb523d806e02ea455c9711155241e4b889070a5548ee3bb877b0bcd145e2ad8516919f2344467523992ee23be4a888eea46f1d942d487f486c70a241b152358b760f0489a5233826a145a918c551099216fa917c0dd229148b6311864aa45744b401352298f561fd2913c4e3094d489632185e724471a043d687f0a443180c0f2521f8b52145a90ec58d0fe9486e15e8f7ea4330bec90bc95f115d48563b9876f0bcd484e4b892129a4b34944b75213918a0f62908c7b30f62179a907c4fd0f621cea8c6c4f9231948361339062a41716e43da83c11041482606e84a2a40f13e42d38516a40b13e428b520387da144a900c5fd0d4547fe27c85129233246c48c51fd8caa1bec1fe51fb822e0a8a048c1570812) (q (ReplayFast.packedGroup 6 0x16542da53f78b2a130c2da53f58b2a12fc2da40df81be009a9f9c04327e3025c05c53ef813602e29f6c72d09361c929f5c045009214529f4c5d70bba1b4a9f3c5cb0da54f960ff877b0c5220829f1c4e50d261cb29bac55726e94f6e8ff93db24094f8689b87f6a7bf0a9439c873710354f7690291ff022e4f6e0238138a7b321840ff53d7a2764f540cc89470b16103425153d58a8a055c25193d388b6009a49dc55712754f462ab844aa79f088c330865b0e514f3601f80430a294b9e35a840108a24b9c40452a5a76e4a94226d3b7032e06540ab844ca79748ec40f538380824e0a9e4c7a30f994f1e04b80e6a78b173415253c38c6e4f064878874a77f162424153bd82f206529ddc5350a8a11229dcc40d01b6128a9dbc17502a6064a9dac76b05f54d2e9a583e6a53705d494d53b38b564ec634f87f6a75f18dc03a93ad90a624ba9d5d297116e3a529d4c1750b1d4e9e24d84f0a74b00dc05c53a388a2123a9d0c6950fed4e7e0928f22a73b162440e52e182ae4b8270fc4c108a2100470f539b8d2a1fca9ccc7a30cde1f3a2b8c57112d54e5e1d5821120654e56284937705894e4e115822d20c14e46089815c877718340f543b3a7220ecc1dd83b118110ece5fc83b3190d4e469c883af07722fea9c8c3b507560edc608538f8d2a096a9c6c0472369473e40391cf0b6910ee21d84290a914e2e310861f0a914e262c98508a6d717fc9b5538785122ab29bec22b2031486e9be9387243642929c3c2b3056e3e3a9becfb726fa43ba9c2c6930d2a02ea94ed29d0b694e0e304825703d50f3e2dd85b9079d37661f285069ba737646f98d69056e374a6ecd3831bb20af46b2538385660abc6bc5381848e47429bfc09b0b96088a9bec2af21754dee10e85e6a6f322cc4bd53779206229a90cce95075e051c144876b243225d29bac40509be112a9b9c7630fe545063499140a53b4a7448841438b561a4c241413d8286003c09e53718aba1924221536f8d62201a9b6c0a1004d24960508924a6d717f43f9437d8f420df29b4c5c711a54d9e3d283b10b654d9604d8222a6c7136c252536180ae4ae29afc03d23694d761f0858ea6b71b2425052478e82491a9acc61d24214d5e1d892fca50305e494053558c0a4d4e32a85e6a48f1e8c923490d921a1fbc1f3535185264d3e3da8350a69b076c9a5c8db10e94d2683e85031e1d4d1e36686cb0bcd4d1690291ff0fe204cc9a1c60707f14d060bb80df03214cfe2088548a67b182c1fa496d865a22fe45f896ca677025c05b53398f6a208299bc54308954cd620284a0a6671a1c95487f0a663053c0b6532f8ad6119a95bc68d256d24262288908a65b1dbc39d532b8a66151c0b653298d2613a4396532780860fda992c0432647182c1fd5321880246aa972c5930a9612fc1f292e4a63f036c013531d80ba07fa98dc7af070a1fe28a0c4db22814c6641c87a9262f1dc440b429f853e1cea96fc76b25bd4c5630791b4a62723bc48b5311895e46aa987c6490896111c2a19153257d4c362a184a8a6170f0c0c9446587c61192984c04307f14c1e26f92eea60b1df41e18820a6070f0497f5301802e04e297fc7b510354bf63588804a5f700fc05b52f98ad6200297bc68309054bd6490892aa5e705e40cc4295803a04e20aac15505294bc63308222893b454424e845ca5df101425152eda4ee4bae95487f4a5d310042464961807a0fda22ac4550b1d18ee04b80be82b7056c4b045058c761412973d23909154b962838639122616d247ec59b07ca23f428352e3909a254a970c153004d4b7e3d085b2a5bb065c96dc19102f20f1a14ac29502394b6630583f8a5af114c25052d588021242969c6b309214b46228848ca59f17c4893529b82a60472948c62903fd0c961928908a51b19f414752618c020fe2913c09b017d4896024860f03d5478636491c58f52205a8d5c45109154656474848aa32715ac3e7517b808e0fe28b5c4530945455635883b7100d387e357848a9b7718041fa4c2b880a110a4b8c039007a14524b3c0590a91258e1f891fe92c30554013495f9b764a6a4aec63d2449144e27c8512869f0f6c1a74951a51a4a424a3c5bb22a9250e2af9260927b1dac6154935907a387a1c0c615070124c62db922683af17ec0eb40918b760242128c1c704a1249e0e491aa924b07248e2491b8bd64782049c1bf01250a3600f91948387070c14648d1840a45aa401c1c9232516fe0de917a851f070c147429183860a420f9c1bf03e5085e0e0821687cf0f6c1f343e987b60fa21f5c3db07d507560de81d483b706f40ed448d8b621232284c4f70a11141627b85048a1713dc28545b58b5e16fa2d9c5b3100506262da8188900b16cc40248018b662002404c5b31011124e2d88492892316c4248448b8b62122a247c5b1091d07660de81d8917f234445f48a991a222a22b8c91b0ae1219648d886491c3246c470485192ba2142485c963121523564b188d490db258c436492192c624d2448c9511121220e4a888828a57257c295488192be2202472c96711c922964b388a4921325c448448b592e222d244ac9711129230e4618946921f230c49848f9918623e246dc8c311b52166487885890a7243c429485f9286217a2e3c9610b8d00264b08008923f258449e485792c2215a30dc9270c35171e48f85c6921b) (ReplayFast.packedGroup 6 0xab416d82dd05960b7c19294b28a530ecc1dcd4b117f90ece0cf8a9e864b16ec2dc83cb064a0bc41d98d6d1c0235546ea85f900621cc4088928d03b50c962dd85b907960ecc6b68e011aaa37542fc80310e6204440ed886b11420a3c0f78d8917fe07dc4938dff00ba366c1338d3a834b16ec56c8b33034a2f82135cadd0b0215fc2dc85bb064a0c4c1e68db51a860ecc1a882cd1a82371c1358c00864b0c942db857f0b7216ec2b985290daa1c0438587f729560ee48f683b319150ee61dc8c8b9bc20f5c70243b9992a0ee2294c52904f2527a294cadd0b0215fca568c8b2906093411e83130f2e0d4c1d98d6d1bf2080c103852928ce348a645c57f0ae6322c12987f69917322c19285b70b7232346478cad19521abc64f4c8f8b6e16e46478d130d6a3402647c5b70b721acc358883519fd323664594ad05060c9470283b323da0ee41378c8c991716e42dd94ab1bde16042bf8dff07660d4c11e948307a6385a5ffc62903f10ee62dc85bb195a2ffc1dc8c8a864b0c946478db09a6f01740fb45298b0215fc1a983b31b110c9619294ad191e2b7469b8d430a5202846c194811a3a08143cb8dbe9a8736d42c0857f06a60ecea4283b29a6f323ca568db507a6373a69acd831a3a08046b04325991e0c9469a4c8f864a16dc2dd947104f203a469b8c8f1a7e1f1c3e28d430f1a3512647c5bb0b6e09e40748d37047a323c1e88d3aa8e30c942dc87bd10820a0c64691678b72209c41888331a1d323607d8d44953f06ac5bb4325a2ce52b46468de1064a1ef42c0857f0b7208ec1a98a9f04f221047028831104e32aa54fc361153d459ea568c8d1bc20c942db85b90476366c133825f1bfe362436a91670e1651cc6fd546b8c9e19ea646d4ad191a32561d385b90b760e94a42839f23da3032646d4ad0b7216ec1d991ed180352541d483a317f10ece2dc85bb076632541d48bfa876716e42dd839b073a3002192d4ad0b0215fc192835328d636d418985b90b760ecc6009471191952de244913ca8d736d41318d92864b52b4a59832528d6360c1348db4a96716eca5994b597fa067c5bb54b38b7606aca58c1b5163d52be4198827194d47b62c0857f23d952b62dc85bb29570c4c1e654a98c46524aa37c05703f5519e02b81f6a743015c6d3c62303f535066a0825b28ce51ac62d4d418b6e16e4a37916718b735846df82031b05313e2bf857327412fc62db85b918b6313c61b4beb97e22faa627c5b70b72316c3598c4e98b71ac43578c2e989b16dc2dc8c5b18661ad46264bf18b6e16ec06580c717e134ce6a08d3304de369a6a0c26504c63502a53c41309d952960fe9474a93f16eca4f54a38b72315c4138c54864b371c135c26b1b690c8e1918324a93f526ca4f94a1836a06c4546549fa93616eca4ecb2f037629b2a4dc1a7033e06ac54154978b76525ca4cc3a907460e7460454978b7216eca4b8ccb07363032a4bc5b90b760e5c1d08c10a92b30041d08c8ca92707ec00d85e6a92316eca46d48d1636523e0da8bf2a91b067ca45c1ab169109ae137826b1a6a14a46c154898c5207eaa43c835105620c468854858b7216ec1d383a507323042a41c57f0b7215cc42087590ff1517e2db85bb012e517aa40c5b70b76517e07c945ea8ff014c073547d8c2a18daa3dc0ef017151e619f83c8a8ef0c1c1e6547580a209b4a3154738f8a3812647c5b90b76323c1e65471875a3252a37c61d0b6e16e432a86fb0d9d518e30c81f2991f518c1e543b38b7216ec1d94a9f8b6e16ec5fd8c8f01922a7aa36c6db288951ae2db85b928d3198431486d8a8cf16dc2dc86610c3a1b62a32c0a10dad518e2c0857f05260d525f5c5b70b762fac0648c2ea8c3243c43f545f80a6039256ec31715ba5184a2f8b4895bb16ec56e8b1aa8c3066ca304add8b762fcc0d78adca8c30684576545f834a2b025f7cbef03422cfaa2ec629235914a62db85bb05f3028402e80ec85ef0be429482f6a8b700b4893545980c6017425154578cb608f40025455a2fe19eaa29c4332321514646d8854a89f1ad4402544d880212cc246544b8d66512625c848ea88f1cd415353f1806e03e49f854458caa1a82961c82f2585510e2ac85a90eae47faa20c6c708161282a1fc5a708a6136c34783f1090550f621c8601007a0feaa1dc5fd0c0a1e72a1cc551096616d204fc115013e009aa1bc5970b694d5e3d29356a86b01749f2543389721abca1888010a3e14942da9313091550c64bb897911de2464245851d0b6950be2ad8083026605b2a16c55109924a72a15c09b044d50a601e860108720fe2a13c241008202faa12c94f122d508e2d485ab23695086303860b0fe5407680e8207040638fa80ed01d1c51507e00780b8a83b417c7eccf6904564042738c5ab0d321fda720ce71040e080c7204e719fb20804738541b82ce04f2a0cc0fb0212128aa0bc00b002e04eaa0ad04304563eb2a09c2031ec150468058f6304564162a07cf6320da08c482c540d8c12079aa05c2031ec5502630681e481d716a43b080eb23fd501e15b8f3aa80b3f341168f3ea16b1984110505383de3cfa80ec2051e7d3dde85a901d045a3dda803d00720a608b47af5403803a0502a00d1ff02814ffe30481e4a7fb00fc0a045a38b46060a98ec62926394fee2d4868d0ec21fc206fc54502a6055c06f84a2a7f3)))) (q (q (ReplayFast.packedGroup 6 0x526630687f8999725c40b64c1187420e6c6654c0da932303460854f787b2494c3e553a38d664e8aa7ac00b001a038a798d1131e62140c87f532f8aca4cbaa79c35b06c20d746334ec39ed64e4c8094eb79daa3adc1158ec2a9e30f7c27d8548a9df539c2578bb6a9db26140dd89daa9d726c40d589daa9d302a40578026a597156c09692caa9cf12b425f8bcea9cb27640d589aea93b526ca4e50f7a1563c9c15c90f689db103427654e3852e0472a70c52d0a7605b2a6fcf6f29bb424c1169016823b052c08e54dba0b63d941189078a9b3053c03250f9a7fe079430687f09d1f3a3c87c82071f31535e82d90650a063c0a724c5311c9130361cd8c0ca9ab112c22294d38c0246d2a68c053006e022a545caab03562a2a971c973247e0cb24e1c9d513ae009a03dc9c31382009a03cd2e30ded000603c800100f5533e0a7808102d9533627092eea9970d741ec54c9873a0e5c5d154c789621bd2a62c58b032137662cd8dd8981b0e5c1ce8c0ca95306dc570c1b91505299653281a7035629aa532cae103762992a49c1c7292550ce0e394a8a73320a4a194c4d8b424e6247ec54d11f92fc65f88c4ca2ab1dac8aa54c382a606429a8c3bf26a152ee2dc94ba9b17164c6c5456f8c1615ba195c7a10655509e04d9426a61700ec0f1528182b24c2a128c3bd2501075e0de81d6847b08f412851bb839246eaa60c7370bb617543698739104149b62ab926ca7a7129c252840d27a51be691884c9122e253c37c47778ef61ddc90891df1039476e27c91da893b12cc200848a8147163c051849ca97f05e42dd87af0b56163aa5ec17903215136228944ca97713ec1ef856129731dc42a454b38f4a50caa58c36127313d2e3ac87f29baf375c6b982b71c2523fe3a088ff0a113a8e0f48e399d4638e410282071e9552b62739482a9571b4425454a38b1a1fda7fdc6b30d5e2862751cea31ff608047d441a989d6520a0cec1a9034206744c741a993b606a44c2549783422612243c487120d050e0098021016e02fc2748142868b0d142c75491a856096a51ec4db028528de2559371028628d651a84af097e28da51aca3d096628d20a1c3dd07c2050aa41c3dd07be021c2af8444a903138c9adc3e107be4d6a80ec69507121fca7e5d01d1cc63da41008fcaa6e30f741ef9370a81b13a405b51b9906a46e29c0c5590a294dfe2b084fb07be1dd40a88548a373179c4158a5b0ee216e427d83df237215842a4814d037d4d860cf89daa373269c8cdc1ad13b506fe0df89da9bdf035c22d84a29b2720f498b4d8fa88a1a8432b88169b17152c2da4d8789be30aa3e8c6ad0c5e1c922b7c51107f50cae413919a86530cac2b783288f971f2c2b287d09ac302849784d5b9b6235841158d929a53005405b4d218016005405d4d179b6235841188dc2942b010c30391b89427284c50a85e69a2b099c6ff4c8f81364e0262dc1cb03920d5256fc73b0bcd234633385e684d735846e1822d1b2506fe0cf89ec834b06fc468419b84d6208c6f78c8f034a2b7ca4f810518b60f5c0cd8d211ad208046c3426b834a520c0d2826b04fa316c64794911a2a1c746c78d7d040234ba68acd171ab635bc1028d149a2f362c68b82031a51362e10082071b15323e56f826b0b0215fc2dc85bb06260f340fc81f70ba600541118c8e833752042a0852f070a0b740b6819a9bdf2b7c2b992831bdd323e1a982cb06ad2b760829360834b2b741898317034a316c56f8c8f070a519c0cd8c9f29021e5c6e74c8f834a316c1899467193e1e5c64752f78a8214bc0b6528d8ba6088a69ac5810afe16e42dd947706a1316e56f826b0b0215fc16d8041059a079c9bf8354834b069401b80411a6a2b720d2cadf04d616e42b98add251a373c9418c5b1a4634d40d28791062e09ac2bf853f0ae614bc32186490c7a323c16e82cb240a1cec1fd857d0ae6023404780150032006c08380bf25ee179a62dc53f0a5e1e741718c5aa51b2b741898adf0b0215fc2dc85bb0f2e316c16d82cd079a0d42700c107016d37569e086349803004405f4adf8b7616e46008ade991f36c41eb8dce95bf2b7c1358c8f251a37546fd83411b3608ac6b68de1808250326eac22f0462366c6b6809b044a01046aac5cb03cd323e1e88adf95be323c6f04d238c06322e02081e695bf323c13585b90b76322c69183c906222b7a691cc8b05be0b2c16e82db055a35b46aa8dd51c0200c408885f903b621c442f826b055a16ec93381270372068c5fa4c8b85b609ac6458d6d1a4637ec1168d9b292b026c10f4d23991636d416f8d2304d614fc297879d290b1c4c13e5483820a527aa40c5b90b76209c4198be328e7067c6124d238fca348aa38c1ad036a2b82946c26b25192b7ea388adf03722fd2a38c1a303562bc2946c5bb24ce2c740d58b60a3db0c1c8b3c62303f10a4639882909bf331ec4168c809bdf16e4a51882d106631726e3c6031b1300ec0f34d8390e6214c0384d4580ea350e42988729a83174c3524d238b721c5c4204d138e260a120d2d167034a2b8e689882d1a1906962dc882b106a34420cdc1a50b76066c61181af15c5066e0cd81a1162d347621f808a9a03068c5974c9f9ac234741038dbe992b188c0ff4c8f8626525a646c2cb061d322e2dd85b918030c4c1e44a9f8c460c9602b81fe84d709ac1c18add0452) (q (ReplayFast.packedGroup 6 0x2fb26a1cd4303ad59068d0963f83d2180c224563d8142089a8a2c3c102f24bfc8a285471ac20662a28c5ef08320004a2883e6ac7707bc7f8496b92d624646c55639807658de30181e8ac6b07bc61d56338142087ab18c4ff09f20502b17d08f0dca421a665c55b0266332ab16c735054958ae0a691d3032204340ba9242a7f71ea441d8884a49316a49fd92490fe155161769544ac5317ac30b841b0dd618dab13c5ef034a58961f3962391aa21e2b10c00d01cd45a61e081790f6a16e48b4543582f21ed49058d6106a54f969f2943502ae0662b0fc0f9012e0224013954d02ea0472b0ec6630449376eaf78ddaac0723a48e69602ac3707bc13b56198d921ea46c95561a39a23a435a95611001585e00a81faa7034e043b3561585c6543a65cc503058232e2b09c861267d58463318220ac1f0e247a54c2b89b230aa484c5b10b2a2422b06c76b105a4a72b05c5a90f521fc2b04c1150271581e27c84fd0ecd4dbe1d3936eabfb053496d95fcac0b1df441056038922123c29292f8ac0323043be82270cc6205aaffc545032157f60a68196abf71ed440b55f988320f9aa9cc33f0dad54d62ce88ff8e8223fc641c51f190553463328222a99f478cad253a389ca192434987229a1720b44198d0a988320cc62049638eb615644b14c1189624e8a606cc11181952a60d694a88b4320c42d053898a964e2214fc779053d11ae23595349bb315346ec54c381f25342a59c55f299d47960ba94c2861b1994a9c40c1861a0cfc06091e5044d49ce93b9272a68b16a49a2495d907e2572a16c82928594b9e25692e6a7ab054c9ea530f8aba4c3a46ec4ad11b930a6ad48c28869f00bc1a754b1905252ca2d0c5a129614c36986881eabef1d5c90155f58f8e39a2af9c2d72be31cd43b34cef8c82101c2214a5f905a297a620c82d19dd1be631986f8952b2a540358c40a4bf1ebc92f55ef89fe13f415355ed8a6e128aaf5c4190df157a641e88c0abcf1e8440255e58816128aa84c4532a11578e2ac9206abc319242235589803600841ef80e309454b5e2db845309b6562496b5561895e5582a7fc4e129fd18fe322863f0bcd4d7627d935cabbf189c369554b8e2a552a62fc59718bd577626e95db88a61292aecc69f0ff1566e3d186712b354d8e2299362a87f13e42db845309b65104a1f524b8b6e492a1f9c3f30a29575e86d87c7222957562a18064aba7235449555d1863e403aab2c45309b24cd2a1fd43f2ac9573e20589309d2f3a5c7d082011fe95706ae08972ab4f1ea441d95a6a45714ec0a7922a8b47102c2a4437986f2168aa8ec5952a39573690791de883f23b494a841eab971ea441d91a2ab930044011813892a31ea44a855c7a25a02faae2d2050a36155c8c847778eee206aae1c4532771570691f832eab7f181c8da55bd805a17d40ec456f808e15ba643c3a1190d21fe461887eab77145496c9204ab7301140f155b7924224faa71c12b29c556d62af93ccab67072c0e3830e86470c8c17d4c1187523042ad8c19f2b5f06ac5dc55ada84a1bdaad5cb8b06da2d82ad4c1cb03920d32926d42123691d963b2924cab4f49e416f91a2ab4b20ec3d49278ab474ee48e4441f880212b420f5259a596009a1dac149076a4962ad0c6070c0a47fa9a8c3bf26a1567e1e2881aa2d713748b5446588a21192acec5d30d454b4e20092d2ab370da43e7555d8b3a5572109c05f042555feabf8506ab33014c01354e382f6538aacbc475264d3556020809b048235541114c87874a321aacac44f0939564e1d283a116d5564602e80e2ab1f150c40b5321895a4c829a8c29326a20d340e491c8ab1b06ac5f0558b896a1bdaac4c5370b1d561e0d195858356067c56a558386de2ec224bc4970a915606275872caaff0f8c223557d8cde2f7a968c4af25a155ee1ad83d8a2d345a42c755798efe4b1aabbc77d077e4ce2abac60707e955ce37d87f0aae34aac482495190762542929d25307b155be8588f2b056a3e62ab6d25504e955ae2609288aabf4644aaf83f8a2d31ed48b4956986a6559e332845caacb455c2c7556386061522ab0c525235547a61ef91e8aabf181c12d4751a5521d42aaec12311fd556e4298074aab30db41ec55578ec21a6c3fc555589c2451a3a8c7f70fea1d4489b555391de2402a86c6c92a1955460ff840b0c5212a2a99c5c92a6552ae2eb83df0bba0f84a55554f8296009aaa6c05301c529a6575806d14d14c560249314aa971bfc40b5549a8420fd2aa3c2e12a8b01140f45543812e038aaa0c117055154fe3bf8779226d54f62e885df0d4954ee0fb81f900c22182a9cc0a7044d385e20491da97e32fc470b526188624982a9bc117059e0a9aa9ac6070cb21a82a99c5d30d4154c63e3911caa5f014c044552d84ae1a9aa95c60d0496322aa94c23b0175549e3059525808646d2a91c77d103d548612986a68a5f14bc2c7551f8b9a176c350551d88a212bc35a951ba862201aa8cc65b0441545e25793f8aa2b18240f540bb813602ea98fc0d7263d544e10d8352aa234684223550f8c1a07a2a86c4e30949542e0f78aecaa13103425455078b16128aa82c4070c591a1634285e6aa07436c81f822f222954063d0929ca9ff10146f754fd80ae022a282c4bf07ca14142da51698b721ed48b48352a9f701fc22354f984220cba289c5570a25) (ReplayFast.packedGroup 6 0x349aac7d1fb1f8150fe2d3943ea5db510c3ab85a928424bb2a86d3b705463f5a920d24105ed2a7606180c7019a2a7463986c92a1a24c42c4958eae6305a40b185488ef707e45ff877b23895cbe0fc8d3703ee175c005844cae5b0eac7eb417f804200940bf935ca3df4ffca0487f298ff0e5c8f74173851205ca63ccc7918f620d463f4c79906231e2b95cc6b18de0e7ca7991eeae531ad447d4df99bf220cc4138c7cae4f06b45b257258e9a477ab91c1ad16c15c862fe86fb0d451706026841900ea4eb42e0571f86620b2c15246a58caa1c043524cab994620cc4168ca9263232aab8ecc35106630c2b8dc47524c15c660848475017908560218214ae2f18049845715921e1702a30c54906164f62494c61728c1069630a86371252469413081a4a8c318dca30916eae271c7c0848284ad6b013401785f3082e529407996b48013070404a804d00115c462ad91feae1f03ec13d51e78066479ab86c05502ca0222b85c19107890a4608882908687025c1a1407791b6215403b43fd8e260ff243dc61710f55c2601e9342ae0f150c3ce57058f3a1dd43b782a6ae070b8c9ff57018a0600cc3fdc1110e620ae43fd54f986ba53e2b7fc1ad171523ee47d8dd8adfb4a042c69304adf74b842a456f98f4a2012b40d6811b155bde2b59688a5574aac48e48f18ac223c2457c771115d5bd62b096f38ee220f4540879cade31dac97c420983de0822b77d25b11e55bb66d787c71b91587e02980372c3d1236228848ca5f350e435a891111d2473497c849cab7716ac34f95baadd716a427c921f0eae510c3f8804708f64d0a47dc8fb11d24c82b74c77125fd48e691c91aaadcf030c0ca56e582f2163a9cec77126054c369ce930cadc71d7caf156e1802a02e2902d251240933562d4858e973f2e7c0da8cd4acc705348e9966324855b7e2ba8548adbb20b41d3951cadb7197c22e56d98c021e72b6bc55d25695a462ca84af2d215b562ae844aada711d49f956d189361b52aa2c60d2a8957e62f795f8ad9f05e43da83c106a5085e30c865304c2085a049d1a5231645bc2e18092ad9b14f429885450a6e4e2c216864aa06b409c7f1825f1da53d1e81a8f47040a3a5a81ac1cd040e3a5a43dc87b03e5394e81a84191ca53e6e20c8f9aad971a5441f95baad9317f435056c78b4e0fb424156c595021c8ab61d0ed205a09847f556c1904a2a22b5fc6b304ed5af604c80b88f9b0e5c3e656bb8032007c07350eba1ce43ac36e90e0ad73194464056b789fa0aa25fdc14d03212fe61cd8bfb18120e645fc4bfb872e0e7c5fd56b591b6215403956b3a8163f12643c14f12cd0e6e1cd8c86ad6307fc0b28860ab3b1724ace56af8856016420855df8a924544aef56a182a205341e2522b829648aa55ac7712d421b043628ab48c3f187c9c5915f2d5b15641fd42818c961dd4140512fad5a44bc86986dd21a95ab686b90df0dd64392b55c0fb03214e4e7b0939320115aa63838a80aa6354c488f56a78c3a19548dc534d806a4d341f355138102021401391c92a254dce3469372ad4b1b0c99a551189d61924a888fcaad4701f40438165267d5a863828a80ad3f059c01c80ff2a5d5a76a9d830900515a6e0a694bcad3323a48e691ab0a4a2002b4bc039028122de1d88369116e4d9a723ce4727f14b8e14492e31d295a560b8836729f13fc695b87012389380e701953b1fe10da63d1836929f15a4e3d1836b02e20cb297ec7a125f95a4635a84512862513ab47c695107e583ab46c8852d17163494056898a4a124ab43c4550bcd5a1603181fa956b47e43ce4a81926a1ec46c9496d956a06d454047cd8f4625b43e6568383de0f6446288ab05ed5a06b018910acff0dc41ec567d9a4a3a52b3dd0e91f1e08b481655bb8f5e0e1c3fb429385260d5a347c68f0bcd25c64b895baacf302b405a8026921312bc9fc8909122124361ed890ca38f1ba44374c81a38e024a559c771103d2a564168d931901234627d84fd0b0616144684a6994d22a540378069156529a65348b0aacef18041fd54a588c2105c1f354a184521a92268c6e109121342a4ec5350612428a681ccfb105a340a63cc83318f14b6e3009524a14718ac0ff80610a9116fe16085be9f1b52940ec4f7da5b60f32791c0b71e2f02640c84f11a9365284a4e4eed802a00340454ee39dc6428c78882bd055e3c5a771cee31dda3e3415c8f729ddb0ac415f8f7c9dc73b8c77282b31dd93c468518f11056e3c8a851c2c105760ad48515675802a003404456738dc251aab38c105006e4582b37c16b0882023ab36c5f9058200c40ec4d43805e350c03a566b812a08e406788591115085e0f98007042d58160ac96052cd316340cc55538abe47a40138081088912366ec95530919599e06e84e32c55599602993c6acc70404b30c1750321597e0a780d9032156d6043855f0b4e0fb449d84e72b6a1114096965d815647a2535c1b5036229aa8f9c22d23e5596e0d881b51555596617f82a2acaf08047e95387955e4e1c5555655acaa595c77782b11efd595e15d82af1e3159567c78f25056a4292b29ce8508324342b28c4070891593e305930885b30b64894564d8aba13d2b25c017003a039ab24c00b002e0504a595647851207bc7ea5645854647ec08c816cac8704540bf539f8b2616542cc8bc297db1d049cf41a18342))) (q (ReplayFast.packedGroup 6 0x4dfc51189db137e0c5c50e49bf82e20d7c94b93ab117a209c43297230b3e04940c149a98e8245b24d1c9ed026b04d417d45b3873a5c9a17dc1ab036a26c209ad19b2e725cf48cd89d313464dc43d185bb0ac20534a788135122247342d98e952e7d04d62cb9439026a362c0da84ab1396520ca7641358b2e50e42dd937f036a165c1b083dd00260094010801b13ce275c03d89cb22da1cf409a9203137e0bec4e749a3ae7a16ec8cd89a314c226ac9bf8a251d2a25e448c89a90b3316642c996f29353274ca1c8a3b135212ac25d84b9146e520c55e49a99b1606d4b7949a3ae7a466c4e983dd28865d044d689a30f4a0e744d48d8b12224734a2789949353274c25c8a3713515d064e985bb26fe004c012802100365d040da807aae830f74a218013004a008400d9741036a270aba0c3970a96164c0da94ed13ce1e94b0684ab0966520c4e5573d905a5cf4b9fc1b513cd5cf68cd9739ac264dc60da8992883f0f942a788fb2642058420f4a3793a612cc2558a3726e228eab99c1b713095cae2759370ae4f1e943578804ae470f74b9145b38ed21dd4513839d0b655c8e52a944314915bce1ee8013004a008400d89c32886278ab44c3c324d558860d78a54a33706e48cd535d8f5e4d72aaec54f06e25572522c5590ebe14624e9c9d31489584e0a694ba93a706d44e9535d8b7605e49ae41358ab604d2afcc7750b760564a7855f38b0a15fc2a4517f8c9e17d433c917f28b5528e32d80048d7f15eca5146bd8d7a170c35f557b84920ba2348c5a923fd1a163488684aae717fc140556191862232173c04505ce078a000c0f708360002a79c60d2be54f7e11b8d8892d7165c4b59246a78b58543ce4c2d96de2dc41f28b7495f30504005962095cb2be4572806b18592be6034806d15f14ea63a09388a5db4bb41ee9442a5db1564976535fa78a07a29acd4c1054d4b9e06e86d4a3c316ac92551bdaa763f52701cb671c060e9c5a84e039c0604845b091bd22562d445ab935712f6233c0dc8ac3062255ec5a951bdae722d548de814d136a26dc0908b51078e1ac40cb92a501860374a178b5d16be12e4b4051bd82422d448aa86b112ee23bc0dc8ac32d36030c06e8b5d09721244247851d0ad6158cb065173a4264d5a8a0c4b90d5e5a02701d14116ca2d845b1917309d21a4c4da89b70b5620fc701875924f216343d5895d2d564ca2701ce0321f30c54b9c4e03907e2cdc5b389b5136e16ec0908b552e7215845a883b703de380c1e38f7d0f5e05e406e8d371fa61fc487c8b5d1fee03fc35a84b30f225ccc5ac5173829a5ce28a0cb6516c22d8c5b38b5b107e45cc5a983170eb22b0c2a9914116ba0374271831325ba14d42a285471262128c3ce85770b1255ca8b9c1b9158645cc18a8b54a2e72d9c0dc8ac3029a0484178876b22e62d5c17d8b5d01ba4b728b9c121297a44d45a880dd072a54745ae51418242545c488914116aa44ac5a88b570f4a55828a0c1210ed62d446fcc3b72a390bee1448e9512f224644ba9217075e1daca8b852105f531ee0c8858b241131e64bb88ef264131de3ab87f498eb1b5484b4293a49e05e4abb87b522e63584149839298e7162c24141eb801a07aa09ac1350a3131c63b596dc96cb2d940da8c7a8ae315c46264c6f829a0f1c0c94c6d81464ce20fec1fd28b531ae3d0876b076e4b9a633c3c32a45318e305935e98c346ccb094bf789fe4ea25fac7750a9123d647a835695e716ac8a04a038b3a280a16cc73505b10ba61749408956b051c49e4a9d915644ca54ad17f03ad281601795f8940715342844a018ee22acc9ac881a93ff09f47e148dd9f863b1412f900882434784090831511b904868f081210ac2237646e8af310662bc246ed1e12e4e20ccb91486987ca2372090d1e11bf2208c355812118c220cc63146ab8b722ffca9d81898b0a4c5a090d1e11bf21dc459b882327be0e5409095fb07821ab463c86c9031220cc0d58bf6831331a45fa8c7303de052454e8277113a2264434884d242e062417e856d2d110e3614483651faa0a948fd86ab0e6a3bcc7a182c11fd104868f08df90ee216e459b882318f204844198c6b18de07bc4ff86c90d8a280418c838d29e65cac6334a018d9231d436286c1140628143b891f9156a1e74324870718e212cc7e449ffa3c220cc6fc8a950f6227fc18b81b915e527fe6378c6b071a53cc63b8c6682432cdc4ff8a0118d231ec63681ef06c25cf498b96f30f6204841c68c6518ef0a948de4121862e1d7c16f82e515e231dc779812116c15cf663d8c6d06c228044ff87710d821b24362973d23f222bc3ce82cb0e0e3f0ab9ecc7b18da0d8463485b906320e34632972b9b0a3f0c144827b1faa5a8cb2253dfa3c237e459b88232dd231e49ef88332e7a31b29efc77110361ec4b748ab3140a280c49a91df0f3a1d749ef838d2e56319ab9ec3990ee2206c3d896e9156627fc5008c6918f624d48ef81ef06c21e743ae838d1fb95cb60f7972ca9df3ee47e183211f8147866fc88232e7a227cb9f889f0ac20c5498c926b166e5cdc3b891e1263226d44db8b6116aa2d44a6791e303de2d6c3ce92bf29de1c143838fc8ae7f2d8441a8b62ae7b227cb9dcb612e7306e45615737860e2ffab9ac289209d37e66fc889f2e6a20b45b357359bf2227c5b057339c72112c29b840722a2) (q (ReplayFast.packedGroup 6 0xb966d494f12956365c6c882e50e2e0f5c6d542e59b5217041728d912d320a146c845c19b2253c4b138da90f22368427c86050f1a36aca558121142a36742e096070a6e14b4b488037050a1c649c284431dd95a466ce8da10be214dc2968d190892081c20c969103b232dc43a88352e295a461b68d968b8303bc08480fb020a367c6988d190dde081c2e054ab85be52aaa78cda92d2253c46cb8d9105be559c2c3853b2d325a94788803726760642b52c53b0a5a05b453556998b0e14ec29696ab020a05b44c556919b5204843c68daaad030ab416095671a9559ae3cb8da0acd30c6c1c8535389fa13ec2fe9352ac4f13e401a8a151b3958860788074ac071c0432a86d2abf3040c8b255998c6e1c84acbc41b1b3d5626209841908363674acb8d9eaacf00fcb1854ab8fd652aaa8ec1911e21546e01b84fb09fe025cacc54f9a9e235c41178d5ca9e308c41158da28a5f14b429754d18402533a268c0f308c21342a67c61928ea21fc35d54ada32255148ff53c38c2a00b4103841b2786449aa55c6052c0d52a62e485cb0da1447e802911f040a3abaa52c01b0042038aa4ec41326850d1e0eb8a0721950d161a3834489a34e8c20b918711ee13428f8c8410f161fe23bcc77923e129aea548a6b15aa06ec5315497880e109cb578482a903520484586e92121520636f86e321114d3e0bc934ea8e30fd499e96d8941f4d1c98c49bb941e06d44dd4e9988323a621f4c41907d14bd62f5861512364bd431b54518e1a4e9a7f8c83b1fe15136133966aa86b0f04a1a542d805e589a9f4c02f28a1287e01a8a1ea5db20fc97645f78bee5c029e8ca3d299d4e8e2f994a4a3e717d48f9536f90564dba9aec83f274514162ca8504947f17ec51f429185720a429adc6552e414d2e17f971ea69303f4b69534588b25a928f3c5f723cd29761f08a5ca5fb52ac01252f98076585294ec24b1a45378612b8de0a4e7029cab35247814e53424b1c5a712c53fee9ad80249d4752040124a3d947a0092700d1ad0ba6001262fc02524e52a6e2ad934494bb56240124a43904a317a520c59d248d28fe01a83ea946b1bdca128d8a94670f3c8514a29829a50bc9524a27806e4cea14fc7b7053d289601b809b1c01287e2fd934b03ad286602b9488942344747d982071d55282e02282e103c528260218a1508fe4f449a14a078bea449a169c2d30672046c4aa49fb856a0ae47db43f38b4e0fca4ebd3492131274e7e48f67040641fa4e3c5bb0b1e14ec0c949bf8392003401080a1089926b6b19821f02ee06524d5c76b285926a62fa945a934314ec2c7499f8abe02140b6499b95362a5c4128a98932b2cec0f78b7e9317561ca388abf03722cba28ac831074e4bf2176d1ff05da14524c0c5a926b9241e35a83a7100d0bee9058547246906fe357882b100d04d62ce83711351009601281bf05f6241c09a89810362271a4c0c9072d2206c4a7c4907826a262cb488591930206b44c242fb93a604d401282fb0ffa16ec00985dd0bae173c00d8a2f2256288c50786d903fe1ad44ed81ad134e15840a6969b29e227e40f78fcf062e1e2407f8ea285f7009409a82fb144a28ba17dca5b004b0bec0128591120e5c8cb9f49078b2228942c889d30bba175c52e86cf1ff628642f085e50b9e17742eb91b90b76006c8958a2703fe06e44d68561029a53c44fd81ef0f0e400a2c8c1351466584c0dc899e804b04d401289d68923151ca4e4025804a26c417d849113a620b4257859508a226844d5876b2a361dac4d08591095e16542d886af132a154c0a385b5253a24442b389070802266a4cac591137e154425785950b6a2444474944d01865a6c4ca49bf932a28440d48a08935716448958a0693430e542c884af0b2a4ef493189950186154c2da891111d2580ca2686af133726ac5044591895e165435a88010f421594a8e92f9072a0edc9de80c32c065a0448889bf2a2e15742a995f924c6266a2b2c4af0b2a147c29285b5262646aa248c13513a628a42c8912b143e28945058a430d6a0edc3b5882d0aca201c4bb897911de24642da851d0aa612444d080c32d3516464e984b9146a5cac51f45658b2215942cb935d14814e663b8883d2bf520062ca845128625a6440089110a3e16d24d8c1bb136128ee2ae8448936306d44c249878b2a11443d09398804b06ec01289b1292e261a4d8ca3b004a008400d9669136129868dc89de9477009409a89c70366262a012c025026a275e0da89c693575cac50844218c661082012c2fb13a60f8427d94bf144a5c9c895859907c213eca5f8013004a008400d89ab036a275c4f3807b13760e8c3b587a125f258344e58553295a264a512c7712e464fa490549ab8b3217742f085d70b9e278c5128a132c4226acb0994ad14c25bc451d5727905a20cc53057238ee220f498156918042006cb34c0e72d3558160f78fb894832954520969114c116ce41585b2a6e306e49b845718f4616c42288570a9f35ccc4c954ed873253e2a41c3c32c094d861e1919b82b2065a51cc3c3110a0564b3445058a96141251bd5f91445275e25984b913965cac4ef49b1930206bc4c2419d833a27b44c381b3136116662cc89db0b4a167cb91436b86d631324dfc3dd1472510c51d45998b2e16624d1c58d0fe104d609a89bf26c2268a4dfc1352336269cb098a5b0b76) (ReplayFast.packedGroup 6 0x1ec42c69281054a1ea4468838f1a960a2466b4d4b8b1a4a043d48cd70f661ea43da879f072e0d8c84d88b9102a485c85082f7194a34c613682611d9658f480d4d198f6a1ea4468838f0f6216345d88d19054a2e841cb82892136203c8528d311666352c5f04d5d916a23126a5c1b90b7a06ec8248ad9213a2a1c0818bfa9a631ea4ac64d19ad161ea4ac68b3299c7396c585c20520bd2ac61038f4291a30d6cac1487186ee0d845c0485f89fe5ada31fc3a30c6b484c96f45f79aae38442818e068b8b072427e84fb0cb64a1a1c0d61725e10b9627c85370a5a56fcaba803d08950a3e1838d3683b313f427d935483871b6ca9641279b22049c6ae824b024e35748d48da90386049c5058d5c8387049c6ae81c31a4636820e1cd4b024e35748c28d9d0a06070c29d852d02da14dc29681c30c5e112468c8d9d083213e40b08b0a8387049c6ae803b0b0e161427c85752c2a36a40e18d4b03b2362498591850c120b6c1668d9d1b461fe46cb8d9506aa140c3e385f719c60d9c5b241d9824e092c6ae41c3807613e427f82e102ce04fa093c1271a96234417241279b220b9409381050505049e018863f1b4217c436d81271afe080c30b8dd529e1049e17281271a622864a338da5060e36641378d9905ca28646d286351b5200c431f8da10be2076411485870b0a0bc41808d9506ae044415a81db10d6228448f81c3051e0c742e28d9707020b7c6d587e1071d049e17280f900a618fc6d08ab1024e080c0448d7f03030c54a33412795620b9407c80530112057ca8d803129e221c442f86351b52072c6ca8111056a27c409382df0302365a558c03705c92a2e01e95be8c6b364431a810505c918d60ec8229006218fc6d085f10582076c43a890f1562367431a8d7f0c7e368430b82031b220a0c36d886e8c6b0b9401e81c700ae022c2198d9f151603d431a4a8b89f613fc172803d038e015c01381d909f2546c05691b50b920b9402b85870a7607fc183808903320c445454d438be2080c30b86369563076411480310c7e36842f882c103b621cc3f78d4305c918fe17281d9045213e4a1e8d9d006a17ec31f8ab11a961e446d482c103b621cc3f78d43a36e479c22f841319733bb49d24ab18c7e0b9427c943d1b3a17ec01a81d9045213fc0b38039027e023c1568413087e076c6cf88730fde0f9c2308da304a63642468c4f909fe059c01c813a8c7f0b940ec84f909fe041401b80b3020e367c31f82591b2e23446a581670275234617284f9287a36742fd803503b208a415d818103b621cc3f795890a0646dc8f384bf17ad18fe17284f9287a36742fd803503b208a40e68da304b61184b488d4b0c7e0ab416f81db1b5221cc3f791b68c7f0b9427c943d1b3a1e4465c8da88c6b546c69845c18826023a172c5830a6e15d42968d1905ca565c6cf863f1a6203cc2e086350bfa18046d184831b3a11142308417156118d61728d191a8608046bf8623038e17046c886350e261c1c4684d438b82565c6cf8d190c7e34c4079804d0a6e160c251802d29e22a4c54b88730966556a2e0d5971b3e346431f8d3101e601340168d43082617046a294f08b830b9429685372b2e350c222860103b2364413c85830c7e128c68c858509fa13e429c82010b8235fc31191ed286607ec40d800b0daa46d434586669a8707646c882792b2e367c68c863f1a6203cc02685370b06128c172802d0452161429c87972b32367420b8d43040235fc8f6922d103617f436a8da309a23692accc2e50f2236a42fc863f1a62346401684f90c0259dc916864b008e35fc30e8d4b040236941608f8c8c7f364407d8d1905ca364410c8d7f040200b4a788875109621cc3f795971b3e076411485850b0613f427d84f90a6e0a0c38987071b46369425086670bea4e8cb3996bb0c7e367422f8dbaab2f0b946c8871f050604246c855898f2236a29d3c3112c9118d61418d9085cb34646d082e51b423464016820729e221d448785f11b22076431a8d9f274e369430a86370dba094c6d146358c6a3464016820729e221d448785f11b2207640798d3104a6368c37596290c6e35fc30991aca74f368431a8d19274e03c469853a79b221c346d0863501de34641039597274d18d668c802d040e53c443988530c6a3694ac48075009a013c698945d1afd56261728d188c6b34640168d910be2081ca78887310a621d448795991b3e1854b3595891b461b7431a566b8c2a56646cf80750c6e01343718d312bf236aaaccc41b00ea01340278d311afe46b4a2e86131b4a1b9431b559783b208a422f8475143e3672ac4c4f9082610646ce84732ae953c60ec8229224e17e42f88da90f2236829a9c61d26a5170668c82072cd50b9627c958883b31704b4c96971a3200b417285f91b225a040ec887310ea214c48787971b425c3ca788d31009a565c14286db2b31565e07781092b2e01d2b4cd6a52d315abe0828284ad4b1e5c2e056999b42081c68c96979b22161c29d970f020a5472b48c4f909fe0b74b4b54f18c2a3694385827c94bf0b74ab345c185ca3644a7885c12d221cf429685391b561e7493b87130c86368c3e0870711a2297c52945c185ca1cf46c885850a7215d429687f10b825a4613e8d90ac4f08047c654f19b2209f46c882e50b0a14e440b873d0a5a1c1c3ce542d883250b22e0c7130f39))))) (q (q (q (ReplayFast.packedGroup 6 0x17242e586d899ab13e466a4d39824e37f41338d38ae93138c25157478022008c0a0528589d64a12924d2a924915d1600b800b02815d0e3bd9604ae8320a49fb4f23806e289c791573f843e58ccae0c0a503214d9e3d28211076257049b3573d88a65102b9cc5a90a3507ae110821f0b9607aa0fac6550df607d2b95d72b1ec52176007811b10b95cce00e800f016d5cae836822d2015500e0069402ae4f00e409c57218c7a349ab8fc2a50546176c00e8224ae2b15cc2bf87f0ae0708b47855701808659dab7fd6fd28ba065ab7ac86128dd262695a9602836726cc4fb81b313115bc6add87af04a608ec3f986bf06aa511ca0fc01d283d4ec62c6857b2761210e2ea8842adb31ebcaecc5ab2bb1206e3b8881a95d71dc40d7881a95d32ba41f28aeaada7162440a84a8ad8b0a6439d56b78b4e15648ff41a183422cf2b52c3f90a314b062af92c095f3592c57c52a788a64a9ab4cd1e325795a5e3d488390fed407641d901cac1b0e8cb0656938f6a0d5ab48d3eb03c52a361798c3a94cb29940db8a8c82fb088c923822102fa163ab21c1152c860e140a0568ba25a1d22b40c1b5037629c295ec55d0ee220f495e47cb8cde20c43e54a8d94ca06e40d18a8ca69f0f049a7566b85ae543aa35c6dd28d5585e05080e6ab33157418c82df0f39449e410870b103505862f88207224d01c60b08070ab2f2b542618ad6ab1b2b5c56286b315a156265e281b9159d560e00591b49a8317246a055758b7216dc36a555d8e961ceaaadc0fb278d4a1e3839286aa7332a4651952d9062329256fc1c92a722b7aa78c5a7249550f62ac8548831f016c0c753cb862a561a9aac55d08894a1e07d8282a5031fdc2d580b8995320cc41a8ca8989b20bc626524184b64e4c09051e7a7b604f28dec2891b52314a80dcda915d93b2e7418e850f8239fa193d0c5064e4292723c7b10f66477c9e54e07851236a26d5c00b26010c9e193902c9b530eac0f79240989b130c7238c4c96032c047214295801a0a526d0c5591b4136961ef80251d46529436484a89b43352c3ad879c8c3f187c3254d9d97360a245d54d4b8c0217fc8ff4a1d801e022a0d7c7a9035e28745c781b5198928760d78a1d195f32140da8b68956336945588b8a943b36846ce87b5035e21c43d4838f143a352c6578da5836a365e0cf8c04995f1634966814d0f6a32bc6cb87b30b1a203c0c8965b2c7a597c0fb96c29a971ea43da838f035e21c46ce8caf143a365c6d087b30b1a2e2c558814d1a96203c0c8963d1a6e5b0a6a5cda1035e2e2c6a58ab183562c8250ec8331062208c3da81af1b3a32bc6d087b1054a21c43d4838f0b1a16142dc8cc3171628746588a1b126a1584a9d8c3b115e07bc7ee8fe31f860f14b50965b032203fc13c8e4328122ac26d0c1af1b42368e56381b515fd36860d78d9f83725bfa657c399073e32ba6cec58d2502346618a898a945f218451942f3987a0a2461f41af9a320dc43d487b5071e1ec417981af145e262c6ce8315054a31fc5ce81ab164536764c587b51b330c541e24a2f8f6a2c940d58bac835f0bcc68c83710f521ed41c7858d0b0a16e494081af17262eb441981b915964b342b0880f167e54ec9568b6c835f1ed43d8858d25020a9417981af1a320dc43d4838f145e20cc0dc81bb1b2e366463f92cd159136662c692810f661ed42c285b9101e42941448b6b159229dc2b0814d23a654ec11396c2945f1ed43d8858d25020a941798d1906e21ea41c787b3173a31fc144881521422ddc6988fd503ee34dc18c814f03210bce68c87a90f6a0e3c6cc818505e628ba6ccc7b5036a067c1798c0e945f06b42c6928106e21ec43d987b50b0a16e40da81b1199228b45838a2f155e4b342b0814d101e20548e981912a7630fc648822703de5b0c7e18831020603fc67296c51c8624d4b7a82792e062c065588fe285e706bc68c83710f521ed41c787b10b1a0bcc94082a5035a06d45808c7f259a2c0a580c1ad036206d43da87b10b1a4a0415283710f6616142dc881516025a4c85088b9242e41246cc82f71a622bec551814d2d5536665818c890ac234c48de4b01902a203c3da87b10b1a4a0415283710f6616142dc8289270e28845818a23191215840a6953b23a6089cb618831173e24d4b7a8b01023a3026921816c960330f40b395451f9609e463481cf04223d4a179cd190f521ed41c7898b036a0c541b887b10f6a0a9460583c518fd06be2c681af05e64a044c5439b82462b52179c315035f0e54179839907361ea43da838f1a320dc43d882a518fe06ba1cdc7a90f6a0e3c68c83710f620a941ca82f318fe0e6c2c68b00835f2dac57a81af19112c069668af7964606d460542f39a320dc45808c0915ee36743da87b1054a0e543d4838f0b1a15e40c98195276e151c0a693db0f1a367c17983d51b31367e1ea90a49b3b0e6c3da8b0495ef0e6c3da8af7160b2c940da8c0e95ef2c041ca858d032605343da8af7175633840d78b0495ef0e7c68c87b50f3e0f54aae8af698130e542c68535032630226ccc81f263a3faa604c7b517f12c061cd83950f6a2e4c6048d4b035a2c026a5c58d25990e6e3da839a9a3334646a587a91afd365e40a880d2189365612f82671fcd36467e1826d20c535fe0da819f1845352e68c8d4b0f521ed40da8ce69a9734640da8d190f6a) (q (ReplayFast.packedGroup 6 0xa2c01a927f03e22432447c317046919ce0cf8bfc88cf0d7c1b784668ae3158404386472c8a55742f34467862e32ca1b3c35f06de2bf211aca6b131615c40da81ad10465e9c3d48885046a0c6214dc2111dfd08d63b88823035a5e9c98c87a9134a269c2cf8759046a5ecc1c4960f161e1fd433486550d3615ec1b380dd141e0644aae829b02ae53a21b3c6ad162a1dc458886d30962114474884670f3a238c2ae88e926422c3211acb1515f61ea44428b0326321ab493583950ee24c0c583835f24fa08441b3888f0ce608d2447d3190d9a1d643d489a50ee22c3cbd785ab2aba0b2c3fa436795f6084458a8b11111e2c3c2588366911f1d6457d93190d5a49ac1ca87a924e219a411ac235111e2254a858272af6b176c36957b38d3e49c22b8c1b5131606b42b88b152f662c1c1af97b5162e20e498c8afb2f72049457f97bf0712583cbe0c25320cd5efe93e90b504225ef613e9018af732bec583835f16062bb43bd81ef1fd6488477d57b596062c1cbdc97b4af770374aee57b9872e0d7cbdbd2530b415ed65818b07072e2becbcd8af101662c3abd9c98b0ee216e428087b5078249bc90597b302f244d40ca853b01455ece0d683c1134a269cbda516b81ba45aa2b8c1b50ae156ce31986f68ae306b41e189a70ee205642b897b32b665ed605892a4af6706d45874571836a5ecc0d683c324d605642cf84f7162e2c54583837702e215c458880dd032d108625a8420af670f0c0ac9134af63189c3cc8548814716b40514c27984e5e92bd7c9a7161e1a1c9384b0986be0ddc58457ad8d661272603c36f06ee301abd5cc850e823292bd4c36f06ee3312bd3cb1510622c5a613c8351066309abd2cc2310623082bd1cb9f106a20c466b57a189861bda37ac4c30de95e7e33786f2af3b162498b5695a682038401353ef82ea4ff2997c0d900c9464e1e093bc92971bd44a4894b11d225948c9848e91cf4fbc12d4893812e04321b3c3670ce6084411a888f112622d4473932f2d295d3620386d8adc3002cb704d8fa876363a6fcc76b1bf12bce26d8af328425d32723c6e520bd1dde7238776af3705c42d283689abb584498b432d872e0d6c14483d91aba0cb2bccc1ef1fb54d9e3b59366af2f20fc99457958bbe009abc9c0870c95566e95491a2917f0f0c723888486d3566c45f8368ad2b0eacb4a5791862e5e3e0d78d92af1b0334969578b90524552347c6830d1d5b661c396d8af1334948aa5787870a497abc2c8090a4e15ac249578389b65102076c05f01d95e066478f50aeff12a4012577d8ee22082bbac0ab251551263579448996b48542a44bc3996a2f0a678c83d06262baa65ac1b519e131b61e087b502f215142a1853718da4bca574c08725812b9e5748ae685db0bb465a5771a4e60d12980d30101190bb68c882eca95b0c2c1848c60884315540378420996b4faca56950f2b8927f60e281cb05de32d44fe4a31aee227141bb8a30aee30d841af89e0adcb16ec15382a32bde1ce4b7255cf8d8e573a959d2b31c595dbe0209636996b072c0e28ee291a30dc4468487190e22e3c1af8cb4ae773f2c7618b36aa073a147c7820721c55316bba977101ba4e4c27189310d921b1c36194c500160044bbd82790e021c1c38592f103f60104a8195ab2e765d240d68b19104e2c5aba4cbe3104e2f82b9dc82d106606d45f455ab9a4e1fcaa81c0370162010c223950324fa5ceaa81d5032b5606d40dc9589097e2b32ad5d7492b562d247c790e32edb080c7f5574986e606b47428f8f21c6081c57654c589c60374bb8976d0a8a5d242c49393298a162c62d815912621b241e38194aedb138c06e9393298a072c49886c92eea5dc40c881970b1604e49048f7d2ede0434380870b0d7e5db40da81ad13495dd606e814d1262065c36483151ef95dc606e939309c65ddcbb894c52ef609e4bba814d01ba138c9c997772ee25314bbd82792eea056418c577b806e0432bbcd3b908a65d7abbbc6c912615dc600880dd09c616ecbb8810d049e5dd429d85452e9215dc2c484532b8d5dd6a5e838aaee35dc40ac814d06315dce0dc8990aee303740c894bd032e162c1e392092edf004400c8315011924c606e84e3094a24c42c595fea98b037401393d5298a4ee2bb6c1c5137a27844ec89e5104a5952bb5d74b27f95d3eba782012eb95da62bd8354aecf5d6c83256a39dc20afc7b749718ab6059c4b853cd89f24f34ae35055a01e3d9c115905c9af305acb514d7781361d226b2c2c120a935266a38d63057235da5f7cd651a920ae46bc41a1951a2fbc14481a08d1b1a343499443242a011c95f934282ff00949c985b701ba05fabb2d51507761fcabb1c02d275d5d86115900caebf002c00a80bea75f013c30b93aeaebb396c1158e4caeb708ac15d8efcaeb314c4299862ca7b71ebc1aa539387c24f6a9bed16720323f4c12e90729ea3419c9be8f7089430f7c1f084a100493b0e9c98ec31ed608bc7a84ec3a72608c476157578f221fcabaacb77165e03345e751c3852e470a9f6c09b27d95c1e2989706aea71c945ff8fcaaa335464b0887f6aea31ca430e872cae9f3f0c1158fb8a7b70f7cba48024852b0a5400e800d0b524f6cb9c85572685300600f8c00ae9b1624a2092a8ae97007400780bea7db00dc05f5249827a57249244dfda7fe25bc0f2872527da) (ReplayFast.packedGroup 6 0x119e2c880730a1606b41b381af1b261b24012859f0eda119c39e91e3132e26743a1899888cf06bc6c986c90d5a4af4ad281b515fe2c445868467161d1db62cf876d0e7a06d457f8b030e862c1a3b6c38f0a0204f40da8aff17da15c23a1c1250a3d16462c8898a8de70f846d2459180e6142c30d859106e61bccb47889e8de706b4584461b878633c22c8c0730a161644935961926321d64ad3968f257a42d4b9b889f035a06d457d8b03160e2bb45888b0f161a08440f784ad1f72171e3868fbe8b23142c41e8591035a29ac0da8afb134a2c0c57681ef0b8e1d743a782df0f26477c3558d931f8609e4b08861a8b8f06b40da8aed15f62c0c5838171162e1e8c6d4828703de2694535883d0ee222bc90785310a6a1e6c8e985c71b2616343d98191044e34dc316861b04f21a14392461b835a06d4583927d072208447dd45c7a41e1b145ff86d70c361bcc3e08fd10b8e3fa2379c6f304f21c041c88fe48de753bc7e686850721186e7f58fd30b8f09e41c845919d4616422b8c1ad162d142e41e87712606262a233c12511f50dae2ea97b4846b484498b420d872e0832039c1b500e608d44478f11062a0daa201cde51bce1bac6f5436b8b3e49a40d8965b155e2a8c5569387024a0dbc28f8741157249ac98c973705062a5c0f7958f1de10b161af837719cd01ce0da8072841b0e7c6494073858a03bc11a856102be1dc43fe859f149e292c651836b19ca05c41af8399111e330c09284670f7a49ac41c93190d5a0bcc1e1850b18a62e7c41b81ef0a3e0a244bf897d0e7a1cfc3a182f71b5221443ce88b111661e9c31788831136171c106820b04ee1db430d802d009a100c039450b907249ac6618ce519460f0c629877b173e07bc1448efb23f63f6a233c12506d633941af859f1a1a1d0418a851f173d0dae93482f3833e3082162c1b505890ba61b78870858b08d41b5888f15d60ba42858467058a36643b882e908ce2bacb5094bb035e4c5c2b085b90b3e5a343558571024a0bcc39e874b0eaa1e4443186f3144230f45078cd1114a059caa28fcb04fa225c36986270a9203ec460c5870321225e32a824f112d229651092a102da3334b318633096a3cba44bc6bf2d551bce3c887550e961cf4a5d85610ee216e428f86f3145a283a379cc3f03de225c36986270a923614a5586f2912f1954379cc3f03de1bcc1c588e3114a30fa431cc911912147e1449131272a228c290851f15390bce092968d0ac22bacb5094bb035e4c5c35687710b72167c280879d1d220bccbc9864b2c8a05b4aae88c12e8e283cb53889719a21fc49388cc90aea15ec66781710a92064422883ff0186124c43188ea912f1dc40d7955d0c5e5a3498b86ad15d60e542dc8a0f2d4e1fcc3f89271071615d42bd843b0322030c4c481ef04ee225c44c86391102485c10582f724fe0adc2844989988e2a3462584b1049e413a460c7712aba5a3498b85b9141a32446448a0f2d4e0a2464e87f124e215d42bd8c9b087606442589287209d15c6b4685610d561dc4174846715d65a84a5d81af262e16e46428a1b0cd630ec2b8874b0eaa283c65e87911182047c950816d196e598c31984b51fe9230646086d30c4e15242c396ab1b01230632a86f307162304471cef70dd23be2460cc3b114b059caa2824f1f951bce7f186e91fc915c6b468c850cd6286c2b094bb262e1dc42dc879d1d220bcc32585710caa1b2c3f89271197a15d465d843b0962257c3f9866d849e09f2179c5cb28761b4c3f880dd0af60642162c23506d6223c57582e91b32142c11a836b111e2bac17496a1035e4c5c35683950ac21dc42cf968d0d5619b409288e3058a230466442c587b2231446388cb112a22ac4528639129e1bcc39e82c50a120bcc0f7927e8de71e7431786f30dee19a43f892710af6064406180dd04ee07bc62384b11895238e092859f192223060b883d9118e218e43181828cdb32143358feb23ee3f4a285c23506d6223c17497a9071e142c4188cc5024a33146738ca50ac20c543558c552f460a240f78fd523f63bca285c23506d6223c1748aeb1b3206bc98b8aeb2d4215841c797a9062a474c355866d0dae419c7f5902d04be3b6c06e80d92ab50ba69348afd033e49a4460850b11c652d457581af262e15843b885b9180a27ac4f68c0b024a5cdc5f981ef13121e743a58755141e28ac199838705d21fac6324a2b9f863f8c7798d850dd218cc0b18fe5182a15242039602931307bc57581af262e5cdc2b087710f223a446cb864b13120cc419983872aba499c4b7827d2d4e28aa4c4cfc31de636143f981631311365e0f7936b2876180c199838718cb499c13e8a2ba80a5812285d2690a1628ac57ec36f1b2d28aea5a8aeb035e067c460931718165cdc5f981ef1fd63f4c4f4c38704f9238e0cf97a486d708d44118839111e142c18a88392f52208c336836b19ce331466b839905125a0c62a41f1824a07c21b5c823107219b4bd4836b199232c41cc925314810dae411859f073e0f64463896506d604945208a2b03e10dae4118cb302e20da41b587cd98ca02cc65d466daf52167c6528c8919225eac642828902e21f32335d6351961142ebd4859f24d2067c6bf8c0517fa27a409281f105170c5460541f18e820e7c1ec94f7118a231c337866d0cd622ac4528639058a0b242848a030a16))) (q (ReplayFast.packedGroup 6 0x2c645818b17074e0ddc128c8270c6907c623480bc828b06d4128807303e205141b382f3062a0c5c661836f18ca2e7c4f48ce502e21e948de49e9973e053418b8cc306de319461081b1297a2adc06e8c531a6e1b5468181ef0d6a27a2649c0dd2d3530863b5814d06de0e9c0d894bd156e037467d867387b234944834367828a2c52128c145036a328a0a2c073028a0d9c1288673184206d40cf8c0506de301c145467384a206d4339425186ce05140398251192633a40da8315187620ac0a683c70362065c6688aab155a4eac5574cd1874e20ac06e8c0719a233241ec8d250b6533a664981b5196f0c546748cc70b7615841e38cd905124b349db8587054654ecb968c569927324c41581b5190a32449d58315191109461b38145196e33c40da912b074e20ac68681b12cb609445564d0d8d620e9c415969b01860374686836f180e33441ec88c511d247340df96f71009301e1d3882b180d34363588cb10cd6495c8aa4cf1996e05141b381f100e606d4663912b06de053466c81b1297a2aec06e86d519fe315c69b86b303de27a67e789e91fcd32de0a2836700e6324c0da882b029a32141b78cb70ed60e8c0d894bd15460374666cc9d242606fa65bd14b24c5324e0da8ca686cf0c5c0a2c98b00e6051464981ad036a0d9c58c8afb160e32ce41583a722e5324e0a28073035a06d48958b1915f62bfc5818a2b105609468aa836f242505160f88073035a06d458c8afb10560e9c0a28b0706be45ca0a2c1ad036a2bec35883a710560944581915512ea25dc90b889b15da07bc49e8277028a030ca5e4c838b564cca179c1b505e52c560d681b5162931960da8d0e987b0c545564c3b86be0dbc6594c21836a51ca14cc7af0ede0a64aae4c07af120f62584c54910c25a120f8cb09062a2c2403981f117db2fb4601c1b1036a2ae25f6c1b1036a2aec18b8aab026a2ab2584c1f114d52bf6b3e83d895c70e5c1ec41f195fa07c403989f316122b8c0da8ce7062a0c5c66b93ab19892b8e584807313e62bf40f881b506ee2fb41ce837d062a2b8c18b8cb097db0c5c6598135062a3322584c073161206d46884b0980e627cc57e81f1036a33a40b887a3062e331c196831519b12bf60f8807313e606b40da8b09162e2c64583839d06fa2bfc5718af586262c0a571c39d0c6927f6300864a83e301cc4fe831503e1295e043879725810df641383770b3e1d04641837c949f1e5c22341f193fa067c0da884113e607c46bf8d0d1a22335cb4d8ca501ba34dc62a86b10daa07bc80141f186ee07c45279263072a295c54e8b9f026a0c5c6614a9da426145252bcc89026a0c5c6424a4f981604d418b8c0483e30ddc2cf8cd914ae343c18b8ca703e2331a4fec9fd149744ac4c54a2b874e0e8c57a49fd836a06b44f98b0316322c5c19583a313eb0ddc90949f3a90e2b8c41988271a1d27c61c3939a93d71d8c34c9270933b1dec7f548fd880212b447e4999896a5e324bfc0ff277925f6111800d03cd24d68e28689247522ce762920d201116466c88ec488cf0f040bc83568147004400f80b880e701cc2338561107a1dc42dc8501062e06bc5758d930d921b1418a97370146174400f80110bc65d1c2c8959f2d42218c39e87910ece25f438088b304f24a041ac893492fb178c28085d10ece004400f897f0bc614042e887670e7a5d1c0e481c50022007c00c859f0e5a25f43798359132e02e49f1808b1f9627c44f9874313e9265e083816c90c7072400c879d18be1bec38385750fe20e3c41b88628b230c5c2c84989836a067c4f5497f8d261a5405f497d8022007ca068c008b2306bc6c985e30ba21b140cf859090c707240e283931d8627f2051c07308ce0c5c0d78d93107a2bac18a86c9004a1b142b087710b721404431959f2d42225c3ce873d23c60ba405188b304f224d62cf81b1036a596c55787431559238e36b94652b8122ce13d88b301fe23046bc48b382da4fbcb5541d9966e0484a8140a3871e5a84b9b86c9004a1b1436081af0b7222cc0ec954b0a92238c34b85ad014658ac49a858f2d7a39bc01b8e48926b027422e40a3831a028a471c6052d421aa447184811e461d140b648e3804a58ac0c6812891671cb445986f329221b5c006950e91670884a04973b2cc63c8a44bc315004a158441e87710b7219243c88935115e13f4447c7a70545218e0cf807308ce0c5c0d78d930d92009441e85610ee2218c3ce91e326062bacb9b888f112e502413c8f10912f523c18a8f11180e09e41c981052a0604840da8c0b17fa30140f781cf1e85223e0398467062e20f43b8856110c61e748ba807308ce0c5c41e8771260606bc6c986c90ac2218c3ce948f15d65cdc36285b91f96223c0ec8d791e21223e039883d0ee24c0c2338317035e364c36480250ac2218c3ce91e315d61b04280888f112e0cd439681af0b723c4401284e9020e02bc05485ad08ba48ac2c7963102d9225e98186f30e5a16e444b8f10914b11a423b858e912f13a408380af0b5a5dc4b1894e0911f0e4ca0489231d86499a431c1af1b2620f457586c9004a190c3c886fb0e0e22bc198833f0fe620dc0f28ec316ca04841bb9066906f5dbc12d47a7802e052c99f46f3a2ea096a2c8c83d0ee24e6498186c10de6179c0da89ea88cf06c4039883d0b222bac23383c313151db61af836f1805) (q (ReplayFast.packedGroup 6 0x16a42ac84f90b721dc493593190f5220e4b058da10f3a1fd432a8e9118fa55742f395c902c6457c8ea4c7d866247ea63cc771107a5e3c63c92bc95732ae44188ab698f35c94632c5590eb6190c3ce4c21895a4ba21bec64906f92bc609983f2957b3f747e28fef04920e4a4f8c6b32b15218e4318d0b104e341a4f4d64b22750b0e2ac875f240903ae16180ea920b1c3486d4903906a20cc55e49019092454245ec6c91b2522a602f849f2c2d224627c89630b4e455cb4344558ee648548ab845490cf1dd42ac84f910cd029e4c08385014d0de63ab83792406224223dcdef2989029e3af817909f216ec3d780a70b52510c23d9142914f0c5458948a38d6a31e4a27489f8d6a1594b6e4891a43e510c02385a909f2029c289802311225722289d21f0eae16a427c85bb02f21ebc1bc87f50fe20e1c8cc868d0a2522460a691d30b7605e43d78c932cbe163cbca845c814f1ebc0bc838518b6029a433d69d061d029e2dd85a902f213e43d7858f243e510c02387570ab20e1498d812f26864664ad092150122009c05382cf27b5218e6858d088edb158436287710f3a225cba3886281d720e43d487710b7613e42ac85a90eae487ca2180eb0fea1e748bd82dd22be05341b14743a856490237acb9f194607bc629459f89460092290c66f0de90de62dd81790f5e5baa1b9cce51062339a1b1c1af110a0c62164c5f92c4d0b0e90f87570b5620e43d497b3253e1fd214cc4e719dd08ce8cc86a2841f0d7c57e4183acc253120a2c5ab25ad01ce45e874306c6060c0a28073033e0c54107948f036a1db46028c0f181605c43d282891b5252d2107c315291e0a642cf8d7f107e06d47888c05181604941b7820f0e7a1e4411982c91146229c45589030a12148449e94b484670dbc78881cd039e499c34a827906e6059cba9420f86de1ebc41f89f124f2227c60c81cf041e305432492bf0a860df2107c1250f5e37644808905112222a4433823305860de4107828702de0f341ab437d810e13acb6a4299862a06d4602829906f922f618b836290cb12fc9444743833e01cc0c181b518490d8e0c1898a85330e8c1d48c0a83070514039829906c606c40c1448d874e0e8c6444183862e2bc42468743062a06d42cf8aad155630ec5578125252e05c40c14743891a2bc418b883f029a15842dd8315078e4b340cb93b70af6161c2c680c301ba0a8c3a181b510c91d0e41f874290cb30ec4f4838b113e47bc84d866b1f02073c546448d862e05342b0848d062a06d441f85bb15462ab45558a9710ca0dbc0f796cb070e15d4a9d96f11f85219613d889f15462ab45558a97039e07bca5e8d37117912360bc8af1062e20fc0a685610b7644ac931969b19260e5406181b510ca227c3358bed2d5604940618501250a37f42468c21039e5dac7704c219886312cb948c46891b326464d8c9d080212b42464bed82f21ebc41f92790f222bd6b5597968cd732c465e8c8515ea1dac35a866b113a226444d884d242e25dcbc282fc95eb32f464286b50cd609da578c317107e05342b085bb036a2aec5f68ca7198e44acb4d817918ae336469b81ef10ca227c0e796ab117b37f479f47438d2a09e43a187f090cb20fc34a96cb13e209e42ba87438f061e44ac08549233a1c921b1c29900e61d0c57a81b505d2167c5788d1119ce33140b887a5073a049418a8cd706c6060e45e886503052bc65f689e9062a2bc25f6ccb7194d2bd618b82988e8744ac14c80730e862fb245bc76b120d1d0e0bc8299029a051403992631926597c0fb83950e862bd40da8317116e2bc46628c5519fa329409286b511f633ac04396ab2a212bc6bd4837d15e122de62b8cc71a22336465381ef024a1d0445b82791fa23bc40b395450f223f2a45bd7a9072622da57ac1b519ea0c5c679837d19751d0e14c9263072a05e4b2f81f700e606d418b80b32f520e4c45b8af1024a0df45b28c5519ae32940e781ef0e852bc66628251196122de62b8c7d198e336465381ef039e04943a1cf4314163bca1b3ccd918ae07bc653429ba1a63e141018fe0853305140398367053206d40d6883f0a022c1c1af829b0e8622dc3ac813d15fe04945358af10c922bb457a869504f25602578ca6b0a0204f45878b0d267a0f9478d838b04f23c1a45bc775161e2c1c1af81710b3e4afc586831315fe04946ec890510ce060a3a1c319035a22dc583839d2d1e2bb45788b03134a2c1c57d83c7042207bcb9789ad1f790a6e0d68b0706be14043a18159062604f457f812514d6474c0598afb043e0e2c14d8af08e870d7c2cf8b0318421cf43ac874315fd30862d589a5134e20fc93c858d0f5625745359329016202ac97096aa95eb0e2c44f91ef039e3b922b8c6490aba361a14cc14506ce06b40da912b05310dce1c382791e050a6618c89a5134e05e441f85010eb25a3cbc3838505322bc458793730fe60dcc34092a3242a49dc95f8535161a55241f2905b2d5609ea1b3c07306ce15c445b81ad036a2c5c57f8b07073a0df22b8c36700e615c40d681b515e92016402944f0d5a24c458849e9874e0e7464848b7835a27a22b8c2f1035a29ac0da8571160e2c644d389a5104e05c43b58afb078e22dc95280af24f90d9e1b381ad036a44ac58149e9836a2c621b3c36700e606b40da8b19162e04d457f436780e60c4c0d681b515f6) (ReplayFast.packedGroup 6 0xda62a0922a86cf17f4b53435f875e4b8a179c1c72e5d0bae13394b685d3019c7a342dfa3d2112a16ec93b05d6480a16dc48904da533a14bc297253501e635780791c3d06d627281b52d8d0b1694d819e858716dc3bf85a2851712642a441b588ae24ec1f684e5025a554a0d6c4511841067e0a691d3181105fe7f887191ff505c682c8fc505be0b6c16582dd03de41c47b1904b1e0a0a4433e966c814f0f7c1f0977e80e7029c0cf81b500e60b0c0bf8c1f051606d40cf8bfd13120c5c602836f035a30941628c0f0f4a05c47038bf2858b06d40cf8989062e30141b781ad184a27b40d88c2317fa0bcc14541b18eae487c2d4883f24461ebc34687f0835b27b42b08771107a083c1af8aeb0f3a2fcc5fe8315078a459cb548c0b06624aba0bfc1b5036206b416282e902fe2a8c1b38aaf187a1e940b881b1036a0c5c555836f1c0e2a5a1b3c1b5036205fc551898f131a0ba41b38c03107e144a1b3d12b155a0c5c55582f386de09420bfc2e90ffa0c5c0a681b523a650bc18a82f318760f1c96693b7032e15ec0b7858d01b205fc0138a1b144228b450689f70f4a381a179c14d23a60c54a1782e9062e06d40bc8c932cbe00941798027143628341b78367144209445294367907e0de2179d69b01f24b2a174c31709f216ec2b081b503620ba455d898d131e1dc4b91861b2f1e31e41af86c90d8a223a174c31709f205342dd8561036a50bc18a953b05d230ec48082f32c2603ac1af8a1b14a628b450689f702e21e8c7038a2086bf20f410788ae85e729641e38a5b14510ba60a6942f23a606d40bc926924c65a6cb2f8a5914b6331c1b3802706de04b4965929b01fe326a162ca4712da229c18b8cd3197e31441b78ca1073e07bc1628d0904a2341c1748ce1078e0a24b97950c85d334246288ca103de0534649969b19f2030c35a8bed04ee2f0c44e889908a2213490b84930a4e24f2128c39f04a10b166698c51194207bc65f836f148e29240a685bb0ac25c8c41e978f035e338435586c90d821b143b682891a4e58b41c78fd48587029c0da81ad00e6262c5358b13134e26942ac8afb05860b1458b8757243e510c97685a9107e011c16e8379244649dc952868d24920f1c3ba8c64858b06d40d6898b15f60b0c58c8377104e1e841d38a6b24262012161c559134a269cb91861b107a03ac5838b03162e0b140b887a3041e22bc143901a841f20f43b88c650ebe1d348ef978e814f01cc0cf81b5035a029c1618315036a067c18b820f180a0dbc1798c0b05d230946038bfc85d306d40cf8317041e30146058c7d1846309c174835f181d0ba610782f3036a067c5f9831718fa309c61185b9180a302c1b7898909f215845fe953b073e07bc1ec88c5118e2254455896505ee0a1c174836907e60dcc096817b02390dce5f98bfd03de27b4788837301864c7cb5f8c1a86e72fcc5fe81ef062e06bc7888373262e1e5c2d28333049e3aea2d2cfe71fc61acc3198c1b2aaa30521f9c39313fd0dce4088fd30cda3faa1b4c77125fe1e3455e42e9980a04cc1f98c190f961cf415b82b90a32468476f420f862a0ba43fe814d062e15840da8369285e0dcc1078a3714421232107c1b505d20c5c1b48373029a50bc3fe820f14a22934246c3c72549083e0da8c3b180e083c6484373862e05348e9942f0b7613e42b0817924c6324cb4d965f2a761234061866b06de169468683730ed6452a2d2c7fd0daa009465186f5149a33ec01386b5025a04741988fe686e71234649882b1a1a33321b4c1b503622ab455b8aab06de301c55142e9862a15840da81b105d2296c52c8abb14520f1c0a691d3285e296452d8d0f0b7613e40bc8c932d36597c653953b06ce33fc36a80270d663f3c07f92ca85d30c5c0da814d0b7613e42b0877124d203ac2a482e90c561e7ca17890106e62e7c66b8c8919925e8c2d2817107320f641b488c718d225942d080b3199d0dce18b926901d60e3c174837302e227c43d187cd194646f466149f1994a3314b238c5486e749a41b98ce492030c5c2b082a52c5a59148fd85cd010e219eaf196a48f9b0e5c0b888310f460f6419688c7190a2594bcd85a10f990dceb09926906e628b461f8c91145207bc7f588110f2e3f9c7f186b30c66337c66d80dd2aa91e7e0da81b1155a2aac5578c0315720d7e0b887a306590b0e6828c1f114e0c5c6698cbf06de0b0c6848c0719410b0e18b8cbf06de3144669814d24d233846508171072e0a240f78da905ee1e8c45688b11156341c91f889b118a20e498c877b06520f643568211024209dc06181910af6162c0ba96e51faa093c7e040a7836a06b458a898b14d62c4c4d389a5014e44ac5838afb06be0e641618b19105645ca161c15923a644ac3ba84f90b760f0cb7e91dd2d1a065cbd880d901ba0b0c369890110cd029e4c58b15036a06b4581879f163220ac1d189f115fe083c58380a715f62c5c4fa8514841f0e8c415820e93e306d40d6836f180e2bea3cfc1ad036a2c0c4c58a6b162a2bb4075879f063103ae93780ea8f3f2bec1cf81ef0ebe1dc458b97a706ee16941ec88c5118e232c4558965129e0bdc143920f13e22c3c33785a10f9e2c1c3cf83c124164d3c2338383137e4bc24f8c9a5134e258c9018b0d0c6627c458880dd268e577264dc3311f85187e8af861e98fb510c1ee921f0eae)))) (q (q (ReplayFast.packedGroup 6 0x95c6e34c038b4a3b6a556c41301152aa6aed8b14949311e4064484faca619d650295d317d9032683386750192094c08280bc8d4b06e456843fd862a3252064c6751bc2292486d8e851f1e00b4833867504a602f407780fb1db601341fe84130192438ca81844700ea010c303884f017e1a9448f809b21da0bac81640c99db6436c33a80c90e2647f4876914709122f042618bd087fb19d48338a4921b63a1406483fd176a130c5dd87132a062d02524d0670cea042412980bc94434614868493f83562cc249ccb5b095e2d72496c79121dd221e21891908edb08a40f34675a1d203248338675021203ec08290db1db63a143b6824b253a438c20d918521a2111c2308bb48edb3a147c78939045208b4816809b25e202fc876804309a2434233ad06721d2032405e823b049640b47c7876d27e200dc05c8cb9013a19d486d892d127e438c1018a49110d24fe86d80c9285210b486884a308c22f0425d8a7c925b29bc2628b428ceb300c33a476d817a092c7c7823b205a08a47428939005a436c55689a910d621cc8c588530eda3b6c026823921da1c3427a84132c411db605e822904963e3c4d48875121e21ac8c591a50bea08ec81693f30eda43448768a21042e13d47f5841304322fb487148878be2436c76d80151bea37dc87684a50dca1224133913d128224fc49688870472303c10181cf011659d47f5855f02ca4f6407a83111551303e30a863708263bb2605c489299d3026a1293f69807041401b8df51bee300c87182031fd65c3456e805702d6022c9ec842b16d70c2c2a44675806e0414a94902d045a17d43288c0321c619d4209843321a22dac0eb90ed180b21d44878bec8ceb300c8718037020a54a481686750e1a43b430a94c301163b6c02b8c811fd5300e38f843f0ce92ff6b86808b085610f4a304bf9806e041c68e4bf388c2287a556cf8f1d0a37d46fb950304021c7c7f584f109ea188c3cd8491080a2ab25f6c6dd28f9288636d871f0e1a438c876841928f924e67c78e851bee12ac49c90d100862884a8182012e2e10d42128feb29aa188c248878923b5288602184ab0bea3a1401689a910e621d4429884b121e28845f685c90c02438c20d86f500ea3fac02581fa97db010c7429309236a104c2ab8075009601340278edb1fd608648a7955a944303bc26284cf2a52288433d49399f1e17d4742802d1bea37dc20b84610b46287c3f79503040224e44398feb2ce6076c31190ed09221c1c8b381fb0602018cab9921a96d71db450c8edb1fd6080c049886b03ad2c6620a83e6962318749584a218ca240b233ac10b09e90326064906688b3181c98443fd8836105c871971721a10326588810507fa2d2422c87130191116658883fd04f22d8408490db178a2884874867508c22f8486887af0fee010ca1085a923690ff6588810921b6041407d8bc51bea37dc5ef84c109622ee45e794cd0aee16242c584591632094c1fe8215088d2c6687487f7144d2c562448bd096232c448334b1394f60f944b64b11817a2c445418b7716262c549f880371db602e4065809d260e2f3a58acb1119722c4e5a48b771d0a08ec125902d1f1e540c10087071fd643b48f6826521892c465ef8bc5150602f426390db09ea2c4421f90e304a62f7c5a490e9144e1b743f9875921da45d450c976d1f1d2c461298b4921d2289c3f9824b0f22540a587ce851f1e540c10085fd245a3faa586ca6f158201ac5a04aad8f12152252cc7892145291e5628211158528865868a47155a419c5d6827916c22ddc108902d14422962586ca59160f0c545354b0384022cda57fc0372a5d2bee2f8976295e353245d983a317252af61148284955f2abc5b6839716d52aee55d8399074e2eca55dcb6d073a2df255bd65321c52abe1cc839f1725293652686af0d622dca556ca47175a2f7c5bb8399218a29641e1917317c52aae331963c948f2cbc9e58a4695432a840378a8e94b32e745bb8b4903de3fac5ff8d37124e43b476d8267205903266f09502818f031c0648b7294a70f945d24a4d97ce2df43598bd4949328647f548499092163a523cbf9078a431251bc7712c9a363a516cac50d622b6a186c25b29220c348df4a2797c255f45e247bb8cc61eea510c1592e7d286e77097031df927fe11491430ff2587476149f5ad56262a4f8c0b7013602641a949ed89ba114cad1924a8933045c9fe41b5893206d24d3ce331d3a0adc00149a592ea485c49e498f883641724c6c15907861df4646498988a613749dc9774927704140b64901a0ae0ad47b848af804a03749c992fc914f194c027861904c221fe0f9887f0d710d3e230834e913b50bc92c44ed89f2385c27685489133481c8c841bf874606fa447ce6f03211a3e3478482909b4dbc358956c900312bc40048058dba4bd23e6c405292d0d7e3d2835e8f9712849e947b78b7231b23cfc8d110e11dfe2f5946a89a300bc26843e98bde0fa23b6c10328a10bae37282ea892314ec24846f5840a58a2346c98929c9119e3da8466848b09146bb4161805a058233ec7b72d8919ae3b7955c8b4b03e451345a3805e4e8a24cc55b15e10fce021971a875b137c9a243ab8d8a1b0436480250bcd0e3698c86c10d8a58640128d2686f30c6c1c64377ab52544a0b9c3ad02e50a4e1de829286e70eac90941a5840a06921b7c83d115d) (q (ReplayFast.packedGroup 6 0x416a049c0352482026c049872904fe417483090630dc2038a1a3d717219509fe114905d1ec2418483186e104fd038e05f8bc70086118482d40c981de038a049c0352482026c049804f1ec2418c016834701923b14a3a887d00e3214c05e874901de01c478144418392455cb0e434787e608a47b0906120c600b41a385f50dbe21d4425879103e5024e01a809320c2418c36f8b4a8127024c7e186232ebe07ea064c0fd0179024e06480931f8509fe8bf87c10f224192049cf61006a49048b3830b23da188c0fd806100c6006c005809b2c0208a436d81c9006a024c13f8791062a1fcc4cd92a5131509fe5f58daf23b1024e3c8809283e7418483190650c9e1f0433c40939daa024c3e08ed8819308647e140939dae45fc76a4035812637840f9906701261c040648df51bee3e3c01a827f1d0a28647f5820321c617f4b6691d508821e242a48291806e0414b86427f9f1e195438080670402540c5878feb0c3a08640fed1490da500d604981f320ce03240fe8e8504fe40b450c8feb1f1e094c082823d1db6344c8718617006a588c8b7423d84a616920fecf8f0126032411e8feb03fa0a4486d42db8826192a148c04f005a117c23f90d10bf6105c1f388db10aa03dc03a427f991e024a11ec1f30126419c06486292c06114c0fe945903f507f6524809383e6419c06490e90126438c0e0c5eb08be0a0481681c10ca208f47c78041049609fca9581e3230a43bc86883db05223a1450c8feb0c2e07f2148d18521a208145028feb11a65cdc50582cd11423c948528327052109fe11e8f8f04960a0481685eb05b63a140828a191fd64614868827f0db61c3486d84151252300a16dc23d1f1e092c020845f05b63fac24d90db0dea24ac46a8a051441126e140902d08be11d4868942d04be0d0c76d42db80ce18a4a2e81fb230a3b6c02590d12ca6281401788db10aa01d407780f3120a09fa11ec281205a194422f822d047a3a1450c8feb040628647f58617050240b411686510bd6320476d80532ab6126c86d86eb0cf624dc8be8a0700625a7c792423d8bd6117c0b0887310ea1fbc4258a050cf64344375847521b5024e0f99067047a3fac874929d1f1e024c10082db1d0910e6b3788d685b70414383828281274a747c78281205a08b430e8707250e3b6c049886b1352075c74290d1087227f2140c661147d08f60f9861d20ce1c1c6fa8df717fe07ec0318061050252a43be879b161107ce0f98de1047900d62f8845f08f211fc86d90d1006a2c6211ed0ed047a438c30a8f8f0be207cc83380c908be0b6c816847908fe436c86886e5006a10541f388d30fde247c49782eb0c6e3b6c581950285b7323c0f9423d9f1e0b6c0f990ed20ce032422f8713047a3fac39896c308f211fc86d90d10bd217ec01a8201009e105cb1294628e63419c0f982db0e26196c90080c90b56419c0f994571db643b46fa8df708f211bc1a090db2bb652fc1a28489218a061c595423d8bfa1c4c876845f1bea37dc10c8623245a3b6c2099565004a08f48168267012a11e423f90db21a2122401a85fb07ce234c42b860d1d0a5b3454f8add02a20a02306c04d01e6033a11ec623038e17f4389865b047a4804a4991671a4e0a7a2f4d6af1d090b6ebe081f3a1da419c064845f21d2193c0f9822905b659c481681c1045a3e3c94e952b2616362487190ef230a17a430a90d107b607f650582cd03fa3c9216dc1f3045243b4874864f20ce032422f8e8505b6183481681c100824a7487185eb0c2a46148689653005e2434a9581e321de0b3439890a48c1b3a1487490670192117c8c48feb0c1a438c2f58205230a1dfa306d29d20cd0b6e74281f3045243b4874864f20ce032422f8f8f0bea18347f582011006438c36e877f08ea1f6c86d82db1db5200e876820121d207cc114864f20ce03244018edb04da213c868847521b61b84605484fa1d208a4268971321b5200eb8790668fb7010c1a1460da1d207cc7c7822d205a17d4742822921da032422f860d21c6540c36e8e011db61dfc23a90db2bb61c8c58a477f9d0a213c868460d83e608a4874822d205a026c83382230bba174c2e59495248e072487680c91bea37dc10c91671db6200c0fd815b2a12018c140871f21b6134424490d108fa0d145b9826f218907ce87690e920ce032422f81f321c61dfc49989372316461c3ed8c1f1d0a183481682391db6092c2d2460da7be08dc306860f21de43448db8a0b1e49307e3ed90ed0192117c3bf8937230e281486890671833092c8c247dba1da032422f877f126e45f4499918b20ce3e3c0b08e850fb640b411c8edb1607014caad956529851f6e064845f0efe24dc8be8f8f02c23a1449991a520ce1f6c7f5820328ea3b6c11d85a48fb73e3c0b08e8520ce1f6c51fc23b26c907ce833929d03e507f685291b70e624da20f9d0e921da419c06481f31d0a3e3c2fa845f1bea37dc0829671205a07f476d8239111a212cb37967321b6235e21f8bf9011e1e2464341fd8bea014ca618bf9082610e486d90d12ce600d446b83e683e73e3c2fa90ed01922c0c8168a3f1fd65b0c02782010c3207f40f94a3f805a17d422f82191db608e4444888d22fa461c42581db2ce647cc86d847521a228fc3a0892c9607419c11d8c1916063faa60cd0670476086476d9167060e43141378b50981f) (ReplayFast.packedGroup 6 0x24964f38833124a2a624f3ca97036e2bb2497cf871cfa08047f1492b89f250f2494d0c91cf208147ef49258376315240fc1890b72548c40f85332a752486a6184df2cc9228669b8c672b2119e63278679123617d47c3487987ca218a277d2150c5a101c20584ee90e70864311946f1daa39fc026848901e651323e0c7c11fce3eec1338ebc90af435c812826704c23b4410c8fe08f831f046ca82611dad1f06815826d1d811d0e812822d1f09170e7a1822d1f75085e5a687c116f501c66d790611b6200d42e1807120be1ba410b87f30eb21d5c5ec8b7910ae0c542b08b9f2d3a4abc5a54217806a4184038905f0dd2170c1f540718b8600d4038887300e218742e180350e860fac83080350dda085c82e474390f2170c6d790611b6201c401a92410e864574b7483eb0dda417424a834508ee20d451348798b86418401a88a10b8601c401a892110e71fcc3ac887910e524862e189f30069228682f86e917be21f64168be690af2e3456b813d02463c0a3e0c1ef1741170e830803510fa01c42e186c10d921b1401295ab10ae22843b88035008220149e290650ac21f045f0891f83722b62450c5c3006a01c436286c110fa1b2401295ab10ae417c3a195e917fe3f0ca09886f969220cc5a6485780e200d443e86c9004a190c500886f0d8a1b2401286430d82201442b976e90df21f436286c9004a190c90887710d82490404d879115bd170e0388035114219dc3f9875922ea247c82f87f30eae1ef4920874310de497c31486c71f86504c2e1491f8fe61d6430e886f10e524366208cea90f7504c43d467f8402396a2e1c6db20c249047b089232a4e17d4114905b03ae21d4425890f0cfe19e423085c320ba1c1482f86370826106427781071cb5242e07b8e5a920b03cc76248d7969220b45a7487390e61fca46acb77105a2df2450c9db105a279a43fc021147a02e243ec1c50392490243cc7f30e964dac30e81c90cc229844374873a4821bcc8f7486f83921984ad543eb87d62f923a1d2410cc21d0a436c015001a023242bc2cd2b99214e10d92e0909f03f4396481d954e2a944128aa28fff15743ff80490aba594401d87fe900b07148fc9174900716ecb7d47ffac2a49da3f7d2e1033101c63f79061006a418c36f807117ca0fac01a407180e21fcc3ac91748ff7314c4198c588fdf00d403890610e52085c39245f3963e031c539421787e6416c30195471e0600cc2f980412ede58541669065042e41223bfc61910fd1cfe54196c1150d05ce0a481728e6306bc98b472f862e023a33bd749106620b45f446758cea33d44138cf28ceb20cc4168cf68bd3022c0478561190d0fae4198bde842f140c3e087fa83e7106440241d58a621e72035c06b188906f66f88de30a063542071d18b042d027e311879b14b101c601a807120c2418c36f809f01c606f40ea8fc32826417c0f9872920ba2a145ef84cb09762eecab28bd083e736bc6d88438837b027c830803520c61b7c0838729037a41720eac09f00ae038c01a80371b5e36c4920809b03920224045855f2aca0094013814b2de9038e830803520c61b7c0ea872901c641720eac09f006a490404d85e8813f396c7b0807104023f0c103905f23da41641ea80348127015c01b810717f901c601a807120c2418c72d86df012608a404f81d50e5241742d283ea83ab08a45129240813f00dc91392408127418401a90630dbe3d842fa864f00e2396c090867509421ca482e81f308be02cc33d893722fa075c50381d520b600c4156846d08fa3c0c1f5803720c21b7c6d78db12482026c0e480530126027c82c858f0ffe06bc5f341f3a0c2418c36f8f6103e6417ca14905b08c231220f9d06120c61b7c2fa86150cc6416c0f9892b10de2fb483284132c9d07ce83090630dbe17d44368921140e07cc01891531e0519d601a80711cb600dc83090630dbe193c7b092410136041c05c85f508be11d433d8a9520b5169611485a481270d140494663882a2fca049c0932a9917a601b81070171168ea8d8d1e80e301c4394905d20c2418c37081bc87d72aa476241bd806a038e2de8bde80e301c422f84751ec24184831905b0bea038c82f84190ce9038e01a807108d211dc831845f1ec2418432786df061a168c762847520b60f6c2fa802d037a038c7e1861928ea3e3443c82ad12422354485867707d61cbc39f87bd0a0247d483240e380e2418483180350dbe038c01a924100e211a423b8db11b5e117c7b0906120c6193c36f830d04521dfc31185a30bd211d482d809b2e664bec781866310e61fbc8db90650bfe1104398477f868a5252398d40f103a1ffc5a74663ab7a59b415682b520ca412418094468bd30f7cbbf45a3845236bc6d89241013603f48ad94950b1e0d144f8817929e90c362fa9455135109fe20c8a1e81c713a45a54005ac660014ac88179237d024e0c6830c80e300d4920809304fe01c4250912f20ba3d84830906320be106c01685f517da24ac49788d510a6168c82d8043017603bc9d780751f86013476281c92c660014492805d2392198c180830706a101c6920809b1ec24184831905f005a17d405e80fd1d8a01340718071125d038e30a8bed238e104c20c80e320c9126e20983f884ff00d404982291ec24184831905f290217d48bf89a90f8221d4832890f17da104c20c80e3ac9e))) (q (ReplayFast.packedGroup 6 0x1c7c6d3800b2dc221fc39f80f310ae5aa44f3473f950201cc39f4c7398e61c1c2778283021216f473d4c73a53a38b42fa8e4f0ca20f5409080910432246c4f8888d109619ec22f8c6d2dc2369a636c279154131a6383827c87ab024494e83d523da2bb23bfc26d0c9e1dfa62ec5472ba9314604d8241230131166228e5a989f2374550414382860692482c90520b931160788ec4987b092c0f24c3b83762a5a61bc7a9276530d654b8c21837613ba4d4c9a927821bd2580c41309e92a9e0168d83135129ce0398a72954301cc5bc4a9780e62a12048c09100e301cc0384a93811a2a4602a8966951b00eca8749698c26281a3a9ca971522266c25986c915250eae3a983aa90ff4dac43f959a92531e243cd970d12d217a205bc229016d249608e924291ab041c2de905c911f15ec639467f8cfe3d82422c07315ad2066418883517c1204e03983ea8f9b01cc5a48835169506660a681988d1f01cc43741e780e62352048c03503ce041408480910d1e092c3e681d90fe61e4461187fb80e62d2a3e6cc3b0b862a82347c09104f9186e18b898a8b8716f4277c07317bd10461008e8483cf024414141d9988a1fea0e0d1510c4a204c3674091806a024414081c9038203ec08493930e4607645408c5283b35d5c39141c1812208ec13d41b3986230d44128c36812300d4048824b0082079c2e7952b0fe60d0c0f19185253a07140d98109020a07043b883170f3a282c166898b0a6214d494d80652575070622389fd13ce243449490351842106442241b38122028e125827a81230244383870d014643a47f5902d1f1e438c86d86510c2e08b410181c10cc62cdc64090d104f24fcc76d40a381221c3438386db014603ec0828279125e07645f685c30b7a30c2051c0910e1a1a3c2dc8ffb0d821b2436287710146223c0d9966505223c440c88a6b0af6161c2c58561190e15243e68410836709ec048868f0e0e1c3436086c90d8a3fec051888f016a02b449787711ff616e413d822903665aec07380e92c96016c02f861b2d9e24ac40c84ef0f392066b6a91f910324c8c5468aea836724bc3b889250ac23c440d9879d062e0534107816d032205d40a0488f8d921c1cb7093c7111e00dc65c92b901725af495e8315003a0a4418b8819032206bc57583550789223eb7093c7125e24942b08f11029a223c0b640a3ab96028cad5468f8122314c13d870d0e0e1fcc35f87550d1e02b405a91a30b56314451e85850b121eb42ae872f0f9a2a9cacd86d9003230f495c472f8aba5b548a7974c8d1f3164497829127e254720d2d59b234616ac2e694210b121a3a048c035012203ec08482790f8204845f685bd031301cc5bb409184f6317438f81a52f1e364c3b89399156606242c6872f09ca137c2ae92bd06261d7c1e283172a4e02449e392b927760642397d3192f1e1cbc18b89248e5f1cbc49744ef8ac224920d2c1a513ce2c044fe41a584521b6c3de8c4f0fe61d5c63484e52a4e069401b8921017213bc04e87ad0ccd31a63f987550eae1ef436d9325034a00dc776808b011e21fc940801900aa01642b085850f5a32d262ecc5d2f1e284e18b8a6a941b178c2ef8a131066283262ec7232eae314a62cc07311ad315ea6196652aca4fc201ac0730069314e039867698a3468c3f987570b5616249928482989332a4a964c45906220d462a46e38dc6437436f90de8dc71b8c37490e4861701841858b089883041401b94fc98772a843768c3a8cbf187436a86d12952197c97791b095432a8473d4c3f9fc2409413090d6987b05943c192b498773e247f282011cfd30967f38f8b04023a02611cc2321aa1ba48694c238dda1bbc86e4ae595ca435c36f90d495cb1b9c37690e4954f176431295f300aa553c0444aa19f0a08047f04a679f1608b48154a01954e437c769826f217d24de5728aa114cd24ce4998937231645f448d8a011ea6409c10381d6940328040b08f8b04723aca500d0df04723b4a48dca011d0107ce02e955a834b24bc0f981a5219643348bf8e78834b24bc0eb85fb10ea212c48d8c2321ba10640d24c238cf244fc8154c03980638b25fecc212192106c73c426984d22ff2610c415082e39f25f9ced304063aca524ca5921b9170e2e18a49206a2fcc12f85f11c9e03cc20d9762983f434c7c282071cf52a3649787710786307c7c28f730b7a2a3260fc9250ac2200c6f58de51bce198c6f149fd93fa20cc4138c5684d309a475e825d1d8109a613482631f75302e7168e7f180708b4727413f8226058c09f4bfd9d9a3f7412f902097e73d4c7a1825f1d652fb63a190d497d709bc131902a9633409c13290be923739fc740891b1cf907ce7c48f8b1f0e38b40f98f82962b30dc4168c3089df1fcc3aa80a70f8213bc50bca17105a2832587d0df204e099c7694b01925e24843e04aeda0423e0411690c089df13bcad54aa98ac20c62553caa7040e3a0470e826f1ced2a9e7c58eb304de3e02497c92f16012a969cc8aab262d2a8e0fb81f9002a4a3254fc8172bf6584254ad3991ab9170e2e18fe494b33e1c1169026925f24bc10182051c59069687290dd1f1240a473f8fe50be20692524ca211da92436620890d104e33b2510ceb3045a3b02503c5f1040e37540b04a019c9e08e470e49fd98aa20b462e49f19c9e3a041338e1c93cf52bc652882d1959) (q (ReplayFast.packedGroup 6 0x323c07c84d511ba235461841fd81de07d40bf818f0d92006c37f86fb0e021a046f08c8f0d1e1a0436d86930d2a0484a0e90550b7a311c6258fc31ec2396c2568afa831f006c0fe818f050a135a0c7c1fd050605fc0c7801b26b61954b6481fd03b2378405a826083fb063c0ec801b03fa135c6f0885089af063c42b81d883fb05fc00d88a1031f23dc0fe801b03ea21cc93587710f5216e40bf86550c3a4754369840509ae025c0c744d79bc2135c40c41fd803621cc6f081fd10dd23de00d8de110e621be26a87cc9033323c46e8c33106a30c20fec01b03ea21cc3d4817f0bfa20640fe80f910de285402188f690e7094c13e41fd82fe006c8ea861d0caa21cc0fe91fc90e7006c12388dd10e6313a40ccde1020e206247bd42318ed236603989d890330f543e643eb90320faa450c6552d9202cc9ad487f81f259920c7c18f0f221e6cb6f87f490f7065c4c5487380e620d45bb486f8caa18748ea86d3093e4d52429c1c9089a3df442983c690b7046415146e3a1a639ec20c90c683eb31640fa86e310af1f0426a41e783ce2a82371c1f50dc6006c42b824d04f9215e1428c5910a3041449741f5803607d40bf484b807607a2371c6e30f83378400d47438be221ea2cfc3df07c2167a371c01b02fe1bec38086e28e7f003c151403980724c02371c4d518b105fe0bf8c8f00351a066718fc28cff0534788417f803637840bf467980e620ac41a8be283ab0754316465180e62a0a1a3c479146d08f695b91c482ff08f40bf834703b105fe0bf823d0ca20f5407c84d68ca3237411a44d787aa00dc130c4d507aa36c46d78928847b05fc11e84d704c25c7226bc347047b05fc00d84d50bfa1c4425086790ca2006c0bf84d50e2217f41ea8db10d261a0434a823d11ba4c6401b84a1142e192431e84d7242a15d42bb84a52ebe35e40464651803605fc26a8711094217f432886798cf209867e1900904c2418a33cc9e70c7a28345404651803605fc26a83d50d261a5401b8d210c92022a2f5c6930d2a02f226bc63d2e424baa26acfc309a7504c82f43d58cfe3f0a11ec6930d2a048404b823d01f248f211ec67f2e9e3d0a0bfc01b02fe08f4141827d046a040c07f8c3f094216f41ea81d918b227dc34d893487ab309437384ee847b01cc11e834710dd0e06129970e868f01cc98c88d6847b006c389817f047a24ba14dc25304f505fe3e0817f046b32ac624931903cf20d44158ca682ff006c0f38b152e3a27bc0bf41e780361c6438982350536079c2448bf31d79079e00d87130e320a6c0f385bd193a5e74252428584a60a12185c903157108d67f390df04063e2a00dc01b0069069631488d882a3174c2ee823482873d8472d820720bd024682d841920bd01c64828e5a803701c400d809104f903ce1838a008123024400dc23b00350246048801b028603cc39f41438c520e02079c01b012238045518da7002a087c9278d18819f0c2c6d3401b803640a407980ef020a03ec0848e7f1daa43542de80cf0122042486a85bd020a39fc07d8ed5009a03bc0a1827909de320461141438c5207ec86a975f08be31a486e8c230836135c47b918710a2281486591851f1200b41038074819f013404a90d521ca2b941338489019e216c47c88c309aa134c1758413082e117c1a390dc81e7006c814827b0506092c7c482290122050c383862914321c34a2e90dd03f639fc86a8ed5009605840168207083603cc6a241438db6092c7c482291bd637b404890e5028643743918615140e39fc56e8c4128de519c0a8843d10c106063be877a82871c7c43990d480370f5404881811432006c0a18109184613bc2f587cc82870a0c00dc091030218a48d681810e1a024450c862907aa071c00d827903f207ec00580632ebe5de40a181a51916078c2e586d914720c444c541a5824229646018743083631b4b6a890c8037060438680910c52071c0fc81fb00365b840d28c53061b28e4788418187aa060437184ef061a041461d430d8dc61f34277830d021217ae13e824b0b4716f460f430d8dc630d213fd56105d506061ea8723021202440c0805d012e248469b95431142460c0ac827f03ce316418690df040e3e2a186c3071632081c7a982651f0109fe04881f30b6e34dc8d681c70b46393c740886104fe09941838e7684ff279c3c987f283030f5439181090122215c125827f03022b7213fc2290e461b8c04886790bd61944b70845f08ea1394425830d21be3e2c866820704fd212ebc889368ca302440fb8c671e2117ae114867910965b8422f847503ce0c3486f902b219a17ac32889330cf50c36327887f04ce3b4c1868eb290ff3d4c813830d840e0c32425c2290cf207dc0fd861303ce212c86f8a071f15212e114884b1da6281c759484b97d6099c18390208cf3393c73e891b1d0227c4328888d0c2a212c46186790d721ef43fe89e690af0f5439fc723021209ea36fd4a90daa45248d845c3801634a21eac0910c4651bc048821907aa1b6c36f8c79012208645728e811dae042439f43d587aa048463980910432320442b8ec110fe042413c85c31da121fe141809104323b5c31181c71b4e47b400596e1103e3b3443f826513cd320604882190e0e31e65ff82830212197c636c3151472262a42bc73f021209e463684ef0b7a215a39fc283012208640538623038e) (ReplayFast.packedGroup 6 0x40fa2e3c317131606e453580c500e60e145658389148e2b143ac831315921b8c41f8ac103de1bfc98c80a5257a2544ad3877b159a2b3cb0294e70b8d1bfe0398ac9158a2b2c5618adb078e20b44d693968dc70c4c062838900e62b0c1c28acb148e0d6442288350dc620e405297bc8dc701cc5648acb158a0e6456d83c70ed64d9c426848d82de5b9a052c7a90b7645e4371973f043e02943f389a0818b031437f831700e6247c062c0c5091a21bc2d0487980e6276a439c073173921be062848d062601cc1ac86770c7e2e7242bc07316691a060d58b1c891b0c5c246463580e606ac592448d93160c5c3408317091a01cc4128359037244ac51586351591123618b848d0f1f01cc3a1c1b915950b2e03982ca891b0c5c246898a8d0303140398292891b29acb34831b018a0c4c03981b91322264c057848c8b4301cc5f1459b80e62cba285c07317d10e460398b308707474c4579242859706ec544429383722b6a0b8c07303562cd2062c6810dfe1a04062817100e62eb418b850a82e316840af898b00e61a0406282cb04520d644ec8bad05261ed41e08179173a2ddc9f2839f04fa05c2165cbad07062d82062c68100e60c5c56a8d0100e61a041c8831715aa0c6c41e877106260b2c5eb854f16921e3c5dc81b700de2a0cbbb859b179e03145e2439187221686340807307d70c5c56a439182be0c6c340807306b20e4427783eb14d60c4c5ce8ae3118e25942d080b317891a0618b868113151a3e03981b915ad1a0618b80730d1e0e44b9183eb0e861a04535474380e6247a340c77124161ab41e09723063601cc1ac859703724ef43a18ad701860374338868115a11a3e535822900e6215c039891f062601cc0dc8ac5073220cc2cb877106b22b243478ad7107a5ddc568878f159a21a695594388d1f0e64419859700e62b040f783d9118a231c46688ab12ca246493f85a10b6a48c456784b90d1e2b3242bc1b90e85214678590790a06424a421c1c926da251a40fc4f90ab22c2240ec83d216a2a523c7c6492b310b2e41e87710ebe156463292bd24420b2c3c748198ebe1ffe2ac879c8f8312e43598a348f1f5b8c28c83dd07f200441b74753829a4a6c4cf96948e872b0c1c18aca8dff01cc5f046e3a16a5cfc2a38a9e8d1f48bc56846818972252a034c069161a01b45664675a2560c4c1c746238406392a034c15f00d22c322f5c07317a517160398be48b4701cc599459b81660e4226bc82b243112b63d2832e870301cc4e6430b80e62cb214fc07314f10a160398a6c84cb01cc593426180e629ea11ec63311be108211acd61277907d61038f94836726340ac83c32dfd060603983a907462c8a001ce331c420ad400140c58b3621a2048c3a9163d01c62f88c0502c1017e0168207083635140b04035806a006e02f80710702006a02fc09100be01c407c8aff062a03e457f81c72a36517c142409180be01c4a2e805d038e46b469b8da70b92175c0c08091028627f40ec88bf0e5603f4aa1409180be01c4a2e8d37014e06cc00d805f00e203140c0805d1b4e34dc8d6945d13ce1ffc486828f0626399c8d080908367060402f807128ba27cc147881e8303017c038945d030201746d3868f00be01c4a2e8d3700360314147831327fe1a5411a900920b20994831418f847a19d2079cbfd0dc5031612194a2814f0c1c40f407180be01c402b80f3031e519a038c0f300360a6c25680a7018a03cc02f81c7003607d40388a810616323c459971c80e309840388c8f0e2222cc18581b284c3029c0e3899b103a22cc32d82611b62050c31185fd1b4e459ca1985c50ef200540308b09044e1e3c14f44ad803603cc2568701050512b602f8bff01e607d418a84ad147229920fac0c503e912b600d86ff0df61954062872f121a396c4c7905e818b03cc00d85eb01e6017c00d8283095a4bf40f380c5191e22ca256d26b2e6e06021f4c07315e10d1e1848b6a861737840a1423d90f224320fac0f3003627cc185834700e1063e18a92b881e707d426b801b0e02017c079881f27324c5c2c6830703ee0f1403096aa81e707d426b801b0e02041411e8c8f1bc203cc4f389fd095a0fa2079c1f509ae006c380805f0212041411e8c8f04a637840e3869325da28542238743062a063c60f85a301e61a020c7cb15161e27c40c7841915ce06e46214743aebe07da340cbfd1931135e00d887303e908f6129948483eb006c6f0805f038e07d49c98681191e22cc26b872b020e050c58a823d2e39135e02f81f500361c4431184d68d1f050c62c468183ea006c02f86290dfe135ea37810c83eb006c64784d70d02006c6f0805f0caa18a4369946f03ea050c0ec973724d51a0600d8c8f00be4bf406284d7916608d20b9c76b0f4a05ca0fac5b70c52071c24881f489ab0c5414244ad961e081c4f843e99f163acc1338f52830306048e2428580ae1584b5842618cb6090c304897c83fb04bc4ad41f5a3aa4d4c3c4879b2569063e8668ecf04ce408a0bfc02f07d103160e386550c5252a442185e680bf07d40bf818f0d92031443f801b0dfe1bec0fe93c700be2824223809700164e1438087c109aa41744858752818b05fc00d818f0df61c043e084d503ea323c0fe86c90dfe1b6c46e8a8f186230bc25d8ed121a63e147f080c50e8507f60bf818f00361bec38081fd1bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ab21bccaf116ce2bcc5a98ac30b7229c44db89b502421ef41c981ab163a05349348b5116ae25ac56f8a2907862d543b8881f166e07bc1bc4af195e206e4579c31715852bc65788b5095cf2b9c5384af195e243e45aa4af196a61ff453881ab163a09447014ae79c061a02572c5972a0129c6b408b6089772d744da84bb096624e453895b516b12b7e0398b5e959301cc2e2837117192ae6b3d8ab91f6608bc7ae4ab9845608c48234ab5987228be0398a2e89632a6454f84b1154b01cc5e74a9f80e62f1254cc4b909862a560398bc08ec301cc5d2835b17050fc62d487611a960fc43084a8f8b52555a536c1bb1305299603989dc937b01cc4de49b380e626ca530c1c926f5296675382011ffd291e5c6835b175d28e66be8e0f040e34ba51bd62f212d28d60398b38945f0d6c59f4a2b917641fc84486e1211522ee45d86eb0dca424245dc8bb210125661748e9712b238ca50ec22f1d611d1e3a38ec285ab0b5c16a4a178f8e442a2a9c5530aa22b32506c5511899281e2d3971093572dfc4d58b8c8be758b491482a48197173c2eb85e50bba2982063c5f3018e032c59547518b521d42500c5850afe4e2c95449f780e62e424f8d2a927c127be2ad91a127d6543cb8849eb80e629da4f4c0731591279e375905e905f2ec45d6882f175d22862ae88a093b71ad45e84271876e1ac413849d998225bbcb5f436585120d94852499b83de266a39fc73f26bd273606290e2934326845a44321a1620c8481949a5818a42923e2c7c51d51266e7e9892717fe34dc4cd901893432f8c5f08b9d16ee248456a499ba12e099c76449978b1615ec12b8482931f2c8c0f78b1e92e316a44b8498d85c257124c0cb770d622f7a4bed74502d9259e0fc91672a7617243b996070f39254673596571ee1252e02081e8928f2f2c5f3866f17d11cde39b9536926f07e40fb85d5002e0a9a49ad70d12ce0222035c06b153124ce1db963a92432ad41db937925bd05260a489a522ed246e25c84cf14fd2266a5292fc85ab0b5444c8518921b1954367490b80ce0822482c0171439240e05291c291fb1ad48e7472fad1231f21bec1790b76021c950837d11fa14dc39740bd845202f247ec4eb261d1cbe32485ab09ce4d748a8872e84e309c48aa48fb8d2a4a0413c938e91f315841c687712c3212343ce47d191f61f4447e482984f220a2479c95728fe065a0d4d2a1025a021c0d4814d285e156c8e98a2911e60c1c45c4131810e4a842af814d23a604c40958311117223ca456c8ad033d23de2c584a491eb1e5c7e548f3804e47a499748eda462132431995ac91bf065c97390fa91ab1e1c3cb85490c5639047bc8f41040a38aa45fc0dd18f522ee36e9082917316ec69b88c12a750116aa291a1008a5002456c14d0b7605d494d8191054a03742ea8737070922863b992c6912f13e4a78486f93d24d6242ec6c70d8656aa414c6492b0111ee27192648307138c0c1854502a611ea0c1c0dd23a6060a30fc6010c3d1ee62bd921c846b0f0411a47ab8f5220e428947a78f2e050a3b2c1ef076e3f121bfcbff22ce1c9217dc0c506fe048211ac2fb046a5b3a37fc107124115362a6956a87d720ac1f543b18762468a371c0a526a119ae2cf93d48b8f167c9eb45b1905245022b5c0732b2515a60778a6a8acf20f4552455580e62aea14cc55d0531153ebbc85c28a8301cca75452b81f22bfa290c0a50ec912462a084908a3f02949b94513814a48da177c0a505dd0e4e0528392871702941c5438f814a0e3a22cc47f08b113de3d5866a88ab14e422a448d8c7a225a245c14d132d068615681a0890f198456f442186b6147a20fc01d10b90f3e1e78a2e86f30ab41bc4079896201e21f5c39d15f90ec651e8af2871320d4bd0438589fe1e9a197c205275d0ca63dc88f484db09b4a68425186e2094217ac9810a250b761ad8c7e84eb20bc2904271a4aa586a0d9cd3703ee055c979401b8036419a062c8230035029618b80730b8e2b5468080730b8e2b5413881b300e6171c06280a5178a236443c93192c321bfcb4c86ad179e2f5c20f8bb884e301cc2e380c507122d840d987a9070a2eb441c9319110a42d40c4821110e606245a4827d2e8506ce18b898b062e03142e3838900e62d841c28bad031208445f1839d06b22b545a4831310e60f1c55a81ef115a22c491f889b0762123413840a59426171c03983eb014a03142e3807311b221e44378d00814b284c2e384ef062e01cc06285c715aa0d641c48b61070a2eb40c48cb317c61ea410883990b56236443c898b014a06cc0938873028e12b45e786b3065e2ee427382dd17ae13dc2a7842106520a1c17a94cb118a09d481e86e3205d0bd606287a90b8e236443c882313d61d643b8855d0f3a19ac7488c8284eb16c444a827304ea0bd42434421818a01cc2e3838916c20e145d68211073222ec44d827303de2d22197c5c7018a06240398bcf0d6616c40a3838916c20e145d6821107320d642aa84b508021084194852b065e15a42b6848a8a5716c42b3856b0917122c47688f30a56496c17a8272884301cc2e38bcf11724a542108b48895b114c26e93b9249605dc0ba928a87630ec4256487d8a96154c56946ff818a0e241c286fe90df1d6441f85ab015649e42c687ab016225749708af4909b01cc41a887c8dff4a7c90f46e39022) (q (ReplayFast.packedGroup 6 0x4cb904b0f80264852243c013090d1dde00987768ef3004c3bc4a0f8026283a342c0130d092bfe009966695fb004c9514afb80264b82478c01311e10dbe009836e95eb004cb54437780260dda1b4c01306d12a060098a8095e7004cb0f4af1802650fa371c0130dc52b9e009953e95bf004ca74415b8026056a561c0132391037e00980de953b004c952444d80261132538c013268d297600992a894b7004c8fc495d8026257252ac013248529460098d26947b004c9284a29802648ea511c013242127ee00991588d0f004c34349f9802644da2f3c0130bcd009e009802693cb27947d3822b20812796118822f1eb1277682f8f69046242224e7c0132ee9272e117900c938f5a8c7b049258026059c4924691827204f40238690938701cc59449bd80e6289a4dac1b91581181630295f09363522c58d49afa6fa28d24cad3b722560a9c233494d9b6e25346a6485f9a66366c68a8d3a83174ef44e3818b2269212642f8848932701cc5dc4695a76e0cc494d451b8ee21dd41e343658fe60d5e34a812080f70d5c03d807311b206ac1b281c903960e3c28d89e486cb23640dc8365137a01cc4ca89ca8a37119c4d7448ba702146a1b2c07b13bd0d5e03d89df136a26c44de8357091601cc46c802300220dc44e28139035626bc1b289c313c90d9603981cb1326270441e8364936b26f424581c5039622f24d8c07b137a01cc0e481cb13c226c44da89e4936301cc346912b1382265612889b880f701ec0dc88d880f701cc4d889af06ae20fc4de848b00e6008c008801f038e072c00c899527f6273c4dc807b05125e644d949cf8396072423389c4932b273c1ab883f137a122c03988d90046004400f8019132227944e283150f5e01ec4ca83a30ed626e41ec88c5239a241c4e88c9314d9273e4de848b00e6008c008801f00320c6c1ad899113ca0c541af807a86af26f446c8357139e27724f1c3a7153927761b880730392072c4ee89c5137206ac4d7846713ca301c89589c086af0d5c4efc07313c1273e1ab807313c21a3418d8357091601cc2ef80230022007c0e381cb00320d844de89cf13260e3c03d836505ba0a2440890a11faa34c44dc49cf891626f418d8357039621044e7838f06c9273e46c81b900e6272e4c880730046004400f8019062a01ea4d8c1ab11b10d5e34689b100e607240e589cb13ba27944e281790f5e4f6c1ab8359077a270460389b8939726f44d8848b139601ccbb988d89397250c1ad831b00e6270e18a89c106bf0d7c0b78c6e937701ccbb949b780e626ba4d8c9b100e607240e589c5136b119c34649b1a4d60e5441c848b00e60714011801103960c6c4de89dd06b626d40a089b1071659524dad21f18fa0c54ae449b1891601cc46c80230022007c00c89c30a9606ec1ec8983119a02cc48c93f7070126ae108835d2059122e46c882d106620d441180730392008c00881cb137a27944ee89e1035e265406281b90d1a06ec2de968d13221cbc2338983138215840a0838b138a09e42459734932b07240e28011003e0d641b688fb91f604824c9c77d038e072c1e18159061d26169d88120928701cc4f248f593f6501c77748bdacaa1e34771425b84b63b0c0904733adb20482312c0130caa189495485e70e661fd2457c5c927cd22660398b8c90f306e4563480980e62c822f0c579277d177620680db29b1173e41d872c8b3326545b445418f5e5842087c10f2a821ce43fc43e1a82a438a1efc35d15f90f7606290c4875f01cc5c5427596fe2e045c187a5075e26aa065cc0904e9009650d90070572537a009c013004a032c1ef916b0a81032e44c8013004a0f742f088790b321ef41f0807313be273c06596f30986173c41c907d210e0f9427089ca8b9f202400943e187c2004c1ef94190049166643c85991132004c01283dd0bba173c35088af108227cc03988bd13be273c4f1866f25864424270810b139657ac75548bd913222bc4f988410b9e1774350807313be273c4f1866f212922be45796130a8122be9b888789133004c7518809915e15022f2c55127e9167eb4781208027004c2cf80731325175e20a8e8a8b3f06dc039898489f708c47b844a1835e22f21dbcf5f1ede0ae4770419da0ce4064117909480430f5c062401393620f7c2b080250b6e13ec0098021033a05342a4876926fe26ec5118a5b0bae0edc51e84db14aa167c25087a101861ab440489771136586c4fc45d794b600942db937f1446175c4dd85dd0bc217942e792fd14a2030c8dc827113f10676012889909b62972010d6130339004e00980210171207e12392268d031ea441c8c76897713acaf0437991ea2542090c07316c2048425d838b0d02207c1bc8b6314e206e45798182903f2d7425984b916b2207c5b14939907e1a4c7a5481f8c9215745ab8a71037206ac5618b1d062e021c4a18315029a22e45a98b372b7247ec5aa835b051239047b944bb824224e45b2881f16ce26d40dc8ac3062e12ec18a8b5315be04d45aa49b594e206e40d58ac319262c7240fc1210f6a26d45ae88bd103e2d8a4dac4b916c65c8c3404939936a207c5b189b72c324f4449c49b78f7a2b9a40fc68106f329c425c84c309922d745ad922f16b104860dc837916ca2bc45b38af316a62b0c0d58b1d24d22d5c1c5835b16a2053409085612d1220e45aa8b371172) (ReplayFast.packedGroup 6 0x27cc4c480b2951f0e741d18ccd175926261c9867106ea43b4590884d8c122a3a16ad4ed0165079665b893303d601cc5f08be903ca15ec2d38bdb03722b640a68191018603742d885ea83cb0a5c0f58cb713e601cc5f48933038a2dec35880b3015602c41c98afb109a334c36a94a909ba114c8b593b924124a9c4c481e50a620b52669d09721da0d0ca5e8ca8909b16ec3048a8f0d463854876919902f232a20f5c0b3233e0a5c0f5884d19a618246454cd3814a071435f819d197732ecb554c7396ce00d21a9d3db06a60ef4a2342d585aa463a426ccb7109a32dc499807310562f8a0f5c0b30b560a5c2a081eb18e61fdc643800d25063012639cc110666062a0f5cc73014a07aa14bc041052d33462b0819e999f2e0c3198b3a999b493c4394cc999922f3c25a8bb89993132425c8bb6852f32dc42080b317820a5a663c78d0ff10a5e0e2829703c616ac05287590ff24a642f080fd01561db657d8190852f18243b64155852e05541e34cc5881e32fa661c60f2a8d135e56a8be3173a2e2c26b8bac996f32dc0594cbf961e24aa65ec5ab17821db48d785e1293132ee0ab8153139d32de05584e9038a32dc0208afb032237845e0888e9973479408694bd00aa273a65bccb701b2071465589ce996f467c0594cb599564682149c29317c532ce0dc8acc996330e42414cad958a06e40c44bf78b762fdc0e289ce85ab071451e82d5253532ae17082cd253532a61ba835d1761329e0628df48bdf17bc20c832e99073c3c82b82b921312de60d589c296bf270c0d58a9e96ab20b45ee4b4b80e62f5a59cc7fd12652b5e1ac836d1905276e18a91fa92672d7c4998073074e2de2499cc2109de2d7c4168a9700e606e40d58ad7166215845ab814d062a2d2c5cf8b7911722d540f7893312ee0f1c7be889b1926030c4ed8276845308a459c4ca3845246a2110c229044115061148540846b08a411a4a8f8452472a090ca8f02411d463a8812094c329840904ca184525a423a3c2290e8d265e4cb812096372c6c09048e791ce0482414c8290241327680e8120903b08a440e42fb84520bea64dc2292b393266114927a992308a49f645c38452170a645c22919152a8e1148aa290a7214c0904c37986e0482002c229000907c611481f08fb708a43ed4c8d84524bea220c2290881322611493cc846708a41194c878452474241bc83702411bce3798120990b5ecc0904c83a7660482640c2292b8d18ee114863a98ff08a4bb24c7b84525daa63cc2292e9530061148c008a9f08a42a74c7784525d7a639c2292a3131b6114928498d308a46a04c4f84525a2a3a2c2290e8907ae11481ea82fb08a40be4c4d84525cfa625c2292e65107e114841e989308a4b8f49ad845226b2623c2291e45310e1149494988308a47004a0b8452282a512c22914491a16342812085cf08a4173434384520d0a61dc2292e3108561148214987308a49124c35ab7604824b7c22912dd30ce114940886ef0ddc0904c31845250d2617c22922893096114961c984708a4b084c1f845258ca608c229248d0eee11483ba9813557c0904c0584525452601c2292a7902ee11480ba95cf2b9c0904adf95be04825fec2291b8d2fce1148d2297d708a46b04be784524cea5efc22926152f6611493fe97a708a49e7474984521d22491c22912452f061149184851b0a340904b8d845245e25b5c22922b527e64fc81208d171a2c09046898d12048212bc25702410936126812083bb077409042498492048212cc2590241095612a8120870f0e1c090424184820482125c24b0241093e127812084a7094c0904247848e048205ac0b50241090e1218120847f08fc0904237846e048211dc23b0241087610e812096cf08a489c40ad815a04820f2c22903c9078e11481e284f708a413d427d845209f210fc229043d09e613c81208d2f1a5c09046a784521a9a354c2290d5102fe11480be844b08a411242238452088a34ec69d02411a6e34d812083c3078409041df83be0482351c2290d450e4e1148392871708a41c540a981520482057c0af0241086e10d812096cb5764090469f8d3e04825b1c1592af127c64f8812096c301cc5ec40b3816604825afc07317cd26561b5899496bb03148164b5b87464ed25abc4ef035608360398b5717ce2cc441188390b8a01cc18a9269173e2de41068baf06c20c5c44c82892d061fea5acc7a106e254d25abc7fd00e6208c598814d18422a144208561062e0c543fd8899173e0e8c5bc88b903de1e345aa897512f6485c46782f707b20a1c1578359148e0acc1b681791fa23d34090823727b52d563b580731d2a241c5d78c9317a12d4e78b802696a3049c6d7822b1abd27fe4ff809b04b52ce6082927a966f2eb41448b9c87370e6c5c54b33845e402a596d089045e4042594c0b115392c9e0398a6e81c746940714b21818a43a258ec72d0e4a041c9488fca940319842f34013802628023a8c0130ea127c600989f094c3004c53042c580260b1258dc0132cf104c60098130915b004c456485d80262172421c013108512b600984ac8ea7004c3a948538026214a402c01310091106009844093db004c4f648038026200a3f7c0130fdd2276009889c9313004c4c441b5802606d20d8c0130361067e009819e841f004c107445580261152448c01311212c6600995aa962b))) (q (ReplayFast.packedGroup 6 0x3ca2080c9d302023f2a3b2d0fd1f320b04795472f9f4a44641608f328ddb0b0478c44d780e6029426b451582e62caa1f7c073199106d60b981b509de305c2598c1c836b0fbc0da84b518290fbe26484b918250ebe0b98c2687433f343768fc8836b05cc60d419f814a4b144c54173835605cc439807303460c5456a41738356067c0da80cb074201cc1ac8be302e62eb41c3867717c2484c8bb420b825a009a0cfc1b505e2061403980a500f606bc0d5958729361dc42b083af071e067c043820b1692145427783ef179e2ba452b8647103629c419887910e75145641e82790d5654421f7c07303560e840da949b030a0ebc10586ad17c20d6436d883107b2232c4a780b3144e531c54f420b833e01cc0d58185036a561ca4d83af17c202940d783a101965e3c98b84ef10460624b3f88c5112a295c5e780cd169208260f796be833f01cc0d58185036a561ca4d83af17c20e3c05281af01960e841ac8bb9033e208c41e8b5707de082419a81892cfe231446388c9115623a431c888113322f3c5a4863303de082c17b82b5056e280ca7b8bd7112e289a1f7c83d16ae208c03986ad169201cc5dc835907b218cc465894f2f3e02cc54f419f80e62ee41d78be1071e158405281af10364c5c198818907de1e44b9b8b4903de067c27788310c663ffa0cfc073014a06bc40d833117721dc403d819f04f202cc5eb9471153e0f947e343ef814a06bc98b881b0ac21dc403980cb00f61e741b79737162213bc5a4883103de0ed68028f4f056e3f6a1d7c2f1070e0f1493541b5835606d2187cd6b1ada54ec7a241b5836a1ef41c942098ee24ce20dac1b504120e4a13bc83d1035082606582f1030a01cc052807b04120f141e683310312561c478883904fa1dec5a481cf03de46bc79f420980e649ac5f141b5836a061417887fd079a1dac1d0807306b2561c0c48c0709de158441f82091b6636d4a9d8765169108262b0818901960e8417880731692073c1da81ef1162220c10582090c5e019c13b8bff154634dc69c885f2d3906d60c282f101960d643fe83cd03461dac1d080a5194a2c5c2b081b518aa073c1da81ef116222ac44188c5041608241ec862f00ce208c13b8bff1546259c69b885e84ef07bc06581cf0ac23d14abd8a0b26561e720dac561194a0bc46d98db52a761d9462a40cb814a032c1d7419f841e0dba065c073014a09dc0c2872f071e2e3c2cb8833033e06d444c80cb17060c3c4fb83ef170a261c0dc81bb1b462e1c6498a7487df156427c81790b7601cc052807b06b2480c39e874d22da22445b18b7e861f09dc3978808819702940da889900e609dc0c2872f171e20cc0cf8597071e05e42dd855124622444474830f172206bc1e0877126721ab41f780cb17090fbe27c85a7112e163caca8b86861f02940da889900e61cbc5c78597106648c448891cd0a2a32ba0dac0a500e609dc3978b8f1066165c1c7972313ee1e840da8b85061e2e0c2a884bf0bca58344888b7f11d2493c06181ad170e03744c4430f84ee0294039872f030a2e3c419819f0ab213e42dd807b0c920c3c5c3937509be361c1d68405007a0fbc5878cbf0376200c33580d514e90c3e0528073036a2e143978b8f04ee0e3cb9189f70f4220cc40086b5195d06d603980a50e5e2e3c13b838f2e4627dc0c28833033e05e41c9807b0d2e2bc418781b508ab02cc535430f814a01cc5c3807b04ee06143978b8f1066067c2d3838f02f216ec4b184550f42156427c859706b22e0c2a894390966244cb06896516fe290c0ac83bd0e7a3184187831527b916ce2d986af12ee23bc24e472f84ee16ec0c280a50e5e05e493783870f5e27dc416819f09f216a410a94428e5f02940398b810e5e27dc426883f1329213605280730e5e27dc5c0884d132b226443c8073014a0d6418a83eb16fd21360528277030a1cbc4fb882d033e1d5c2ac85a9071601ec1ab92770fe2163452e8c650372368c3ba8c6e8e5f09dc0c280a500e601ec41c872f033e20d444c88f910f120264ca838e84ef06ac404419f901209dc03980a5033e19ce18a8878833f0294039819f13ee0e3c0528caf10720e2c5bf8b3b049e266a0cfc0a500e601ec3fe81b903762b1c53a8c6f0ac205d49fe819e84ef202403980a5109a19cc1c38b7f171e26544fb81b907460cac5638977029a06ec44d94bd14ea030c06e8caf170e166435a8276932b01cc05283c124c621e24c4c1bb14e919ce03980a506b20e4c5bf926f13ee1dac0dc83a3158e06ec53a8c93195e19cc5c3484da25620260528808905f01cc5c048158cc20892351c0731759189630486a286d74164599906c852f07944c480b303ca32dc0e282970c1219544268a290b561ea4981838b0fea0b8c5ec4297852e02cc1b5807303ca32dc40a83c1071649740f5862504fa419a312c38f018a20bc41a836117c90dae0f28cb70c4a02945f48393071e08fc0bc83c12d260dac06e899484bb41b47e6825d202531ce84990850dd642321b5d24f25e644ec2a282a722d60daa5f4c1e50c4a49bc1c580b286530ca40be462583ca2fa441c81e517d21ea42d581c5186e1fdc7388625260631ca5f4cbe903ca0a5c1e08035195301cc5f0836117592fa60f2898990220a5e0e28b2883d701cc65441e580e632dc49981e50d5a5eec52641e583ca32dc499829703d6) (q (ReplayFast.packedGroup 6 0x3db244fc7e309021a9a44dc4a3094a102c38586d09133208499c8c22831730444d689bf16d6062a03bc419140a00bc03b46f58dea4eb400048799d4239f41178e54905720ac48d84bd179d117606e85db08b921c689a89bf15f520ae48d8a828f4f3e84118910a80cb14ec29b84ff00c916662cc8aec8d533adc51082310d511bde5f686f7045e08c47ab46f7a07608ac7d146c79c4e08bc71b46a9943a3ada339c0bd016e120404c912d0faa08ca32dd04521ca08ac7d7434598220d1410f45b393ca292214ec65b0c121aa210fcc1118460a7410f45af845e3cf22ccc599045e08ac7ca45999eaa08c48184571813632621d8c5710c92137c2ae914f007a4bb41d8924c8a4720fc1d844b5840e35ea1efc82d113d0d9636386c314a10c8e275917084eb20e461b4045956201cc5c58879008a01cc3398b7f096a2e441d1876b06ca0c8c649969b16d22e1c06186b5120e25dc44d961b1675011603984b517220d941918275113219cc5bf882f1d2a1e944b9923f1b3e2b1c637804502de09e4a768b68808b01cc25a867307be0c8c13a889900f6032c0a68c6f23a615ec0ba8a55107e15846688871167601143d344b584ea226441e83df80e62e2c43c84b500e62e2c1918275113219cc5bf807b019615841c1818317222e1c3b583df24be2da4b6e8b8487bf01cc5c884b506ca09d444c867316fe032c4178c6f07be0d5c35f44b580e60c8c5c58b8f03722b1c2b0836504ea226433985bb019616644b38feb18263f4a1b2c0731716208c13a889900f6032c0398833105a03145c78b912e460e341248364864701cc60b427580e609d457841bf8ed606fa13ac073171601cc60a8a7504ea130c26484b9170a2e0c9178b8684eb01cc13a8b91035e20d40a68c1514ea474c03d8323170e16cc06e88bf1226245c0c891e5170618e44a7857b0b0e162c52a84b5095a1ab45c284a91c92103408f889d1bb22e22191c073182a29d413a8b9124d220bc41a85af029a474c5b4867316fe0e7c03d86b30dee157c04392a1023e20ac5c285950aca0c8c6c58b8909f250bc96591e90ee2200a191c4511222247445588e9119e46ac1ec85270a460c8a415c08700f6139cada8b891003152c2c98d8b0f82244c31786392afd1bde3598b83096a25244a988e912325eb42b19230896b333c37b4275906a01cc60a8a7516d205343398b7f00f65e2c4bb897911de24642d98b8718e209d425c8b85297a362c0618b89096a56d45c145b3829a01cc45f8b8b14ae2e0a13ac6af105e01cc5bf882b1d2a25e448c87a50db601ec25c88011b162e145c495b504ea2e0c2b185b2982b01cc60a4c1794ea30560dd8b8a95e32b1c0dc8b8a8ce701cc5c580730ce52b9635a944f12ee25e44778919093a158ca1c4a57a68201ec03981bb0bca29d45c280dd09ba114c8f293b90162009a2f1c5e315e121962a8886483ab1dcc0ea49e3904e278a433c55910cd0f7e1cb83de904b209457240c781de031a47cd42b04b517be01785ee87e31a641f844b5896a4b4a3ddc7390f751cde0e38a56892b072424a45dd80fa1772340c5a90d010c16182873690770c5c03d43838f5220ec40d838d06de4c5c3b8879d0df61fcc19880a505fe23e418c40a1829a0e0a002c0a1000910e60838438891b01ec246423d896a08f23edc7db0475107e27f841e949b29344994a5394a62eaa609c37504f12fc630486030e451c6638c907c97d301740864bd98af25da247fc7a106e223fa5dbc073176d2df6bae8e2896c7049c6d7822f1b8104ee09d82ee9667080c722406981de01cc034406580ca009a58bc37116991eee1a587ba9623357c6d782311b811f16a7c81271bd608b46b347c39d961f0c3e28eae8f871f0c3e38eaa95e3296c33e409180e62bc40488b7c95e30e941d3885695532aa48404aa79cca2a9c7144aa984623d9a553c2311cb5295e04b805d004d290e5618354944f01cc5b84a019b7a36fc2c7466382f20e2a24ac61d140109763d58c7c84930db41ae882e83cf079c627423f892a5b6a0fac7f124e2079e2d48c7a83430c542b0838f0eae1f843c883c50342198c1c7926b181a096451381e7049252340fa8e8b1f2608047f641f59d1e1ba40fa8e8c83cf1b6c6068259291a41cc7e581e7047e0974374906a944f0e3c935893313ee523412a8fca9407081472e49f784f23c42331c0a503ee053c4be41a1862a0e3c1e2926b181a519c0b380a5151a1e441c787e10eae0c54b168259019649acab78f11010e020c99181a11fae42b48538f752156080c3318107215106867888259019606844fb8f951e8a3e4ca0586e904f224ca4fbc2b51e4e080c77a499b809e2a9a4ccc315132b2aa43ce408d882602324c4c16302d221824c3cfcb02ce0c6249bc1bb1691240683d82b7209923d647a82031e120ad482848f59f820ad477848319f9627f2404c83d0eed0ede1db87358e6a3c0415b8f0c8e6b0ad46b242d390622022168c2d10e6a0b4c9a5819291e30c0449b48cb8ac205b2442c1af1109232602e93d89107032c05288831bb522c67b89099056e415a44bc0a506312246aba8bf0910735ec15b8e1890bf20d45e344978b6e125a151cddd1afa0adc70d411b814a0ce408d82a2909b240478746ed91ea3dfc37690ba906320c47cb82b91ee920c616082b5215d20267898ee7056e) (ReplayFast.packedGroup 6 0x1f5c3f380bd0716320419b8331006e53749318ea9021210642238c3a8003057c3f087e501961f5c70887e71c2644b43cb911b03a2074c0e7845f114a444c20a83e711b621540008ea9006e02dc052807b020a03e4043838b197230ea0dac1b5057242e415a8f3885730b0415b8f14836b3ec477582b91ef5044e53c87e50fae1f9c3f087970196297c1a18dd7180a29e43cb87e10fce1f5c3f2834314be032c6eb874501de313c22f912d071600fc052807b036a29d44529443027a057c0898925039e306c15b90b717da42ca60dd11b1836441a53ac0a502f25824b88964282273e7c7d380ef0716029403d89ed08be032c6eb84830b16510c09e814102be05a44928e37088e4fa453a94ad022506d61c587e714be1f5c06587e514f21f843cb83431bae1d1401f80a500f6313c4f6912d042a11d40bc96092c8656d463281b51f45319606587e514f21f8463281b5907e06d2632cf77056e444a61dc17304c90d0e1c5803f14be029424c8c5523d60ce4198850d24c608546fd8f110a7a382c6e183431876041469f8e09089634ac0c3841b04c9318619b838a98ab029424c971123d5306e9f48ea897db4fa47394b8182e60c2a53cc0a5233d18fe0918c1a8bbb2e4c59f81ab164a06ec53c81b9159605348e982f1138a2db45578561062e22e40d78b810c7e037445f85dd17f62e94456857b0b0e047c10584ad17564b945d34b81938a20d44198baf07062ec231fcba903de06e4565856103562c9418b8771029a16ec5c083d906b218fc3cf8249175e1a0441c827509721acc5d58d8d174e362c2a4845112220ffc8ca4b81975206ec53c81ab164a06e456583171702315446288cd1156246493f94390b6a545c5d284b9174e021c5d78cb7016620f42468bec98ab01cc62a8bab0b261a8a62ac2f100e61a8c2cb825d176131460dc89e895f34ff408a912523c22be2105c13304150b1e0658359058e4ddc9c44c378c02475a613c30526552bb60398aec82a7054c0a691e69387166c26189c298474edc4c54c1da2560e2a60dc1b917ad305ea46898f80e605cc4c74c1585fe51e2415c0731055304e42281b909dd303e59b90568843032c6058b3d167e2d1c2c984208227005c27f811327b1302e0398b48980b310c2a0832986660cdc19e832897ef0c5c5fac1cb0022008c09d475b8ebe01ec3a6875b197e103c2f3406380c601845fa953a855f0abc7cb82b31ee90abe15e82af215d2e3e5c78e2d1c760acc7154b8f971e39d415e8e6c971f0abc15b8e82821f450c0874b7f838a072412d498993122e3a599d5690b1d2c365998b7e955336ccb4e8fc490df2aa482e446790de119a142c1bb0509299e41e8ab280d301a41b9826100e601bc586465b8cb6299c11782311eb52fb60e78af097bf1ebc61246c798161b1c118822b1cad0f4e1e980c4970f0c4c0224b83862e01121f0c3e114f62bc41158b8685bf157c16f45af970629d42d786c6972343a486d90d11db65ad47424b8f881e53625c5c341079230347cc83dd045640ca5c4c36d00892e162ae8b84970f410c1038e5896672ccc7f682011d152cce1038b32970b1e74a828a5a970708c411581cd0b66081c72b45af840a16ba5bfcf931e8a08147174285950e0a14544493780e629bc039893694cf299c32d4b69808232f2578cfad1e9e081471e4999814a01ec1c981b107150b2e03d8b0f133105160dd814505952bb60a28a88958f4cac4ca4ab183720dca53dd2b3040e080c7214a759e923e9c1028e3694c70c6c8fd4a57813602fa328c65105630ac46a782bb1ac50ac615882af1a8d27ae1b8835b19b9234e47c86618cc2195412d4753862e06ba328cdd11ace0ad46a8463f80f60e0c3cf43db86c229e21b9c07314c50b9e0298026850b29ac18a8317008a01cc53b817f065625ec46783a32cfd05163288073028a06e4531414586e6194403981ab050a05148958a76828b01cc0a28a8702fe0d6431f41458ca20dcc0d582852256032c0398a7707461dac1b983870f5e05fc32881ab050a05e41ac87fd14e6301c1ec8933118a23348e68919100e241c3568a7f028a29f42f28261164e09ec0e781ef0abe05340bc80a500f6498c5fd83310ea60b9c45c8f3e86e70a7c583835902fe27ac74a837314e505fe039882d150500ce03995af04c900261ed803302fe0024469452d8a5a468418b84f90a5a295c98a452d94f60b8453d82e30a5a2ac46e4452d94ea14dc296929d0496112408280bc95632b1c53d80a5129a2bb40528daf0b0a13e42ba82570ff237043e38ab095db37845b14ac794ea509a558c07317b529ee29b852d2ace29ec94e824b17be112253dc0410a6e14b4b1f85370a5a58e4221810714ea02f412a938322ea16142ba87f909f235346d78dc12dda25346e482bf198129d653d919f14ea11e40528a7b09ca139c55e8c5116c529ee0e284f909fe2c6c52b94b305c2592253ac5830a6e15d42968483088a303c2214a578b0e16142c1853b0aea29ac4c5819101b22fda525c07315a52926525838a9443161c29d8f1114d6064462394e1012e323250ec0c521dd13162628bb5099629f2262c4c5097e29ea17dccfd05f62f3a502cf5120aa1bbca0e49bf85de3b8c02243038f361524181885a935b3014658491b8dca405448d90628467227c8cc823329421f54094491b8456)))) (q (q (ReplayFast.packedGroup 6 0x294152807b0706032c2bd8c6f181a0f248d782d30baf261ca46447b870e029403d85610706000418a8c6f0792303493b827904b20e1439684e30e4a0a94b8a80cb21ee1b6405285cb03d2523401d8a0315510e161c38001062a02941528259105209e4b8a807b0ac20e0c93b878912ba190c2bd85a90bce31bc60683c908f60e1456f80cb014a002cba2963705a511ee361847a81a727cc41196e924d60e3c411926b2dd20314518882315661a142eb80d30d8a206c32e877714b62baa3bbc77115665ba43bb88d30e0e09e43ce856114d51dde0e2877703be2baa342d26b102620d441196e924d60e3c93588232dd232a406245d79046206c3d88ab324d65ba41c780d3071e03145188ca90bae01cc419883517c9175e362868481a70314411926b2dd207aa068c0d11d1243c420c90f481a30344743841b21e5034620b85d6800f034400380d28faf080c7e6418b8316043233ac2071ed519ce2e58c8a8b87403c117905c8aa708bc77e451593ce417226bd065212608bc80b44ad85de01ea233c0410c1219ca01cc13d240600e222ec07316990f9e646816c85f30be4849434385823c0a19ec7b518490ca65c6884904410be67b7823120c90a2e2db828a857305cc2cd422d84023ff2000c001071e08b40cf426b98d62ee212ac1b905262b145688df913d108b603980cb045a05cc00083151646168c4118255166a0604195897b119e59fa12ac22d1e221e5c000831502e62cbc2d18597104620f459889b102e62c8c5978359163e263c1cf83d9118a2334455891924fe48c42da8c3b09722ba428a422d845a06240008be1071e032c18a887304aa0f041288be284ab000411fd263071d08b6000838f047e08b4122c179029a029403d965f23a6498c44e8331124908b611f822d0002053414285bb00020e3c05281af107a1dc41e09193104224ac454849f08cd08fe116856100020e3c052807b01960d64411823f24d2324c931839506620b1408f824516ea2e6c5ed825117b909161ec88c5118e473431c93a917422dec28588b70bd508fe9348284845b000433a41458d460e640c440018002093c0a241e7907e24ca0a2c14514d6051411681e700e600041c380a500f60d6441180a9015e02cc0ad883f1266262c1499589153a0e5411f86a31302484cb7c423f80e606e45658ac5145a5be41ef897915a2246445f85532e8108b60f38001014a01ec53580af13160f0c54e41e794d600040b98387015e20fc41c893309ae079c039822c83cf029403d8244828b20e40f3831500e605cc42b823f028a00041c38bb301962e8c144814d0b760954052807b18de02a42c3811b02ea29545a7856111a9079e0b9807300020e1c0f38b25062a09aa0f3c315073a08fc0b98073000209543cb80cb104609ac59182891d2a3c444ba89790166485c48c8b5f05ee17940f68c3b010e079a135c23f00020e1c052807b03762bb40578245878e2a7211fc17300e600041c380cb06b2208c3518be3165e0c541af8872845b06e455f4229a6ae2b1210ac17300e60d6459a8b1f180e2c8a0e9c073036b1d0c5d6418b97d61c9a012c359031221cc6038be2800302948cf838b0452062c00087e50fae1f9c3f08797045a074c4c58025007e297c052807b036a0cf412289ed042a059c0868923114a13a46ba85b91ade1b7449942158b4a0be40f341b5804a262c52f826b02ce06d40f3cfcb2919074e3cb87e10fce1f5c3f2818b04520e2c1168025007e297c052807b0b76198c8958a9d03ce44b410a83c1095a2bec0398f7d2886030c09e81691192261c5a48b4f168e2d1441f85b116ad009606581d30b761a5411f80251a920ca211fd12b014a01ec19896e5054e4ef4594809d08b9074e4c58517047e169497b94e10572074c19b82151436537c7b2850317010ae61db80ca847f032c11f80251a922fbc194423f9316029403d81d3066e0cc41358a1b29be08fc03e80871702140c7b28215264e13fc4e7423fae56262c08694e126562294896858f047e4ce4048422d907e09f2114c7d70716065419a8a21017a170c7888a6b23c24f1c5fd418b8fc21f94000818b0fce1f5c11681cd01960ae4630812704f609aca6f874504510ae60e680cb0572026c646833984f60eda15cc0cb04f60ae2114c2c11435062e000822d0196073c0e687e50fae1f9c3f0838b0316074c19b812704520e2c19880fb277a52320c5c38b0196073c3f287e103160ae407d819f2d36523215cc1cd0571062e1c580cb039e062a15cd007056e537a114c26b29be08541608c551df9062e3f38333031652320e8d263291906d60b4969c832b3c44089d26314d5000653c87e50fae1f9c3f081130002032c7d88eeb1ae235cc0da81d30716085419897391f3e140c0b9830b1ed64ef407d827a80031f843f28a790196044c0da81d30fae1f9c3cb80010582355c79a8d59225a0e2c10a833706623cb450d822904f6389408480fb0832111c0ca8c3a8003032c3f087e514f2044c0da800103a2029403d838b14d6262c1988b2883a3032c0da838b017a262c19b8331277a03eca6e40018fc21f9406581131c26384453c81b503a61f5c3f38001042a0742000c7e70fae1f943f08e1114f2032c08981b503a6384c2c7800108da441a0e9c339071507463f087e5220e032c0898e130f2e446c7088a79036a) (q (ReplayFast.packedGroup 6 0x65408f95450716046c13c82f3130e063a0cac561014a01ec0ca81a1814a01ec0508125071a0c542b08387186606c416281a10196073c1e68091131e0c3a0d8c0a501420e1c619807b071a1e443ab831502ce058cba281f70342261c0d881792d5506c61e6817316190686052807b01420e3462c80a500f6028451a8c0b071a1d5c18a948d24c6324c1be8073072a2d045a78b3d168e2d142a8876b0b2612cc47e412581421f643f587ed0eae1e4418a80a500f60004092893303420e1c1698c3303625d14a01827d03ee297c9fe803f0e92261c08a89ed11221b544528a2a83630b4c0d841d1839e52320d8c001019609f442641a181421584052807b034255140ca41a181420c5409283c70eae1e4439e80010342047c0b382d3031e0fa474741a18ac2029403d8195858a046a092c0a10e961d543f587570f221e0c18a873d0ac2029403d80cb06b216e498c926b141e5cdc1ca8125078a0b1408f954502ce063c03981950bba06841448b9b173e4e2441a9570834300047208f7f058e3dec7bc86e916c10656065887303122cdc0f78e411e81063e0398420824b1f643f587ed014a01ec19a8333070e30cc13e9007024a163caef912d029e052c4e796da824b032c52f8a1b056a357a08dc0a107160682050c18f291a02840c78315131d0286092811b235e0c5405080010196220c151809f076902860c780a1075e046c0d8418f8002028408d91af0726032c0c7824f1161063e0508001071e4e7462941258142000418a80a5132a1dc4629856100020c5405091af023602944ca87730ee2049429f80cb0dda059c4b382b9126d04961c780010196314c376811f02ce0494605948d08ba498c12280730b2e0e545a388ff169d04960fc82b8823746bc050839304b20e3c00083150ac2029419896e902362654b828305002e04940c79263032a27cc4fe82791639065600080cb02e61d920c7c905184d0496050838f066207440008315014a046c4ca8087184d046e050838f00020cc4b7480a5062a57bc08d91af07260494069818f02ce4b340ca81731c090656a468001013e093c4a8418f819646bc050838f0662049406980010eca5ba418a82ca824b02841c783310726049413c8195071d049632480a1062a0e4c2b080a5024a010cb8b967708da481c059847d025a5b94788412581420e3c19b91af0ac2000419896e9014a0c54af78125231a47fc2b9809f02ce314c1bc89ae824b02841c9838f04b219240528001062a57bc198833b0236158403d8125015a02cc05a87891e2216ec0a692f3100622940fa4125814a02841c791af0932192400083312dd20c5400080cb024a1d94165838e824b032c33b8863031e049478341f5a33a1ca20e8c23f1e2106c605080a500f615841b78c52814346bc0508001019606c41c381f503a2073c13e8f708597498c0b9c1730302215a0e8c1f503620e1c05081d10002032c198827d116107d605087cd03620e1c3d780a100020c542b080a500f6032c16586792dd21dc498c83310f3a09f427b83b706ce07d2165c0cb070e073c0008933173e5ba498c973704fa414c55041b1814219b40d880a105960b4e33c893285970e2c12c80010f521fc42ba93190ac21dc43ce861d01420c5406580a505960b4c39a82a510b617342ed91b1256a1b4a169c2cb0716096400087a90fe215d498c85610ee21e7430e8c8524d65cdc18a80a504ba0bb4b8a81b10142032c0b1816713b6500c61b8549120217ec169843b224a03bc1818fcd12be38fc1d085bd069d0c0e0398303173a2ddc0f78c0a860720d42de87fb04023982169d26b06064c62165c38b04b200043d487f10aea321498c926b0ac21dc43ce831504ba0bb4b8a81b101420b2c0b1854905a6191c181d19d2e150b4e30e8c371eca46c421d916300e6217c54f42cb9ede187406580a5076e3b84152885b0b9a30dc8d88f650876140c8b18bc283630e2c12781b0857300040658af1223e0adc72041b18002032c458800104b25c5418a88830142158406580a5054a1ce44ed85cd0baa176c3b78c8505960c0c851864b080a10b421489510e5e302c54c87fa81430c542b080a500f60e0c050838b05a5028600087af24f2029403d81b1070e46bc05085610706032c05e8c7b18f23344376833101221d92050c07300020e141c587af24f2029403d8561070649dc18a80a1132a151c3b78afd05da0ae419c872d017a03f4b4d4339ad5609ea15cc2b902e620b442b40a181960e14052807b0ac20e0c46b81cf00020e2c3d7927913320c544b786491b76028415c8c3b16aa0ae419c8b5f07ca3d9219cc71f079a02442de8f90814300041c587af24f22664052896f00f615841c18c7b0cc605341c580a500f6032c966816d0d2a02841988338870b029403d856107060c541c382d3878e00041698259259a0bb62bd89a285a73c441c380a500f615841c18315019609e416984f702361cfc4ed8c6f181a0f247b1907105823c12169c0a500f602cc0008259105209e41c3856107060c5406582a505a60e14ba28a9b0b520bb42c68c6f181a0f2493a438585a601f40008385062a029456342d3800209e412c8385070e0c5405282a500f615841c19277019607fc32e87f10b1a31bc60683c90d0a11ec1694685814a52348d789868cbb000418a856124ee07fc13c8385070e) (ReplayFast.packedGroup 6 0x205417c85e3008a0af47b840cf80022ae43f986ad0e52041407d8c11019e3ecc8918eab057a011412783131545033e35684a504623edc7d28eb90f8e08b2035c00117e61b6c06290db15723e3c6fb801b0e0e041407d8a3f21da3a1476d864d091209b47f580cf154501a600087970c9201a4383871f04f6041407d806b164203147428edb21da436c268970121a101ae000879700d21c1c5f9863d04f603ec082802103ea01ac1bd87c3008a0c4c0fc824f04621f1c7db424f9f66448c76e9001005a0b22035c0010f2e2fcc03487070e3e09ec07d806b004207d460884a50fe6093c76e822d2229093e1188fa51d7208b624485ea83eb3ed4118912080430004010406b8002008455c406980022fcc324825b0136093c64c8aa700d60c54034406b80022fcc12d809b03ea26fc1278c4b04b2503c3218c99154e02f405b80430c7a110458882f91a2e1e5c3f987890c9208941a488a50e5219845f584950bc60114116806a84b30bfc19f82258556176c112424f80022fcc0fa89bf04b618f4321809b08822dfc3c4825905fe0cfc24382251892307c54085db049e4794155425980021e5c5f9825b013609fc0fa89bf0c7a190c2208b111a2e1fcc12c872909d216b4939858f0692310a12cc0010f2e2fcc12d809b04fe18f432184411622345c40a834904d6096213fc4e317a509ae0008bf304b6345c5888c430c86026c5bf87890f361e5c27480b10e522fac24a82a1004e2a440864259800216b4599424f8002096c1898c15181a503a035c00114d21d0403581cf138d01ae0358aee845b00040af822d06da2e42116c00107a507d6000803f17e6096c31e8643013611043c487970e8e1d2427487290cc2125440a85e309321cea0eac00113f60d340bc83cc836359d464c418f9d4a08b47d54173840a1bd20abd32102a74c4c2f2413995f652f2092c139140e050208dc037012e0b9a065d6bd27e22fea052c10504f5028613382390912558435e401384fe08e2000c0a1131600040528013110a032a012c025211d032e05280a10631009684a86dd212d004e08d80a50142032c2ac8013071e487c3ab869123ca028453580a50142032c2ac8013071e487c3ab869102364edc2d481531b56000427c85bb01ba146c62f81248027046c89581570002046c052807b01960bd41c9825918a6004c03980a114d60a4cac480dd004a09544998be1179e2ddc5ce882904d5055e000811b014a01ec06582f5072605e405091e50322055c53580a50361004e065811b00260e4c0598172804b01cc1ac8025123e0a4c0dc89e31589004e4b185a70ab213e42dd80a500f6000417a921f0eae0e2c0a98c850f5a29740098cbf10c2189c0ea4173814229aa065c17305a6028408d807303ea093c0dc80a114d602840528319031e01cc60e80cb024602940008259016620a45e28bb90fa2060c5e7424f80e62b544168ada83eb2d545eb4173814205cc052813d0002225c0c78f0e82e7029403980a1027a093c56a8ad310fa164c05280a10632032c1ac811b00e6028456a8a6b000244ac524818f0aaa09641ec88c5119a41cc8e6891905fe05cc2da8c83126612ac3c881f4849f18fc06542458baa173452e8b64847f41747239062845317442ef86a116fd08562999336817711d402180ba83bb1dd4ab141a180e629320cfc2ab054e086c0ee8026832b3e6c719418f8142067c050898b07162c1c13c80a1000202941ac888512660b4c0398abb07b223148e68173852605cc0dc8229159505ce3519357031104960508001014a04f427c855928861d5c3ce80470c3d046e4c580a1862a065408d80a10ac20004052962d05b2511c19b8331001e052cb74950f031e1fac0928387127605ccb95418f8142029408d94472c5a000419896e902960b640ca856103421e440b6800107260964083818f03eb09e439641a19e22065608d82d101410496052962d288e312c1c3411b8142049408d8561014a2a34aa2867f02d90496092811b1e210496092824f023602843c88783062a158400080a50b7606841c3896703290686092824f04b2046c18a80010196068457681f505a601cc0dd8c0e83eb02843c880010e4a053408d831501421584052807b071e1d5c3ec8365078e4b34479819712ae161c57c816c83430494127811b01421e443c183150ac20e3c98c8bff032b24dc2dd80a500f6032c7e58987006e2bcc94d88f517f6357c0bb8a91004d049608d80a500f604940b38f110cc62bcc5fd4125824a02841c987d90fda046c2b08f110b76053489683e6824b288408dd1af03421584052807b024a0b1408d80a10f220c5400080cb072606541e681f5012255ba0fac259000227cc13c837f1061065609281a1032a1584998419582360e4c0ca80a500022bac0928335023a06c603d8ade83430654052807b024a046c041807d158604741c98ade832b046c1c741258236059c05095450f221e0c18a856100020e3c1c981250d564c0c0ca948d075e000460b8af11c96081c7ff4195814a09e42eb4125872609641c7816302ce0284aa28791062a158400080a5024a52340ca827906fe261a0cac315031f0854499412584b203bc0af80012d36324c45c812505a61b540398a4d1f6a400c75691211c72266a092c279109d046e0508791062a1cf4052807b0eae04941c681a1078e))) (q (ReplayFast.packedGroup 6 0x5ae45ae402d805a000406280a1107a038e00081f48143000403880c50ffa1b6c38e871f0e0e43b476d90db04f6028411a402d811605ac3818001011605ac38d802d03da01c43fe86db00563d842c8906320ba17d4071845f08c250a482d416b8002006a045c00109a501c6000807102d607b40f881db04b6025c045816083b70004038816b03e203143fe86db005609ec11c887f090a20f40008f8f21da080c0ed969f21c62504792917d0b7e24b211cc00103da24bc38e84111f1d07c600081ed018a1b240f8870b0e0e07d67c78203139905ae0008071018a05ac364945d1fd61c2c0f8c87f02c105ae00080c5107a08e2038c001018a00ac0b581f104f607d411c95f90e3a315c12f8f431fce3f847f18e43083601c212fc0971a6e46b4ac881f328821624982423980023fac69b805d18ce550a0fac00103ea07c40b580c50ffa1b6c41e800121da3a144538235847640b20edc64f03b507d662b81f1800205ac062802b0d921c2c383870d28ba3e3c11689cd21b63fac4d4887f1d09076e30c86b683af1ed4555408b80022dfc37f887f2a9a530c39383ad0c8a022a0b5c00104b6159c000825b16fe1b2446980e9278e0f04005887082c300041ea40e38c9e186433d95b70d71028e00090ed1db63fac028c0510efd027e1e087ee812b464c788408b844e28a4905402d8002096c11a8c42805700048308001005a4394015870b164100ae01582828063104c279402d805a000401580a320c100b60009061005a00040159165164100b6000802d1f121ab401590d5012a39fc02980e3058a5a7c04f827b1e42437489780310be218549678875121e18dc2098415011600f486540e3800241840008f892d3e027c86e82031fca071c69b830115e5027e000802b1bd637b401b8928812b00047c48095013e000486a86ad21ba44bc2f893c2813f000404a9061005a3e2410c8fe5013e08ec814409f80020804071886b03e2516a04ac001012a4182016c00120c2000476a8f891bd637b40168e7f012a08ec81482391112211c04f90d502c2024c7f24161800237ac6f69475040610e486e409f8002025476a823b205208e444688c304ce194c0168e7f09120bac86e809f0db61aec9d086191fc9027e0008095047640a476a8239111a230c17590dd02d6000476a823b20522ce40504095805609ea016c0011daa3e24015827b000208ec814809504ce08e4444888b22fa21640b090dd005a075c86583f321aa1224306402d800208ec8148239111245f40b090dd005a027c0ed81f18bf207c204fc00104023f946f58ded013e0c0484f82b703e31e44873418b882615ba0b5c6e703e10026281800880570b140b5824b005609f20b5c0011f120b140828e7f02d63b54015827d047640a40fa825f031628d212fc00104ce097c13190e51fca5cdc860418b8002081c0c541f18f2e43a20c5c79721b905ae07d82c480eb13bc0d581b9041a2112015c00120c203ec015402f80e62ed2015c001005605ac830948921ca07ec2e98075005e062c6d384471cfe432c86a84171daa573c2448c9704ce28fc814418b80020b1a0b5c001058e00ac02e802f021a09e40b58c7680eb00040178e7f005605ac36d80ef031643741628279183203ec0848f891daa435401682070be2013420d807510aa243c31b861318ee07ea0c5c001005637ac6f682b9086a10940c583471929062e0c581f50e3a00bc5f4802a805f0414083802b00ae00bc6d38726805f2864015c0011fca4184000802b020a39fa015c0010056080410290611f124a7486e402b800200ac0f88413005e432c15c90dd08364354163cb210e42418215cc16b2e2d00be00086db01de17bc20b90dd03164352015c001005e00b401590cb1f12330c79041f18002013c36d80ef00ea215448781f121ba17bc6a1832f21963e242f691a105c6439a0fac001164107c600087971641062e000871b164105ae00082b902d62c840c5800102d639fc15c8f8909d24354590870b01f61c7487293631daa4374244820700e62d120c5c001016613a412d81f1031505ae00082b9016613a40b581050b4a2dfc12d8cb9188505ae00082b91f122c846f58ded058a1c2c38e80ff26c643744c5948d010e080c7f2816b03e90b160009060857302cc65b861b233d08d611a8f10856b1c0438b8816846b000411a42ab873e29ca151c0011ab62d443a2427f97120312136c0010b523354297819b1942356a135c00100e60d7486889ab185909660009410845700046bd822b1be9093e00085bd0ded08b60008923157107d6a56953a83b3041494e8bc1088d034e00080c50fe627cc06987b503d5034e00080d30fe627cc3b88923102d034e00087f3018a07ac000827d0fe627cc3b88817018a034ca9c83bf2f462ffc0ec960503de08bc7e641f18f1601aa067c31510e502ee00085af0b6501a6000827b04b602ec04d8c8d00d102ee000827b04b602ec491872680d3192432180690f3614640218866817709ec00080cf04b602ec308809b1622345c5bf8c8d017a312c0f889bf08ee09644ff88090f76163c1a4822506260ca2067c0010e3e01a41f9879b04b65adc28c809b224901ae000806917e61e6c035810907e613a412d851901361d22035c02100021e5c3cd806909f218f40358bf30f12190c55c809b019e07d41408661092a) (q (ReplayFast.packedGroup 6 0x198600086608def00043e246f580022d8a13ac00104e90ec600083b08de7000443c46c780021b1a376c0010f85196e000865a8dd3000455345b3800216ca373c0010ded1b4e0008bd88d87000452145998002166235fc00113091af6000925c8d77000463f46b98002329a35bc00116a11aa60008ab68d4300044374699800223ea1b5c00106d51a560008b648d2300044ee4687800226aa342c00113491a0600088bc8cf7000434043dd80020f720cec001033919e60008ab88243000409045f3800217ca33bc0010ea119ce00089f08cdb00043a346638002239a32ec001187d194e000885c818b000406241438002050a134c00104d1193e00088b28c9b0004622464b8002535a0dec0010379191600092988c8700044ce463f800220da31bc0010de5100e00084028c3f0004a81461980022c6230bc0011ea11856000969685bb000416e432780020c9a309c001269d183600091f08bf7000482a45f980021afa2fac00125d917c600088dc8bdf0004a7745ed800243aa2f1c0012dd9177e00096ce86ef00041bb45dd80023b8a2edc001225d175e00096548b7f000461845af800245a22b7c0012285159e000925e8aa700048e0454f8002575a299c0012b9514be00095a88a47000462d451980025522269c001181112b600086a8892b0004a6d44878002356a23dc0011a2d11860008d3488bb0004a0e4441800223e221dc00126d510e6000921a886b00046e9442d800230a2212c001248910860008ee8883f00046b44411800237a21f9c0011bcd0fc60008fe887d300046f943e7800237c21eac0010fe90f4e00090c2878b000486743bf800243421dbc00120b50ed600090c8875f00043fc43ad80021fca1d0c0010fed0e4e00090d6871f0004831438d800242821c5c0011f1d0e1e0008f8084b7000412d43858002354a1bfc0011e050df6000909c86f700046d74367800241621b2c0011bc90d6600090bc86ab000479243538002426a1a8c0011e390d3e0008dde869b00046d64343800237d219dc00106a10ce60009048866f00048694335800239f2199c00120bd0cc600090e0865f0004832432980023a0a187c0011f850c360008f60860b000482e430380023e1217cc0011e3d0bd60008fd485e7000472d42ed80020d52175c00106990b9e000900885b3000486d42d38002438a168c0011fd50b2e0008e848593000483342c780024312151c00105463c0a15cce65045e3932151c5531e150a860008db0853319c401542338ce60882012d481004908ae763822f1d7d06c60008a5d0d0e49720a0c00103a21d6412f822b028216ac0d892830fea1ee43d4893308fe510c33c8f5100020c5c189827b17ea32ec5c541b183a21d6412f8699045605043ea823303a21d6412f847f28862fdc12f8479045620e449981d1028206c418b8a6b0002273c2a783ef04fa41520d8c47f08f21e5c2ae8317088e110c01b965d036108ce0cd84ff0466066c08a841f05dd097e000825f08a6096c0e8875925320b2430d96ab0a8a506212fc00104b6050412f810904f5097e00085ab03a21d643fc92992d2e096c11581410dee1784021861b04f602ac07d96ab12662fec57d83ef2bee2fd2115c001127207420f3c4532bc90746115825f03a2079a05dc001017624ba0e8c22b00020a8c0a081d104b6042437b82990f5e092401587970dd616ca14cc00103a216ac66341d180020a8c36d804500f6050434c87dd0faa11e423f81d11ab62d4482a82330572273c2a783ef0f2e53ea0e8c6db0fba11bc23c87d50d320a8c022807b0282041407d836d03a216dc9dc9419139e14dc15c823283a3000423c87dd00f60a6415083ef1f0a43640e882b716524794b2c909c854311fc23c8a4e853311fc23c80ab016204e40e883ef05321574222868723d20a8427b41d1800207447c2422b808a05041b68034824f08ac09342a3858e0004151825f0282096c349800105a63d42151c045028216ac16487dd0faa0b1c1518001138e5d9cbad83428593000412d82c784f60502162c00108f2096a13fc00104f6096a12fc14104be20e413f42b98002107c08a8ee284ff000413f8f5084bf0004ae5827d028100d6000803483e34edc0e387370899064e0e584ac8283000412f869f253207c40a080b5015a02cc4df81cb0325098e0398b3e84bf1e34000869f130a07c405a80ad0166097c0c9cf1115f6064a12fc0011e9601ea11cc59f008907c60f880b3000216ac34f9697252629aa11ac40f0a92018431641f18e661e3461a41ed80021ebc0bc8352828307b40fa800100f62c6c05a81410eae07c45b2420191b201cc53641f5862e11520f8c7ad0afe050443b855b07e2053c6628a5c80ef081403b41ed81663c440008023002e1a7c059825b23ca4f1c14180010a45029e00087910f2e1fca051d4e314a90286000978080e33aac88e8205200101460398aae805b00048338fc31cb61c0c585401b800200b4062883d1f1e3a140288feb0402006a028c001018a00b441e8e851f1e1b6c028837f22ce07e413d896921c5014641e8071061900b6016883d000203147f58a19014e519a016c00100e21ff436d802b005a028405181db00a2418a0edc0011d89028e0008071012a234a00dc0010036028600081ed00e203143fe86db0056028441e8edb0146438c11686170502) (ReplayFast.packedGroup 6 0x4443a280ff020106665838a6b01d6066410bc371170506660398033042e2a0c53b82390e722a142648265053e0f04155819884cb031407580731506165c01982390e722a14918891d119e2b8a11cc07315622a0a10bc073006606ec5ce82172e460f0427784cd16ee0e7c0db819915a9085e03981bb173a03143b880330d4606dc1cb8ad50ac2053439c84ef099a2ddc0cc8239042e13ca11cc2d906ca0c1440883cf157a08ec32e42178e7205342b0877109ea08e410b828b04c70a0c1bd42398ee2204435c8496842f114c0398b770e725424aa882830b2106660a685610ee20d3c1ac84f3092e0a2cbbe858d033103ae10b807317c2008493786a300e65a245ce8b77047203ac5eb88390f5200cc131875907aa04443bd85ab03de2f1428c83e51fe5098e0398bd7008a04f41cd835b06a908e6b4488390ac2053418b8021008a044445c835b0705085e03981b9037608e44f08ad9150e49a42b0814d062e0c545d888ad042e22e4022879f04c62e8211cc02103724c64356926f2d1203ac039803304ca2b2c56982390b262114135c8ed0221099698c86ad01d620e493787a900e600cc39c8317008a044401a8a4715ae4e7c476425d8d6612ccad988ed1292158c47497ac847320f40b9831b0a66097411c859f0a32031440e826a84c30c4c0b941838cde00aa019c03304c206ec4c94033806601cc5df8993030606ac2d882648307060c0398bbd174a0d844c989c9037206ac5668265062e053418a8561022222e40228b6f172a22b40f78263851247ec17a4183806601cc5df8021132620e4ad8826524de5a245b78b9503722b3418b8761022207bc3214033932606e40c1882d0066098c3fe8073174a2b345dd839d107e0c5c022832f862a0cba0c1c03300e62e9456683170ec20c541f58b94806700cc227807303062eec010912b02f22fec5ca8b6f06bf030c138811084c7264c131802106be1ff43bf426384c601121afc0730eee01143dd8acd00e62e944f587fd132606ac132831506be2e523ddc1b91325113e2278992858f2a74163835d015d1dfe0398bbf177a1dfc4c9418380e6060c5de89930eee01140b98bbf0eff2dbc0d58265225609445ca47779326098e0398262830701cc4c98567176a098c0398173177e2dbc1ef8bb7037609840d5818304c9194e271883f04f20d5c32992648b6301cc0dc92691599113e0398cb2870707bc168432d86c25eda131c317196507b60f689548223523451a8073065a2d3c60585bb037606e45378ac1062a0c5c0888b3b04c61fecbc58c0712ee0e0c51788ef02f21ebcb4d8c9301862d14a2485b1089e33545a3426380e6302c0dd8a6f03722b0418a831716760cb45a781110ed628d41d388d704c62d141ef8907168625ec05988cf2ab1098e0398c0b037629bc0dc8ac1029a474c51a832d11ae26cc6498aff1262098c36b82790e161a1a196ca35291a01cc605832d24d226d2196c7bb02220e7c3bb87fb004201cc60582630efe2b043ec8b4d0f4606ec5938317167659fc19688c502de15b44748bfb01860374a258b448fb301cc3bf8ac110720c5c55a80348f7701cc605831513691dfe0dc8c0a8eef01cc60589b50e730c5c0b946fb8e1e1c441b1468581fa193a2f4d5f505e500ee0368721082616ec1bd82f3011e18bc3c384d50bd200ec045c08b061d18fe3c686fe8c0b17ec22e841b0e711286110825a891b01cca7343bf86aa0b043bf438380e62c5a158c2b1041d0dbe035806886c70efc165841705b10ac615e82bb1e75083e7db838b057e3bba076c09701d905ce41e8aeb2f1e12840b983630ee201ec107879d06de1bec17f8319091a0cfc12d919f0c7d083e41e820f02e605aa107c07b06c60e0c3cf9723131601ec1b1838302e620f4575820f0f3e1814b9180450f761e44bc786c10d8a12843b885b912ce3c44a4688051f96261c1588d788c0b0cfca79860504b505ce03d8363107a1dc457a879d2f1e05ccb918685171227da342c701018a27dc651822c82e701ec1b18383008a20f43b88af50f3a083c3dd85b90632259c0af8aeb072a5e3c380870d0d8a1284b16879f0d0a03141a1877705b200ac168807307b2085c59b8d9d118e25940b981bb14820b2c6bc829e8f770c543dd43638ac220f41b1898a8fa34af436286c114b51f163cb87c484730d741ad8238865f0c6c1ad83c7058d04460398b3c80130b9c17983330e4e13ac07e919103b60edc8cf8ca3059a282c197833906fe0444004477d8efa22623e6c4ad0dce122432d451381f60fbc33c81c9013604e48dd43ef818a314c9ce81ea83cf053c8d9413b83ce465caed402f89861324017407787de01cc5dd8bd1096613ba027c04f00ed008e3d481cb0022008c0e2807b062e1d64289813a8f8b10ec3c886410f8729741ea47bb910a262a3dcc0a109f515062a08c8f0d7a02f23d8c14101791e260a68c4c89f705ac27d9094848b08ac0ed4001800209122c8c0010b2108fe000823e81e700040794515800214522e1c0010b85135e00084d684530004114477f800228723bbc00113991dbe0008f4a8ecb00045bf47518002246a3a3c00114f5194600086508e8b0004497473f80022e3a39dc00111a51ce60008b7c8e6f000458843e180020f8239ac00114091cbe000924c85f7000417d410f8002043a37fc001137d))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc544817f053e0e74509811304220114131819f06e5098e0398ae0833f03ac1ad807315120c541634113808a20fc1978a6a81d73c4408980eb053d044e535819f10720c5c0898034833f29ac17e821102220534039831b150e0f6c01a806f0aba1dc401085b904c62284b6b8a7f033e0f0c4088a3314ee29cc141928e833f0844539828307321acc0cf906e85fb1ce453542c787d629da139c1ef061d08461ac8a96836706cc49341b580e62caa062c0c500dd0546324883d257a1dc42ae86ab0fa21d740a88b84818b0d64062817300e627040988144818b01cc16383c106b20d940628273062e06d413c883d042204440e581c7039207bc2f7421184f21f4419140c587820e540398211018a2714098874284e726e40988264818b0d74062883d103a0c5c34382648423044403988d90d462ddc5b38131042207bc06283d915aa23140a38895115609cc17e86ad0ed2364c324883d0aba1aac3d98b8486cb05cc1ac42c786b20b1c46c8364858f0d6401082c686cb05cc95e875d10110b1e03981b9107a05ccb91831715962abc4c882c686b324cc1c1926b09de24cc1b283c106b10d9603984ef06ca291c0dc884503560daa1b2c4ef14ca24cc1b2839100de04c4347438389de1a3c1b28391126601bc532813115920dae106803486cb06ac277435980e624fa0f9c0fb03e6114c141978323590d3e0398ace868b01cc5ea432d820a096a15ac1c7038a093e7e58110819b153c88c406588fe019423a8bc1019a1c9c10fc7970e510336491825a80cb2f040328099008602dc127871d00ca0264021847f019a041408885810b0e15ec3c38799065a02ec10f834502f20244586424f808611fc03285f9049e0444289861b069d01ae14087230f2201aa127c099016d03360328359019a07140e482b508ea0dac385822d049e236217dc0bb02210ad61ac80650b1a1c046c940cd86b201942c680cd0c0e1a0c51482b4819b0d64299847506ca0e0c38586c9178209ec11680fb049e0fbc256818905f603342cd438380ca0dae2c68d9286cb010c1ac80650b1a16042c3857b0502458410f83450efa1f6c0828ac3224e2a8c62e435980ca16345e0847f04b60d642c685810b0e15ec0be43598d82364a1a7c0451712073c062838a84ff186c5c4425f8aba5ab2032c04308ea11b423f806504fe02ac5e0825f16d6096a12fc57f0b0a03ec5b5825f0dce0d3c38e87070cf21f3425285bd05f50d3e37381050d8e044405d85b3083600cc10a832d0a6a157c4fa432d838e54ec0ad8b0884ff2f0423f80430cda11fc021916104fd019623f832d04461cdc13d832d08fe088c39b853b2d560192111c4f90a5a463a032c47f015613e427f80430e6e1bdc07d81050392088c03289cf0b962a8c4c593a707f50cb6236847d0b1e066c0228c390222073c1b6841e85eb031435442d5862a15a2165c08700650aae1d58c9c852f1814135c447006509a660683c906d50986408838c847b4cd401941998d521c54079414598a221ca089c35b008904062df919281d70f04089406f80e600cc07587bd020209a40a2806f0d8a066411e83610e721d0a11ec833107a01cc1308aaf04d612cc0cf870d05b10666088883d19522ddc062826103f20e0c5ce406f828a20f41348101033203ac3de80730066319c11e8ca916ee2e74062873915aa04440f7806f05a2519c165423d907a05cc3b887bd00e600cc419859704d612cca1c823d12260d841ba8a3111ca02cc13c8a81174e1c9440c84510cd2294c231426b80e61ce4352423d8b2e20cc533839510d105161348101033203ac0398033004201dc0a284ef175e2f442a894370f46244445a88e9154208f46098185062e0834398423d880201cc356849d262215b416a8bc6828b09a403b8021020203ac0398033028a2dcc200807316da0d840c485970f461544a1b891312ca1f3c9e4873d122a4a5417a826b0dba10741f196b716ea25ac5c18264828b09a403b8021020203ac0398033028a08f41b08ba904bb0974088423d80421544a1b891d119e01cc13586b317520e641ec414584d204040cc80eb0f7a01cc6548bcf0d660aac457814508be19bca22802a828b040407587bd195200840a28073033209a45e786b30556067c5e2829701f609a4457810101d61ef46548073179e06649b088d9004201cc019823d15aa15840a691d3022222e48d891e514aa1d1211ec23d02210aae03b838f02120e4a134c101033203ac039803301ba5ddc01082ab00ea09a4bdd9483155e0d3c1968bac869f01cc2cb9231123a233c1a78ba706c20f621a7c5970cde1be408842f580e62db40c48b7106c22832134d777055601d401086ad04d209ac0c4426981ba0aac40897770d5a0bd4365877100ea008403985b906ca0d3c13588d9175a0e6c1ac85c7098200345e2822722d609a4298854516110e6e26e832d865a2a7a1b2c0dd00e6466c55742abaeee0aac356803505eb00843de807306c232a45d7826b8b2e09aa155c0dd261a4c5c2c695ff2da509960398cac84730084843419f86ce2044164410187824ef489583c10ee24ce4297939d0c26177cb9187b5033203ac2df80dd01b24c74a60915d00ee187411c8371008a240c088819f020257e44bf895884730f043b893392e46177c06e915d0c3a184ca60931d01b216fc29793b7033e) (q (ReplayFast.packedGroup 6 0x262a100c841006907ce3538c6914ba09b20f8c4490065079e2be819b1359078e021919103cd076e0038034839f001c16441b7867a2f7c42041878b560eba0b0c06f03c9050e272803281971d1408840b98f520eba03ac2c7071d00b6171898c80275df44204009860a1b841c7400780ea004c003810504f21c8438e80f300ca061a003c013001201d400387650222081401680f9020e01f401d852901720e3c3819489011635542f840b98d5a1c9c6d3859080770534131402d8026044410280070eca002403a802d1aaa1e5c01d801702964b2c05c80b3262a03cc07e87090d0a098c29440b9978231e427480f28077004c088820500ea00b4004803b062e078a01dc013022208140038075005a1e5c6aa8765001202cc0548adf029e00ec26980f301fa20f418a92dd1efa02441b3403b89d60b7a016c1430e36058200dc32305f1004e0048075003600dc788801301960534623870b0b7600dc05682010ac22c0c5fd8263027211342c3851b1521004e0048f11029a006c01b811100ea001c3b28013274a00b4a61855f00761924199403ba98613943b2811b0c5e1c9ca2e887f011632d4615402d829a04440758263010200cc016871b00760cca016c30501ea076a00dc009003600fc33f88ca80370444075800900ea001c7888201029a004c05c80b70036073c016871b05cd00b603a8111039e001c41181f1005a1c9c23a81b683e30a3c0f841cf8e3a092c0f98744803703ac3268139089a1c74125874500360c1c1e34013802a025c131400994d6073c03a8187041a509c00480fd0e12193c1324009839e04440c382050012001c3b2807510460a844c58727153a004c1874323876a140c198430f805a0a3c08640138f0e1e6400942a1839e08340888187040a002400387652ede0a84086898b01b232ac56f42a1839e04440c38205001202a4003876505422bec4c542a1839e08340c380750222081400480070eca19244c5852b0c061c0ca1380a9027211340c8806f078e162c2c686670ef21e54009420d80ea0a8438d820c854304440e78187040a002405480070eca050c045898b0a56015c14dcafb04c5083608881cf030e001c102800902c21e543b2898b0f0e004a0b0c16104320432102c075006e01040a181610e360864bbd4009800e073c0c3820518ee1d9403a80bf0c76026c12d919f0dea2fcc0cd898b04c614d42a28547041a041c3848008841b224c2218a92840b2f0402181e794ae096a0c3c11100ea001c082827901f61c84385871d180231dc63c80f31832010c3a280bf0f9607dc183809b153a166425687cd030e06d20e7c075000e29ac05980ab016213a44c58065111e32dc0e781050e3a03ca0e7c1110eca096c57d81910b4a31040b041b785e60edc07b830509ca1c6c0198419066501d63cb807514d601d4788807501d6527c003802b022206dc0e78037029a044410082830a2a0dec19986330dba00cc1c78561010210ac2a482630ee25b420dbc1b7108a069c10641cf81d60a0c32683330dba0814a2e838e80eb001c01583590f2e073c08881e700ea0ccc102c2f3040a0c3a03ac007005604440e787990f0e145407e814300821d9403a829b02220a84183844d13150a863158449006618cc199429b80822f048d0822301520c4c4c5862b1005079e01581cf0212176c20180f318321d143c387990c521244aba8b0880eb001c01581cf0ac201d418a86330066079c084844b088e18ac60c874683cf15840a182f300820c5c10296410c560c3a0e7c107020a145203ac561000e0c543c38075062e467c125833280eb10441f981430e8a04240f392910bb5004e07c91e5006e16ec0548adf15f6230454840078f2e001c03a8012800f01d400382530536227c084879701e6116450a847f1412155ca90853d0faa322203ac075014a094a03ac07514d6001c6f0810702220d643cb823f1432022a02cd1e50152041c01b8adf15f601fc02c81912a0e01da049c81f017e227c35384870d6e1f548964075806e01d40838087006611643cb82fc80eb01d46f080eb1e222fec0ed81792d7a03d41a082c5060901d60038de1039e0a6c08882a10a56530c2d293f10abe1a2c34e8f1100ea08040a6837b01262c3c95a882a85430a84535409381260c12150c14302c201741fe409385420dec0298bf90126022a173c30501ee0bca0e7c0fb01f23784009811104320582009cde102c9001e6f0870f0e2e001c00980f902cb050c0884013800e1c5c3878de101d6004c07b837b05420bcc29594c30abe044404581652de9004e38b87150609001e37e870f0e2a1c5c6f0830d060a0ccc0888c8f03b603d41c784890db60b9c3278013227a073c4a2804510b2001c0c2861a85fb0c141998415076d066637d8198858f1b74199429f876e272c83c40f3888e03cc019428589d600ca131d1e516a5067e125827b178204240828de1088e00cc079819f04c6105c881822f1aaa40da131c24b178209ec0828109088e00cc0798de1221608bc6aa9038833f092c13d81051bc23554379417f883200ca089c405006503ae075807315060a1453980eb00e6260c0cf82110bea25b4089856714fa20fc544817f15060f7c53f83b1006614642628b130a0a440439e87190759067e7888a6b022605e40758073151205fc8958bfb14ee0d7c539411381d6) (ReplayFast.packedGroup 6 0x6a601087b8827704ec0b9c00505bd04ee03980210b5216ac98a9427033a0a7c3ef84d702e6076c022835d0275067e2e1908082770b8416682a30da6140c5d54131862a0f32037c07317c206e40d581bb15b2168c075813b17922dec03792691926142c1ef85ea80df2dec0d485c5037603ac0d585a303722b644ef8bb10732078c03783150262067c043855f174201143cf96450bd60a2401a82dd0d6609820f1c5c5029a008428588410d624a4c46f413b835206ac2d181bb01d600844ef81e30bd6067cbdd80dd09ba570c42081e523ca04ec1168ade83c706a45bd85c50042078c12e803283c706a42e284b916f606ec07581ab0b4606e456c802113be021c95095b509ce047c4008bda835306ec07581ab0b4606e456c89df00d62bfc2f581a909d232dc05981e3096600cc09882de83c717ec64786a0835306ac2d189df03722b640dd80eb00d62bfc2f58bc9035201bc28583df16f506a60d585a313be06e456c81bb01d601ac57f85eb179212bc01084eb0352021c2af8c6d210e16b400380af16f604c4a6a83df0f3e1edc285419f80de22fc0a6891e832b3d7c159830c830f0abc1e98387056e0d4a0b9c36d03b50566010820f05620efa093c0f11d91029e0ac819502fe20fc053872502e6061c3ac807b0c6e026c09386d682b306540bf883f014e1c940c381730eb205648ba873a832b20fc0c381730eb201143ab806b0476092c0e88021283e4ff42eb81ed1e21061e0bf883f02e61d64010818700d630cc2a08678830f008461987b882ff0d5c41f80211bc20284035827a82e720fc1d683570d2602f441f83ad06ae00840358de10f7105663b783ad00d618dc03587650ca61dbc0b983ad0e961d542a9821d284e298458a97510e4a041ca34824e82a315541e58258824f154c1ab83ad0e961d5410e821b284e08ec5308b15274a093c31487248023007c00881c503921a62080c0ef1e21037e2af803281a705cc0a8806e818b5acc83540bb8bba0112034c6210c3a129a033c073157d016600280b3015e096c04d8765020e4fc418b806906b200840338a2b00b2262c57d876d04c615ec2c6807f00de1834843405980d2001405993f10eca016430d4067862e001405993f104b6026c057876500cd02c656f80a5a3ca262a051c6450eda262a034c069062e001405993f1020e096c0578765043e026c0334069862e001405993f1020e096c04d80af0eca1c9c033c98b15f604e4471400584b6026c3b280050dd200dc6488a250b4a3264033828f111e1db430d4067800a1ba412d809b193216945128c910eca0d640338a2b0cc2088465c80a31315019e010879709f50016002825b0136010c05f84750cda02c4147838300d2037c033406984b6248c5154067800a096c04d8043017e11d435080b10cda0a3c1c1811100ce1a44375867480cf1e5c06984fa800b076c05881eb04b6066c062806700d23c4408080a5000a1e146174067818a02c40cd80bb004213ec3cb800580ce1254348800502fd02ee033849506de12ec05d40df80421e2c27d40c58162066c0338495018a037c3c88004820302940808f10812b05e4788400583b607ac39b825b049e4eec223812708d2139c23b8005012a0292093c25b013602f43a480bf01fa267ca5e898a81bf019c24a80c50c92111c27584e50179031601984190f221a42058c25b01362f7c29080b10066031424a8419014e1a42062c1e3264a061a058c25b01362f7c0588043018a02fa058c0670162037c09380a7088d049e12d809b0e9202f407e875905de0cfc9de861a81bf096c04d80d197be03163ac8186816302c412d40bb8066106434840b181362f7c3ac81870e9231e4177831304490296010884109f501ae03587210e3a1c2c38b827901f6001c0628065017603ec035870b04f21c5c38e8721014a001c0628bc100ca0344019821500861bdc05891b50aae112c2a2853d16120bea058c06b0e2e09e4385871d0e4203ec00380c51782029405885c905f60c1c0fc40d18086104c1fc85cb147e1b1c373841b13c9031605284470066037c0688d55018a067a06fc0a5088e00cc0938d55033e394c11780de824f111c01987a701be08c40ca40df9d3243fa068c0d10836105471882311d25034606882311f3a3ea471a84d11d69034675084172205031620d84151d2608bc72840b180d6001c1e88279014a01ac390871d0e2e02c45e08599051e02ee0218a5681630344135406b817609e4058806b079a024413f83dc817701ac39c898a81630c544c5806b84f2029407d80b100d61c5c38980df0db6076c08885bb00420f441f081271d1e0c1c0628f7d0a6a54ea058cc8f00d709e405d806b182207242dd80fb1886026c0ac924f297a05e409c8b6b063214ec01f80b100860b1c2c741d980e61a92035c0bb021201ac13c4159ad361e2205dc0df04f2076c05d83d70cf102ee06f827901f612b408486e7065a1b1c088870b0e3a24c432d87cd0b6602ec10682070836099c13780331eaa111c183828f18ee07da06fc279038a32dc020810901f6322c0ec8c77017e098c01d85c90b9601bc04e815901be1b645f88823107e01cc4d082e784aa562216fcb8903b50b1e41f8a450b590a8651d8032851f0194059407580ea00aa136d075083241fa132c073172508360398b72836f026c0db420584c6))) (q (ReplayFast.packedGroup 6 0x28638780a0852701cc14942b9904e2d620aac17502a9079e010868083cb15cc0f341db8572076a0d8c1e503610c8e0e48870861f05fc2e7429d805e19da12ec04304b90046017801084870a74121423384660902000c02f00010bee017862485f300bc4fc42e1805e1cca16ec02f18690b1e01786be856b0a5c35e41eb805e07aa157c02f0d4d0a8e0178694853f00bc64d4193838a064a14bc02f0d3d0a56017869a851f104c1fa428d88260fea144c41307ed00ce225803284ff110c019427d888a00ca13cc4d9006509d626f803284df10c4019426d886600ca134c3ed00650986273803284b313840194255885600ca124c423006508c63248032845f1904019422b8c8e00ca110c4290065087e21f8032843b10bc0194215887a00ca03fc07f006502060408032810b0214019420f8aae00ca0fec409006507ce203803283db157401941b780e62e5a0d4c073174d067e0398aca833b01cc568417d80e62e620b0c073179505760398ada82a301cc5d1413b80e62eca090c0731321034603989c4817b01cc4e840bb805e19ca05cc37503b502c61308e9e814b2bc452c82070c45028e03181fa813b029c0374099805e16ac34f80b8811f00bc13a40878092183c98a9423005a468203bc02f14ba27e41d740598a2a00aa00ec03d00b200743079315284648cc4f7401d807a00748a9860b243e46d200ec059007a007491983f7005e2a2c04386630b3e0a0a00ec059003a01dc04393a480ef01dc02c401d80b2007403bc97112c1007602c8167005e00f400e80590a2e46d42e680450bba0aa415382ff0f5e0dda02cc03d005e01dc04c8059011e46d41fb85cd0c160274b3a813d065a0a3405d409d94d601ec03f802701f20292047c05900f6026401e802f011e02a407c809d25b201fc058409d80f600f4051408f80b24b246d5921e80b3026403b803d005e01641fc896102421ebc01e83f90b9621b404782270659016604c8077007a10dc213809d0aea16a4a11872f0ec6066c017831310721e1c49a8059033615245488935065a03fc4299391017a057204ec427086e066c04c8077007a00bc04e91b50e5e172c3b183af0ade16143d483130f0e15245488935065a016411380ff003a214c0ae40bd82320bba04ec0990a4207f493684f9086e066c03b802f013a01fc19681c915bd02763d6803d017a034204cc07728522a2cb8484330132027453540d1961e24d205ec01925910276189895b005e0d5c344835902221eac01080bd0bb2071c1c088d9013a5a7c368914700e6095205ec07f03fa00bc56f409d93a6130c46c4099ae12109c01e8a8b0eae01ec2ab84f9005e0c6457382951006262a03bc03d0c1e508c98a802d109500be03b81e3013200dc017866d013a04ec04c8615107e078c03b802f04420ebc2b781b7017a0c54134814d188d02f60178a6a813b026403b81e3075a04ec1d087ad0f5e4be4250409980ee00bc2b88259013902565fe852d0066161c2c28db71b721054500407780ee00bc04a80bd191e050204ac0990f5e01dc01781e302761cdc12d847b01a2199404a858e81a301dc0f1825b08f61cdc04c813b0f5e05f204cc07703c602640ed80050491026603b802f06821ec203bc02f017a010406880a7005e078c8cf819b02a21f5423c80b717ce119c04c81ed0a5a01dc6dc4151843e078c0ed82b9008200bc07580f117ce08aa068c0410d7637843b740ab991e0a5a04ec02f0179024e2238033012602741368e60813b105420d8e5e8127111c019907f1cc6105c83b402f83c6024c04e80ab04b6010463b81db01a20924170802e81a3078c12d876502761ebc2b7821d0d8500be0f18093015600bc08380d10c5e076c0a8825b0082027431d8c770dea1d9409d8249033632043e995c5262a029c1ac81612776098c30d4161842a00ca017c09303c602ac12d8041013a02fc0cf81a9005e53fc25840d184b603440ed41518156024c0f18021033902ae09d8093041d027605584e70126078c04e800502c2186a068cbf3165902ae04980d0813b027404981e30276096c619856f0492076a04ec0ab17be024c09d83a1008a0db40034093812602ac64382590127024c01b80bf103e37840f1813b090e1adc89687d502a1024e117809d08b2078c04981f30d26008405f80410f721c3c38a829683e709640108093013a00cc0f180bf0082185c3cb835903b6078c10a8fd88127078c00680ab014e378404981518042185a04ec1e302a211fc50a80430c0e300405f881f013a026444984eb03e505460a8822f8136321a0a8c15117e600840f1861702821c3c11841518276078c15a8447277603f423c84eb18ee31a46478151045e07ec127415183c616343d487af14ba06443048150845f14b411742678bf6117420a82fd2ec23d92130d1110832440212ec475236909666f081408463300c09d87c4845f01049c1819b190108b629486b3036908963cb8ff6843f378410f42218eb230ca10fc13b041f026c5ef820e843b0b5c1dd42158c660442107c3a10f1a0eba0f6d1e108a657b20f1c1e304f503460558b6903b605040688b8883cb07140e4814083c701ac13e41a9814e0d62017c033005e130454f419f8d42509c0cf413b814e09f403980210b5216ac09d87e30fd228540b5836d06ba01140d49427059a0b8436989d71755) (q (ReplayFast.packedGroup 6 0x15f405a811111e25d641ae8077021f043c0778958821f175400b840f03ba0a9a074c5d50b9200042d3848a818f029c001888f0bc203a42d384830afa115c2e98a3f00d6000408782ed0f3e031c079410f807e17542e9807b022e44a4092802702b61d6a074c0030ba6029c51f806b01d2031e0a080c681d3223c2f0800101e61e7c24c82ec818f07cc01cc1ed04fd000e05385c90086000c01c813d051a037c0f98167006500e60538003022201acb9e804504d2144403b806d134e059c01c40038222010c035973d008a174c2e4800100f603a4134807700da031c0018291198a03ba074d1a1008a17542e985c900f61d9c14681590dfe07cc38588f1161e18b2053c5c90c7a0bac31480450002252c037811106e2022a000c0a70001031e03985bb01d2031c69e4077896e0e3a03ac02f075500060008077008a01d410885ab052e00bc09d82a3021e17848d081d104761e5c6398059057a065209dc0010f1a01de03a8297005e01ec15a83ad0f5a17843ab875514a202d49fe818b027a097c587814b077d0006022807500420a5c017807b243e000415a83ad0f5a17843aa917514a202b405a825f161e175c1dd828d077d00060228077005e02cc03d878d00020b8416a82a480ef01d414b878d054617748d085e080eb00bc03a80a7048204ec09f807705521d5c27b8755027a1e3415a81b10b0a15fc3b981e92e6200c40f941e988165cc209fc07705520114010878d0bad026602296310ca101de03a807705c208ca03bc2a9052e0eb402281e902220a0c04c862f03d607b4151857f0b0a01ec00085ab005e177423a813d016a184409f831500ee21844c3428380ea00bc11d41e982220a5c1d68075055200bc1d880b3022201140368099046e177439f814182ce0a0a04cc797013101d60a082bf008201d4154802f2c6e092c022811107620266199908d0566414203ac14100ea45d41704075811e050c13c82bf01320a8c3d68045052e05040208211005e07a4b1b85c90d9e092c1ad8074857f1e340a0829722ea0eb2154c2a9076a0b744aa8119056a1eb42d585f305860a5c03d82bf0eea18641dfc1f32be50eee03d811902b6511a161c2bf055200bc03d83bb0b0a1ebc3d6962d12aa046405980a700620b0c52843bb856a0ed63c682a8866b0cfc21642bf805e158422a42a980f6000417082a505520b5413042a98b560a5c087807b00020b84154800f002e0a5c1d68797008a00bc08880b301de01b41d883351d4a0afc71143b18c660ebe0538210857710841988f3705763eaa1cdc08507350eae11d824b02810026004802a874349a4047439b8102009a1ccd12b011d0e4e2bb8589075d0e462e49582871f132c552438d83e600ca1c5c21301c90e1e239849a870714d42a2827e86f7187416d4377831207bc439436f81ba03aa1b6c72d04210daeabb808e86cb026ca3d408d9522023217bc11702ce0b3cb9342f1865a0842175ca2b0e4e0842163c2eb011d0aae118821084cb08bc1ae425184fe0074019409d8042579c04e419f88a60d02047c6a30372023a02bc05701dd023e047819e83d709a4a2141d38226096425341a9850a09aa0c3c2850421023e047831504c904ee01780b282671a5c10840d181aa098a047c6a303760ddc0cf8133011e0c5c3cf408f8d461e3c09d807301a22eac09986a3004206ac582814d011e06a40bb92e50a0a0afc1b6417781be0b2c0b6408f8d4606ac58282f1011e05dc637878d058d04ee351813303d606e40cf80b3027505de14b80990c8a31ba09dc07301a22eac0d4813306ca0c5c08f80210d46152c41780a7042204449fb8911122622ac31c938905660bdc0f78b6c81a304cc06882f10d4604ec0dc81ab07a2067c5829233105e04b62d4814d199616ec91984f90cf6487c3ab8c6f025a47ec4f781770c8a13dc0c3802705f20634155413b8d4604cc3cf81b9062e067a099c07306d6074c06881330bea1ce4037813b062e20bc1288b6c84e70bc408888b904e504ce0e9836f0d460dac0dd8365042203442ad814d0b7613e401083d9118a23348e6891906f601bc2cb832b246204ec165877102da152409981fd00760354105437b862e20bc17885a90cf6487c3ab89ef23f60f1c0c3437783721a8a1b9c73904210dbe31a86a286d71a8c31a807317560bc4351802106d606e40cf814d0ac22db445c811103de0b4441c83170f1a01bc417874107e10dae0398bab0d4604ec0dc819f06d601bc09a836d862e20ba1b5c13b014e08440398c0716d90d9e16580ea86cb0bc4028435f84ea044c13f435d83e609fa108cc2104210d660f6811300650d5e01994d304f90d4e54880888683044c25140ef81de2ab219ec0ef160100c60778030816f03bc05b408981de0222197c0ef09e1039607780e481cf03bc073428381de170213dc0ef050503a607780e8821b03bc13d40eb821a03aa130c26101d5096612c80ea850b0a14075407f80fe03aa165c2cb01d502ce05980ea865b138c07540fd81fa03aa081c10301d5042608480ea81f703ec075410b821603aa082c10501d5041e08380ea81f303e407540d981b203aa06dc0db01d5037606e80ea81ab035407540a9815203aa057c0af01d501f603e80ea8107020c07540d781ae03aa07fc0ff01d501ae03580ea8557059c4c44179805e0aaa04fc179013d) (ReplayFast.packedGroup 6 0x546c029814b01de2fe40a18279042a095410880e50a9205d40e380c7038200920f3d53105a507560dd837681cf21040ea405ba46a464c02d80e683b704040594085810a15a20eac1a118e9006600c8b0f1521073627e84ff02ce0c5c5c18315054e1942078ca9101dd00560e680b308f2005404d80b705be0104002401588f2073405982c50082005405b81db012e03c41224015806e00520e3c539038d073608680b2802b02cc05b85a50029071e29f88a4836741f47358419211d063e98b81a1212d062e5e0802c83070d8403740838106262a0acc6e3011d038e07182d0805f00bc0378375039d05061ba806e827301fc1658204824f037c165827c816702cc08ec02f017201ba08cc1ed04c9042610d808e81c336e46de86e51b89022620680db0945015602a814d011103161b8806e818328dc3958210810f4b2c01340738c0e1804175406b86c2060a00bc017022101461ca805124c615ac57b839f0771007e12d833f0881005e007826f04da00b400b8fcb003e00840354017803e0084007826f049209b410e802d00e600b4007821d049209b41378c9f002e36f46af82071a3501ce13d87211472005c70684b51a5901ae052872104f501860dd88d8803f003c137826d005a007c084824e808f0a8c0a2401f801e007c27c8259050a092410e80170b7616e4aba81a1012251dc6ff401f801e098400f938d0b9207ec0fc97450622505a00fc047001e098401680732692097403585c903fe071c00580612b7e05dc00f811880e7003c130810300d607dc1c881f8808f003c130860b008e5492035c309060e05dc43d4047801e09bc124826d043a00b427c811100421e3451c8016803f096c0608282802f0d1ca9d400f803e00b40078043010e096c0fa8108801f011c016807308ea005c305849b051e003c3af874d01c20d2ca2383351a31005e00b8073005a011c37f834b067e09dc1a480210222047403580c513160c8c89581b3007a0de2062c1110dfe0c5c966804511e202440ac871b018904762b492cd0201005e021801682330bbc18c40e183ce01143af82ee802f01cc0e4801f008e005c01381190272036407080308233072400f804700e6005c013898b029e15840b6810100f9005e00b817b024e047408c898b0ac205b40778106823b04744c5412786460cfc94d40738086007c23a81cd0935018e19e803101c2542200fc0a900e611d419e4015803e003400a80630ad101ce006847500e5011e23a804680c700ec0804047824e018c0238073067a02a2039c0150152126c2e49261010e008401680730e42044407781fb0149049e02384710a1e0a22031c047010e062c0ea856f00de11d4031807302820cf2031c04708ea126c2e885cd0b920a2428692610316021c0ea856f005a063c035832d020e093c0318461060254da031c02d00d6093c023849b0ba2096c144850d09f25dc40318126831f13e4a5385b7044e040c09c818e844f13e408380a3049d063e108806f0042042c08886330146063c3a287c70f92262c37c8ff904470c541bb41d5808e07540fac47528f50506390811100da05043764073805a11d403941d5808e021c01684750212126c12d81cd8b96089a093c0270416308a043c607070d01ce12d804306c901c60938e6a805b468418b8569005a262a024c6d3011d00b60fa808700de07143078049262a126c0ca81cd00e6084433781110042083c0cd8223005a221ca298249062601c411b8841040242541b082432a660b340ea808e846f07d498a860f0092126c1078223038a1dc4054880280e300840e2824d020654ec0158071089a0d8442080e98782023a016c06f038a06540e68073042219bc0888021041e066c016824d046e00ac1b0808f0626177ca9d884120024b0c1bb402d80de08443378021038a00b43fe884106264254843816b048654cc16684c303aa32a2016c06f042219bc01684c303720c140ae82cd06c2034e309808e805b066c0e285a10ee200b4258811301ba19ac495402d860a4204166802d1952090c369407393160c4c06982930222262c069802100de05141958975110201cc0dc8921031101ce0a28021022e01cc092890b01d10a8e0f783770372049214cc06b04210a5e00a80d08523551416b929a8507262c611828308990a3684483330f8e4232141c0d9108509d626784bd154909a62f48e6484bf026c05b42338e420842109c213019101ce03982e6846301ccbaa41eb80e62a3a0f4c073128d0776039898083a301cc43e41cb80e656320d8c0732b2d0656039958882b701cc5cd413f80e62f3209dc07313a904960398ac4822f01cc56a410f80e62f72053c0a7058d03a6118827506b1031e42081ed1015029e053832080ef072c0e4852f011e0c9c03b80a7863e0c7480f407783960724297808f06420c9a004c3710e89000e0018211000200240378b89053100260018211000201140378077001218741b88058801300040378045000608441b8800880ef02cc13d80038c7a029c02285d50b9200040018c3d018e03a43b381590dfe1c2c03b835d11e25d6203bc1170aea15cc0538045018e172461e85d50002000c074876702b21c2c37f85d3147e01acb9e80770dce02d447881112eb2043a08bc0a7008a031c2e48c3d0baa000400180e90ece056438586ff00d65cf4241810d0b06)))) (q (q (ReplayFast.packedGroup 6 0x4cc00480b30202004c00f8031005a024a018c2e7049e071c5ff401f802a015c0018039000204cc1b68009002602cc2b480310cc2007c0b3863e806300e40168013002a02cc08080010266015c001836d0ad202b405a876515f600244088031038e158496e887f00a603bc1774031862a07d2009c0b30072040400081330ad200e405680b500061d9457d82150072000c004801505ce00b44cb92cc800300040598013006207fc02d81010ad215840a68003002a41a46dc80c700c6072401c80090c4e02d400a806104c9018e18295d10551018624f85c680b7000401881ff0ee2009401c80ad016a015c00a80b3099a133c13a8113033e07b41ac88d92a36018a018c013000600e401080ad016a076c03b8afb00620852009c009000600040108015016600640098275210d004e00981da803320440ff40138006000401c802100ae0054059845f002607fc847908700621bac26684cf212a168412b847f038e067c0c48f7120fa21cc0618271143d004e0048003102200c407440098006000401c8021015a015c00a80b305d6030434e81330d1611fc01280e101260c442b08009003207fc40781290026576c0c680c88027000c00a805705d600e409980b30002008406081ff047e01bc056810106c2016a004c0150006015c17580390266000401080c103fe1d4c0094003816615a401c831d0222094c125800100de015c00a806104860c545c18317000607e40328b030011019618e831500c2092405995fd0201018601c831d04a6092c02b80150442076c0a685bb0222008402b83730ac20c545ff80a501c62e0c0b381cd25ba0ac443f8783234d00e6059810d00da005401c806500ae09ac18880810166021403081010b4a00ea036c14b0072019402b801506ea0bf201cc01500ae00e402c80010281018e401821280730054059805708fe024c01b825f002a02cc02b847f012600dc240829f00da1cd413384870d6e17ec22e87510072044c187880d00c500e602b8015007101b600a80b300ae11fc049803708de120417081e5012a195c031d12d016d015e188800100de1e5c5c1805586e200d2018c0010042005405990870592133c16e40258b7207fa00ac00101660444012814300da008402b847900de00540b68e6a802b02cc00a80b500ae0094130806f020221fc02a803104ee0d84003403180420b240c18276804b02cc0888057000200940188063043e01c2031c015004202cc08880570002009404785b9062200c406f80b50236018c0f885450a8614dc5848fcb2c2a0452031c3110166009401880df002a008408880570002023c03784790eca11a423b80b5015a046c22f810110fe09541cd80a700aa027c27f81751016039a012c015000201bc059811100ae0c4423c80b50b6e09e40368633004a018c7318dbd0ac21dc40784063804207042b0877101de2a446e68dc10f16178a012c015022218cc059806d0002008402b80b503fe423c735810101de0094163806280af005403a802104960c4408880b501660c6418d80ef00ae053c029831d04660914071818304ee040218ec27b01650c6e18d80b286330054010824b062202cc18c831b84f6050a18cc11100da09ec11982451a5a34bc05285612d390c462b480b28237005400b41158db60452038c6db00e1039e18d811a811f1b6c073405b80b6023a187c6db12190c268c9808e831f1b6c0c742118db60dea031c6db00c5027604e821085b71b6c16d40318db600c2183c6db294d0bee36d832e80271b6c00941a18db606820a1c143042104b618d812c84f71b6c13d42ef86be08420d4c1a904210bb618d8c6e8023004410842018db608020ccc199042105e60bc821080cb0194108409f813e023a050c0a1042108a636d822885cf0c6c39d42e18db60bea157c6db055d0b7618d8ca882ff05fc10842d78636146a16ac6db13790b4e1878210859b298404741e98db607a20eec6db03b90a7e36d829e834b1b6c0d242c78db61b7a162c6db0cbd0b0e36d84ec83971b6c0e542bf8cfa023a0d8c6db03610ad6047972304210ace937808e8553177c04742a78db65b22152c51f04210a8e5408210852316bc047428f8db654ca144c523011d0a1636d846a85071b6ca8f427d8db6548213bd4bd011d09be927808e84db10940474269a416023a132c6db22b9098626d821084bb1b6c36a417b82f6023a124c83d0421091638f821084871c2c10842378e0a0842113c729042108863918210843b1c44108421b8676023a10ad135011d07fe36d884083eb0c6c1e341c7877a023a0e0c021038105b63c68268822b01c405980150ad2158403784790eca02d423b80ad002e09a40e3831700da21040d781f10b720da429b81fd114a009c08a816c80e302cc00a85690ac201bc01084790eca02d423b80ad038201b413c822b044208bc03881c71082288c1b480e5018d071e0108035212a1f1c84c407180421e2c3c08dcf1b9a200c1c58070838339ac3c58268829701bc000c0b30ad20c5c000411ba11e0b2483e8f710c6223449a640e58bc63702053c01504821ef401084790eca02d405680b30286085412a8569073613fc0a580a71082031e2dc94b8814f052c27f82c9212a373c3e38549213245d4b3587750ee20a44a7183c9014d009623c8765002a02d42348477015a02cc08d945f0a56) (q (ReplayFast.packedGroup 6 0x12012c025000906360c78004830f0844002406b80d600120c1c2db000900060028001060d05fe002800105f505f6000947a82f3068400241758002094202cc059000905c6000835682df09ec002401d800200720b6c001036d05ae116800482cb00045134161840200120acc00116bd055600280010961054e6398004829f001400089c2829700140008228829306fc0024143841200120a0c001055e001209fc00105aa001209ac9e3000904cead98004825722ec002412980022a7a08dc9d9000904564768004821b00040f4800481f3077400240f18df20012077c7c1000903b6000838081cf069400240e380023242070c2c50009036e2a6800481af001400082c280f301e400240d587d60012067c389000903260e58004818f06c400240bf8002065205ec00105c902ee2f68004816f00041538004816b4fdc00240b380020a42056c00500020a3a055c2850009029e00082830009028600280010385027e000827d00090276a588004812f00049f84095a2aa0012049c005000251b2047ce1f000902269ab8004810f097400240858dde0012041c6b100090206357800480ef19c400240758cde0012039c001017d01c60008bc280db00041a7406589820012031c6eb00090186372800480bb130c0024053898e0012020c001152900be3788004803f00042d640138c660012008c4c90009003e0ff8004801310ec3a5822f0175001e0008c62800b00142b48b830012001c2d083af00de003c1d3802106e20f6446291cd0025003e0048188800f0dcc003400983760012003c569000b001400383731315001600280070532003c004801f06c20d6c037804502fe1ea400882a502f2041c113401f80120a640b5400f856a001a002c0050556047414c8005030e02bc075800703520b4c016806f049e0174007837106c201140ac8d36801f04740028299035200b40b24005803e047414c802f000a0edc0008601015e126a002c001005e007c08e83d70082003c3008005093501061eb80070532014a017c01f000e0a6401783d70082014e124907c8083000408e8299001e00b40758005049e126ca2e8072805f007c08e8299076e0ccc179800f08360c1200fc00707c6007c017824905e900be00f83e3000e0a641eb82490365007e0038299001200bc1eb8e6b082e421c10e801e805f008400483e3000e0a641b18199003f08dc3b282a280130924003c02f1316001c0308041003e1684017859b0752014c0c4800901b6236406b802725962d2c1d78315062e01bc4398135008900260008a9f154a123420086b50011018607c801e808300bc041800100a6001c2d0802f0b362a7c010801f018600141788aa5035a23bc4bb81a3022e0ebc03780138656033a002c299015e010402182df000a004c0554053800e01840298aa480c3061c003802f11b2007c02bc0611315014e0038187005e166c00f84852b0e0aac0f682cb01da00ca017c00711b2008400f829901aa036401780af004e4edc000801f01b2035400388d9004e16840c483a701ba2a9435a809d12ee030c54f88ef035a114424784ab09264fc41ff805302aa28f40f6835680a70004003801f0b4206241d380dd154a1ad404e8975242e030c54f897711de06b4228849307fe149c06c80d511b2009c24784ab27e2014c02b835701be04f202bc20f055600ca029d29b050e2d6c17f8872803f001c2d080070042014c00088d9003e2a940f58a9f053206241d7806f0f42228c0178056803f0bc400f8037007f19ac01f819100b7162c04440578532061c0758037015201fc14d405380a6262c003859b031200840888315029221ca004d2390139001e000800716be0004003819500020024003805b152a0584010814d00ae065c13b83950f4a2b9451340098002001c02d8a9502c20e04061806301aa036451383a70d6a02744b9897712f218e44778919032a0534004820b02ee12cc96a400980020534010939f178650e42a582cb02ee047c28383e30011018e000800716f1016e000800700b603745af405b85e2001c14c80eb006e00e201fc66b04c500e60008381032a2d7c03e803a800f008414c803f00720bc402d898b00ae12fc8438007075e085c037405b807e05c401f803905e200840d5898b0d1a01842f28911239a016a030c00101b6035c08982cb01be049c0198043010e4b6a01cc03f007206ac0da403f804200fc17880dd003e479401b80610bca24440dc91cd00ca05345fd807d032e162c01d8395094a018c4a140658526048409287cb074e018e356809c80c30374178834100ae162c22d89bb0ed900fe01c820d017a0d141d3806100c6025c06c81b9033a05340bb811f007e082c013813f0256011415c805280c7015c0ec4061807208341a283a70372067418a817d0ed612fc2a8882500a500e601c81b9002900e62578595004201840618039030e0b2c03185b50a3a4b44475800911ca1192031c021007212bc2ca8911122623a447292d1229a0ffc1f1812680c3008414c80570aa2179448891cd035601840a68bfb04ee05bc02980210f460d841a6890880c3215c02dc3af062a01bc1958af680af0a640c3836680a70ebc037403982a606b2018c0012939007e14c82f106dd005609283df02b9004e050800480130aac0d440038c560c940f84001802a015c00180390002) (ReplayFast.packedGroup 6 0x44200dc159001a01b40a680ed023a006c00f80af0075007e03e8561062e25f200dc159001e05b4006806d029a09dc1cb80ed000a01bc919812d0089003e00d800d837204a2003c00d029a0a5a002c7bd0007003c022800500060084037800706e200ac03a8165026a04340d787970b7201d41b8811106863a443cd80a30252007c0dc801b862a01b2007c0050222000c010806f000e003c18991670036007e03a801f05a21f1c802401f82ca07bc0b6401b8626459c8008111062e011a007c797000b0064002818b000e01bc01080030222006c002800f03ce5c1c009801f004a005c0828032804b01dc33c80e31421003e003806f0042000c088801b000a0094007802903c6044400d8017005a0554008810506b100b600b802d00260cdc50b910e805b005c016803d01fe0b2c4c5803900d60c22016c38d12b200cc29b80a280530094088806f04b605cc00b805906e20114189828d01ca54ec016805e803f0084037825b02e600b400b80cc803707b43cc801303cd00160028501009e01bc0018021000e006c08f801f059e0c5c189941700520d84018861b027e044401080d3001e07dc1bb900080630d842ce850103a200c402e80b5122618e428487bf037227a40d5960d00ce034c0ae402980de012c015401f82221404022941b027a0dc43a0874502d20f9c1f4969c8037044400280070006013c308806f0032008401480250f0e1e64007801b002600dc00f804506e206f4b4e8042803f000c0378007062e007c03580be803700140038003009e184403782bb003601145c18361003f0afc00f4037800e01bc010800300320014014879904d609fc165811302aa012c798402983ce5c1c4eb8013054207b4085827e803f140400f806f0ee200a403a8031027d00a60c985f7131602cc5388268800b001c001806f009a001c001804f0c2201bc05c811100520dc41b08045059e001418b8036800b066c27c812f026e15648ff85790af60124136932d05120b340848773004e1ffc00282348053013c0378003000e00ac03a807109f215648ff8573017e059c0b180290e89013e03780b90032000c00381c500c207840ef804506e200ac03a804f00e201342ac813f23fe06e42b9806d02ce058c07981610ee2035c10580d102b1013e0378003017201840ef804506e200ac03a80070a02018c3a0941b027a5d1405d83c506520cc40af9489009e0fc2030c0612a8e018e28080190006008403780070222018c1468851129a275c325801306e20d843e38b8302a6096400f898b0166003a031c0b9049501860378003000e551c026d18d00e201d40158371170600de0058a4a806306e403640038282095c001400b83722d2a001c003009a0504010806f013e091c847800f00160d84199400b8222000c01886ad009a00dc056800b06d601140fc89870841002e02680210c360aa4007908e8007002c022819b0062018402680ad02820c4c088801303da000c00b80bd0146027c4e940038222004c0f680ad00060064030809f00bd010e045810b0e89002e0188061009a00dc05380ad004201bc00380c500860064005404386060b0415b835100c60df2005c00b055a0c3420f80428017006415682bd05820adc005806306fe0e14021c10b0085002e21a843906721e64085800b1c820442031c2f72a6e0c040654031813e00c2021c111008a0dc430f87450f3223c400540318282091c037803106e200840e74031808a00c4031807300320134056804306260444192805e8087008403780f300860d8400782a90c3501ce00c804d015a041c127831303f1018e0188141002e181c04990828063050400c80af029601342558063006202ac0aa4063895600440a08019015e09ac1c180970271017e127810713a501560998110809b02b401080b70bfa195432b8659013e00643cb818d0306096411e400b828209340fc81fb01460c4c0058098806f02b40108007013e02840a581112132372c6e48f6f0f0e1e643cb908d040e080c7348fd1006e025c54884d509220812025c075017d001e010804b05c60c4c3c6879103361e4c0268007022254ec0524007809a012c3ae875f0e9e0b8c3c687910f060c5c0cd8793000e00dc0468353020a041c0a580c1023219842f3404d80960b8c3c68791062e35ec02681111c1a35ec1018dcd15ba3632026ce0d1a5a081c088404b8f1a011402a806e808702c4135402d991e018c0a8807f1cca03dc031815100fe399407a907900e600b4021809b1ed612ac0958085212a18bc0e4805f049e012c02680e72522009c76382e703ae2044180817b043501fe03f801180220194094407f80e6054407a806320f200b4255812b008605bc03f8f6a82df026c0be4151847601ce03180f500c20544140809b220a010c039415181ea018c83c8043013601ca07ac4ab0c5e0f8c20a826b01c608ec20a8c8f0c5e0f8c255826b00c6054407a80971d8d05466478063082a09047b584ab025618bc1f1826b00ff01fc08894890fad0026004822b045e1f0a055c6070156024c11e41018302054200cc1bb0031014e088826b006600b429b81fd05d20c549ec4019820205bc08885bb0ad2053400c8561031204a40298b83062a1e1c43988b903aa09cc7e48d8106b605fc1458276803315a42b08021022205bc6e683152a7607547e940058032))) (q (ReplayFast.packedGroup 5 0x125c98c92dc803f047400180210076245c4a78029000a007c00b8561288604ec18b8015008a0c54087835b01aa056a014c0030042002408881150d5a4c640bc4027801e00842cd8027036a05ac0164027823a000c007859b000a005c013801f823a000c0028017004200ec48a92950012006400f80290e7a04441d8811501e200f4356866907fe0e4c2548103076e0d6c5c1400f862e000c00c804506b600d401b88390072003c2cd4039823a000c41c807b0596037c0a683150f2e05dc3c68a6305da003432284f703e60be2007c857001e06d201bc2590009006e1d9801b2b0a04441d28185035608c455282230071006e08e80030032001412c84ab002e561c00d944307660e9401081ab0b422d2c07c80138222004c099894912a6473447088070a4a00da00dc561000600640028259062e4c6441c877100f61b2c3668a510c321e7414a8186802b000c00284ab263220e43b886ad0d961b3400d4007802a001a01ec865000d00ee2f280068073046c003403781b6001a019c079000d00c60638006805f1594003402d82ae001a015d311000d00a62828006804b4fe40034023811e001a00fc3e5000d0076228800680131654003400580320014003800900ca0094014806f003e03ac00e907507ca008c013d4430615008e002800700120194014806f004a03ac00e907507ca04740578023007e009c03d92330275002600480258052007c06e89b700ae0ee40128005000e18bc03780210b3600ac2f28839122e215c4a78083019d00960128110805303ec003811d02220414057802d004200a42ca8009022a00bc35688f717f500be003801f136e16540108013022a17943568915094e1f2c94a83ff259621941854029803e00a2016c01f004e00a62cd8023823a02bc05491e511b2008a013c11d015e02a44c581b923ca0484011c02700b61db200fc007030a044401180650026007c002806f0042444441c898b012204c487a401f800a008c014806f005a007c2e585fd0bfe10ec1c98839113500b60038023004201940888185043206ac4c5831506ee0892011c1a7005203ec004c00500de044c0f6817503a60d0407085771072008c0044029800a001c08881a7023a02bc03781850042262c014856102260b2c093817502e21804117883b0f2e0a72015c00700ca08e2014c065004a1e5c8434025800e0194009907e803f01a40c1401b94a218643ce86690c5e00ba007c0070b2a114404e400d8066005c0f8400780320564002806f01da0034036800700360364007820b243d003e0ac801b02ca03740208155001a01b40078051018605b4094802100e2362c48888950286) (q (ReplayFast.packedGroup 4 0x144c5400780060014000867b027a011441c8021000e0d54091800a800f000c002804524d60d6c074898a800b057c000c0030002006c00c8067022e001401b819d000e5a2400089e90006000401081170032001401b819d019200bc09280070062006c03381ed056620e433d877103a2292c01280ef122218bc45588e90f3a00ac3ac852722660112002c001024a000400d80670032008408b803b122223a4002815d0046067406e91cd0112025413789e8800b000c0008021022e00ec48b894f00624c6435680548003006c0018021001e00042cd80090076245c4a789b70ac2001400a9319036a1ab4016400580060474010800f0002166c004803b122223a40a78857004606d4002801728860c2c1dc80910106004a004c00f0002166c004814f0042006406f82cb006e06d400e800d10ae0204a18802f100e052418a8100801b000c08e8019006e06d498c867b0d5a0c2c1dc8d8b122203bc474802b0c5e0ffc0064001804200640a68277074203740bc808702aa00040a680190b7603f408e80190596037c88b8e9b0f2e014a000c00302aa021c0bc80210002445c3cb811107624432007c00f004e007c0148001154a000c0088021062e044402283b106b600cc16c88390b4100a60018019029a001406e8bfb032e161c2b082d7062a) (ReplayFast.packedGroup 2 0x5000206e4003800300420a4c0a280f9028e1dac1d18189100e25d490b893d0221001e00081b900120e6400180210b420e7407c96f912f6233c1ec835b170d000e001883900125a24003800300020084088877b00163f4a003c11d000620e400382530edd002e0dc83768013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39704 : (runProg 6 (evenMask 217) (s39704,get4 s39704 0) p39704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h70 h78 h84 h87 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3232,Z7563,(R u1 Z3 1)⟩,⟨Z992,(R Z4352 u112 112),Z992,Z992⟩,⟨(R u43 Z1789 43),(R Z5234 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z6624,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z176,Z3510,(R Z7674 u24 24),Z176⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z4762 u78 78),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u70 Z1989 70),Z5508,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2762,Z6853,Z2762,Z2762⟩⟩,⟨⟨Z386,Z3712,Z7822,Z386⟩,⟨(R u92 Z1388 92),Z4991,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2155,Z5848,Z2155,Z2155⟩,⟨Z2870,(R Z7227 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R u16 Z683 16),Z3976,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1544,(R Z5116 u78 78),Z1544,Z1544⟩,⟨(R u109 Z2321 109),(R Z6354 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3080 124),Z7453,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3263,Z7597,(R u65 Z30 65)⟩,⟨(R Z1090 u87 87),(R Z4494 u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1862,(R Z5303 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6758,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,Z7702,(R u65 Z232 65)⟩,⟨Z1299,(R Z4817 u87 87),Z1299,Z1299⟩,⟨Z2043,(R (R Z5572 u87 87) u112 112),Z2043,Z2043⟩,⟨Z2781,Z6874,Z2781,Z2781⟩⟩,⟨⟨Z472,Z3767,Z7850,Z472⟩,⟨Z1471,(R Z5060 u78 78),Z1471,Z1471⟩,⟨(R u43 Z2214 43),Z5996,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2886,Z7261,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z781 16),Z4092,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u32 Z1578 32),(R Z5136 u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 Z2337 45),Z6430,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3108 45),Z7474,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3314 u96 96) u112 112),Z7623,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1127 70),Z4644,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1883,(R Z5384 u84 84),Z1883,Z1883⟩,⟨(R u124 Z2662 124),Z6795,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3601,Z7772,(R (R u70 Z299 70) u78 78)⟩,⟨Z1327,(R (R Z4905 u78 78) u84 84),Z1327,Z1327⟩,⟨Z2061,Z5641,Z2061,Z2061⟩,⟨Z2815,Z7098,Z2815,Z2815⟩⟩,⟨⟨(R Z510 u78 78),Z3821,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1504,(R (R Z5079 u78 78) u84 84),Z1504,Z1504⟩,⟨(R u107 Z2237 107),Z6160,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2965,Z7400,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4142 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,(R Z5165 u78 78),Z1614,Z1614⟩,⟨(R u49 Z2490 49),(R Z6478 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3169,(R Z7501 u24 24),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,(R Z7656 u24 24),(R u65 Z128 65)⟩,⟨Z1161,Z4732,Z1161,Z1161⟩,⟨Z1955,(R (R Z5426 u87 87) u112 112),Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R Z6823 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z344,Z3658,Z7789,Z344⟩,⟨(R u92 Z1347 92),(R Z4932 u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2082,(R Z5738 u112 112),Z2082,Z2082⟩,⟨Z2843,(R Z7190 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z576 16),Z3866,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u32 Z1523 32),(R (R Z5097 u78 78) u112 112),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6304 u24 24),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2989,(R Z7425 u24 24),Z2989,Z2989⟩⟩,⟨⟨Z928,(R Z4182 u78 78),Z928,Z928⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5185 u78 78) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6572,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3197,Z7533,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3237,(R Z7569 u24 24),(R u1 Z18 1)⟩,⟨(R (R Z1010 u24 24) u28 28),(R Z4388 u87 87),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u107 Z1819 107),Z5247,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z6660,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3521,(R Z7678 u24 24),(R Z188 u84 84)⟩,⟨Z1255,(R Z4767 u78 78),Z1255,Z1255⟩,⟨Z2006,(R (R Z5527 u87 87) u112 112),Z2006,Z2006⟩,⟨Z2769,Z6857,Z2769,Z2769⟩⟩,⟨⟨(R u70 Z395 70),Z3719,Z7829,(R u70 Z395 70)⟩,⟨(R u92 Z1394 92),Z5010,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2178,(R Z5856 u112 112),Z2178,Z2178⟩,⟨Z2874,(R Z7233 u24 24),Z2874,Z2874⟩⟩,⟨⟨Z750,(R Z3986 u84 84),Z750,Z750⟩,⟨Z1563,(R Z5121 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2325 109),Z6372,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7457,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3272,Z7601,Z35⟩,⟨Z1095,Z4524,Z1095,Z1095⟩,⟨Z1869,(R (R Z5322 u84 84) u112 112),Z1869,Z1869⟩,⟨(R u113 Z2614 113),(R Z6781 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3570,Z7706,(R u70 Z276 70)⟩,⟨Z1305,Z4831,Z1305,Z1305⟩,⟨Z2048,(R Z5582 u87 87),Z2048,Z2048⟩,⟨Z2785,Z6879,Z2785,Z2785⟩⟩,⟨⟨Z484,Z3793,Z484,Z484⟩,⟨Z1487,(R Z5065 u78 78),Z1487,Z1487⟩,⟨(R u43 Z2224 43),Z6012,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2890,Z7270,Z2890,Z2890⟩⟩,⟨⟨(R u16 Z786 16),Z4108,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u32 Z1582 32),(R Z5141 u78 78),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2361 109),Z6442,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),Z7480,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R Z7634 u24 24),(R u65 Z71 65)⟩,⟨Z1132,(R Z4676 u112 112),Z1132,Z1132⟩,⟨Z1887,(R Z5393 u84 84),Z1887,Z1887⟩,⟨(R u124 Z2671 124),Z6803,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z309,Z3616,Z7777,Z309⟩,⟨(R Z1333 u28 28),(R Z4909 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2066,(R Z5658 u112 112),Z2066,Z2066⟩,⟨Z2821,(R Z7117 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z531 43),Z3826,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1509,(R (R (R Z5083 u78 78) u84 84) u112 112),Z1509,Z1509⟩,⟨(R u107 Z2241 107),Z6176,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2971,Z7407,Z2971,Z2971⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4154 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1621 u96 96),(R Z5170 u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2506 113),(R Z6486 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3177,(R Z7506 u24 24),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z158,Z3465,(R Z7661 u24 24),Z158⟩,⟨Z1165,Z4745,Z1165,Z1165⟩,⟨(R u70 Z1973 70),(R Z5449 u112 112),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2734,(R Z6827 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R Z350 u87 87),Z3680,Z7793,(R Z350 u87 87)⟩,⟨Z1351,(R Z4944 u84 84),Z1351,Z1351⟩,⟨Z2091,(R Z5746 u112 112),Z2091,Z2091⟩,⟨Z2851,Z7197,Z2851,Z2851⟩⟩,⟨⟨(R u92 Z607 92),Z3876,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1528,(R (R Z5102 u78 78) u87 87),Z1528,Z1528⟩,⟨(R u45 Z2308 45),Z6316,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,(R Z7429 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R Z933 u84 84),(R Z4233 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,(R Z5192 u78 78),Z1755,Z1755⟩,⟨Z2522,Z6584,Z2522,Z2522⟩,⟨Z3201,Z7537,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3246,(R Z7573 u24 24),(R u65 Z22 65)⟩,⟨Z1044,(R Z4408 u87 87),Z1044,Z1044⟩,⟨Z1833,Z5267,Z1833,Z1833⟩,⟨Z2574,Z6694,Z2574,Z2574⟩⟩,⟨⟨(R Z193 u84 84),Z3531,(R Z7682 u24 24),(R Z193 u84 84)⟩,⟨Z1279,(R Z4790 u84 84),Z1279,Z1279⟩,⟨Z2021,(R (R Z5537 u87 87) u112 112),Z2021,Z2021⟩,⟨Z2773,Z6863,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z3758,Z7836,(R u1 Z414 1)⟩,⟨(R u92 Z1442 92),(R Z5037 u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2201,(R Z5868 u112 112),Z2201,Z2201⟩,⟨Z2878,Z7239,Z2878,Z2878⟩⟩,⟨⟨(R Z772 u80 80),(R Z4050 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5126 u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨Z2329,(R Z6402 u24 24),Z2329,Z2329⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7462,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z3279 32),Z7608,(R u1 Z43 1)⟩,⟨Z1113,Z4546,Z1113,Z1113⟩,⟨Z1875,(R (R (R Z5335 u84 84) u87 87) u112 112),Z1875,Z1875⟩,⟨Z2641,Z6786,Z2641,Z2641⟩⟩,⟨⟨(R u70 Z286 70),Z3577,Z7711,(R u70 Z286 70)⟩,⟨Z1313,Z4868,Z1313,Z1313⟩,⟨Z2052,(R Z5593 u112 112),Z2052,Z2052⟩,⟨Z2796,Z7069,Z2796,Z2796⟩⟩,⟨⟨Z499,Z3800,Z499,Z499⟩,⟨Z1493,(R Z5069 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2228 107),Z6118,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),Z7279,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z4124 u78 78),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1587,(R Z5146 u78 78),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6460 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3143 109),Z7484,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,(R Z7638 u24 24),(R u1 Z100 1)⟩,⟨Z1136,(R Z4696 u112 112),Z1136,Z1136⟩,⟨(R u45 Z1892 45),(R (R Z5403 u84 84) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),Z6811,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z324,Z3620,Z7781,Z324⟩,⟨(R u92 Z1337 92),(R Z4914 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2072,(R Z5688 u112 112),Z2072,Z2072⟩,⟨(R Z2835 u87 87),Z7139,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z548 107),Z3830,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1515,(R (R Z5088 u78 78) u87 87),Z1515,Z1515⟩,⟨(R u43 Z2247 43),Z6198,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,(R Z7411 u24 24),Z2978,Z2978⟩⟩,⟨⟨Z900,(R Z4162 u78 78),Z900,Z900⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5174 u78 78),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2510 113),Z6498,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3184,(R Z7510 u24 24),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z162,Z3493,(R Z7665 u24 24),Z162⟩,⟨(R Z1169 u24 24),(R Z4753 u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1980,Z5479,Z1980,Z1980⟩,⟨Z2749,Z6834,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z358 16),Z3686,Z7797,(R u16 Z358 16)⟩,⟨Z1360,(R Z4961 u112 112),Z1360,Z1360⟩,⟨(R Z2099 u112 112),(R Z5823 u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2861,(R Z7203 u24 24),Z2861,Z2861⟩⟩,⟨⟨(R u45 Z628 45),Z3881,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u32 Z1532 32),(R (R Z5107 u78 78) u87 87),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u45 Z2312 45),Z6334,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7433 u24 24),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z954,(R Z4262 u84 84),Z954,Z954⟩,⟨Z1774,(R Z5201 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z6594,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3205,Z7545,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3259,(R Z7577 u24 24),(R u65 Z26 65)⟩,⟨Z1067,(R Z4420 u87 87),Z1067,Z1067⟩,⟨Z1853,(R Z5287 u112 112),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6710,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3539,(R Z7687 u24 24),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1287,(R Z4797 u84 84),Z1287,Z1287⟩,⟨Z2029,(R (R Z5554 u87 87) u112 112),Z2029,Z2029⟩,⟨Z2777,Z6870,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z3762,Z7842,(R u65 Z446 65)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5050 u112 112),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨Z2205,Z5978,Z2205,Z2205⟩,⟨Z2882,Z7247,Z2882,Z2882⟩⟩,⟨⟨Z776,Z4074,Z776,Z776⟩,⟨(R u32 Z1574 32),(R Z5131 u78 78),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 Z2333 45),Z6418,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7467,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3291 124),Z7618,(R u65 Z63 65)⟩,⟨Z1123,Z4600,Z1123,Z1123⟩,⟨Z1879,(R Z5341 u84 84),Z1879,Z1879⟩,⟨(R Z2653 u60 60),Z6790,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3593,Z7728,(R (R u70 Z295 70) u78 78)⟩,⟨Z1317,(R Z4896 u112 112),Z1317,Z1317⟩,⟨Z2057,Z5626,Z2057,Z2057⟩,⟨Z2809,Z7081,Z2809,Z2809⟩⟩,⟨⟨(R Z506 u78 78),Z3816,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1498,(R (R (R Z5074 u78 78) u84 84) u87 87),Z1498,Z1498⟩,⟨(R u107 Z2233 107),Z6138,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),Z7288,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (R Z4134 u78 78) u87 87),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1591,(R (R Z5160 u78 78) u112 112),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6470 u24 24),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3151 109),(R Z7489 u24 24),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3388,(R Z7652 u24 24),(R u65 Z118 65)⟩,⟨(R u70 Z1141 70),(R Z4706 u112 112),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u109 Z1930 109),(R Z5413 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z6817,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,Z3639,Z7785,Z331⟩,⟨Z1343,(R Z4919 u78 78),Z1343,Z1343⟩,⟨Z2076,(R Z5701 u112 112),Z2076,Z2076⟩,⟨(R Z2839 u87 87),Z7143,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z557 107),Z3847,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1519,(R Z5093 u78 78),Z1519,Z1519⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6220,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2985 124),Z7418,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z907,(R (R Z4170 u78 78) u112 112),Z907,Z907⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),(R Z5179 u78 78),(R u32 (R (R Z1647 u24 24) u28 28) 32),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩,⟨(R u113 Z2514 113),Z6528,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3191,Z7517,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z166,Z3500,(R Z7669 u24 24),Z166⟩,⟨Z1243,(R Z4757 u78 78),Z1243,Z1243⟩,⟨(R u70 Z1985 70),(R Z5499 u112 112),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2756,Z6849,Z2756,Z2756⟩⟩,⟨⟨(R u70 Z380 70),Z3696,Z7811,(R u70 Z380 70)⟩,⟨(R Z1382 u28 28),(R Z4970 u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5838 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u24 24),Z7211,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u109 Z660 109),Z3885,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1536,(R (R Z5111 u78 78) u87 87),Z1536,Z1536⟩,⟨(R u109 Z2316 109),Z6344,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),Z7439,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z4296 u84 84) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1780,(R Z5223 u87 87),Z1780,Z1780⟩,⟨(R u49 Z2531 49),Z6612,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3209,Z7557,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3234,Z7565,(R u1 Z4 1)⟩,⟨Z993,Z4362,Z993,Z993⟩,⟨(R u43 Z1792 43),Z5236,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2552 113),Z6626,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,Z3512,(R Z7675 u24 24),Z178⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R Z4763 u78 78) u112 112),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨Z1990,(R Z5515 u87 87),Z1990,Z1990⟩,⟨Z2763,Z6854,Z2763,Z2763⟩⟩,⟨⟨Z389,Z3713,Z7823,Z389⟩,⟨(R u92 Z1389 92),(R Z4997 u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2175,Z5849,Z2175,Z2175⟩,⟨Z2871,(R Z7229 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R Z696 u6 6),(R Z3978 u78 78),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1550,(R Z5118 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2322 109),(R Z6356 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7454,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3264,Z7598,(R u65 Z31 65)⟩,⟨(R Z1091 u87 87),(R Z4496 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1864,(R Z5305 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z6759,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3563,Z7703,(R u65 Z233 65)⟩,⟨Z1301,(R (R Z4821 u87 87) u112 112),Z1301,Z1301⟩,⟨Z2044,(R (R Z5577 u87 87) u112 112),Z2044,Z2044⟩,⟨Z2782,Z6875,Z2782,Z2782⟩⟩,⟨⟨Z475,Z3769,Z7851,Z475⟩,⟨Z1472,(R Z5061 u78 78),Z1472,Z1472⟩,⟨(R u43 Z2216 43),Z6000,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2887,Z7263,Z2887,Z2887⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4100,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 Z1579 32),(R Z5137 u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 Z2338 45),Z6434,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3115 45),Z7475,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,Z7626,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1128,Z4648,Z1128,Z1128⟩,⟨Z1884,(R (R Z5385 u84 84) u112 112),Z1884,Z1884⟩,⟨(R u124 Z2665 124),Z6797,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z300,Z3613,Z7774,Z300⟩,⟨(R Z1328 u28 28),(R Z4906 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2063,(R Z5643 u112 112),Z2063,Z2063⟩,⟨Z2816,Z7103,Z2816,Z2816⟩⟩,⟨⟨(R Z511 u78 78),Z3823,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1505,(R (R Z5080 u78 78) u84 84),Z1505,Z1505⟩,⟨(R u107 Z2238 107),Z6164,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2966,Z7402,Z2966,Z2966⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4144 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,(R Z5166 u78 78),Z1617,Z1617⟩,⟨(R u49 Z2495 49),(R Z6480 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3171,(R Z7503 u24 24),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,(R Z7657 u24 24),(R u65 Z130 65)⟩,⟨Z1162,(R Z4733 u78 78),Z1162,Z1162⟩,⟨Z1964,(R Z5429 u87 87),Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z6824 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3671,Z7790,(R Z347 u87 87)⟩,⟨(R u92 Z1348 92),Z4935,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2085,Z5741,Z2085,Z2085⟩,⟨Z2845,Z7191,Z2845,Z2845⟩⟩,⟨⟨(R u92 Z594 92),Z3868,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1525,(R Z5098 u78 78),Z1525,Z1525⟩,⟨(R u45 Z2299 45),Z6306,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R Z7426 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R Z930 u84 84),(R Z4184 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1731,(R (R Z5186 u78 78) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6574,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3198,Z7534,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3238,(R Z7570 u24 24),(R u65 Z19 65)⟩,⟨(R (R Z1011 u24 24) u28 28),(R Z4392 u87 87),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u107 Z1827 107),(R Z5253 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6676,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3524,(R Z7679 u24 24),(R Z190 u84 84)⟩,⟨Z1258,Z4771,Z1258,Z1258⟩,⟨Z2017,(R Z5530 u87 87),Z2017,Z2017⟩,⟨Z2770,Z6858,Z2770,Z2770⟩⟩,⟨⟨Z398,Z3733,Z7833,Z398⟩,⟨(R u92 Z1395 92),Z5023,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2180,Z5862,Z2180,Z2180⟩,⟨Z2875,(R Z7234 u24 24),Z2875,Z2875⟩⟩,⟨⟨Z761,Z4008,Z761,Z761⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5122 u78 78) u112 112),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3089 124),Z7458,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z3273 32),Z7602,(R u1 Z37 1)⟩,⟨Z1100,(R Z4533 u112 112),Z1100,Z1100⟩,⟨Z1870,(R Z5326 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6782,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3572,Z7707,(R u70 Z277 70)⟩,⟨Z1306,(R Z4833 u112 112),Z1306,Z1306⟩,⟨Z2049,(R Z5583 u87 87),Z2049,Z2049⟩,⟨Z2786,Z6880,Z2786,Z2786⟩⟩,⟨⟨Z488,Z3794,Z488,Z488⟩,⟨Z1488,(R Z5066 u78 78),Z1488,Z1488⟩,⟨(R u43 Z2225 43),Z6016,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2891,Z7271,Z2891,Z2891⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4116,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1583,(R Z5142 u78 78),Z1583,Z1583⟩,⟨(R u109 Z2363 109),Z6446,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3137 109),Z7481,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z88,Z3328,(R Z7635 u24 24),Z88⟩,⟨(R u70 Z1133 70),(R Z4693 u112 112),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1888,(R (R Z5398 u84 84) u112 112),Z1888,Z1888⟩,⟨(R Z2677 u84 84),Z6805,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z310,Z3617,Z7778,Z310⟩,⟨(R u92 Z1334 92),(R Z4910 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2067,Z5662,Z2067,Z2067⟩,⟨Z2827,Z7119,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z542 107),Z3827,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1510,(R (R Z5084 u78 78) u84 84),Z1510,Z1510⟩,⟨(R u43 Z2243 43),Z6182,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2973 124),Z7408,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4156 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5171 u78 78),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2507 113),(R Z6488 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3180,(R Z7507 u24 24),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z159,Z3488,(R Z7662 u24 24),Z159⟩,⟨Z1166,(R Z4746 u112 112),Z1166,Z1166⟩,⟨Z1975,Z5452,Z1975,Z1975⟩,⟨Z2736,(R Z6828 u24 24),Z2736,Z2736⟩⟩,⟨⟨(R Z351 u87 87),Z3682,Z7794,(R Z351 u87 87)⟩,⟨Z1352,(R Z4946 u84 84),Z1352,Z1352⟩,⟨Z2094,(R Z5809 u112 112),Z2094,Z2094⟩,⟨Z2852,Z7198,Z2852,Z2852⟩⟩,⟨⟨(R u92 Z611 92),Z3878,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1529,(R (R Z5103 u78 78) u87 87),Z1529,Z1529⟩,⟨(R u45 Z2309 45),Z6318,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3018 43),(R Z7430 u24 24),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z934,(R Z4234 u112 112),Z934,Z934⟩,⟨Z1756,(R (R Z5194 u84 84) u87 87),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z6586,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3202,Z7538,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3248,(R Z7574 u24 24),(R u65 Z23 65)⟩,⟨Z1063,(R Z4414 u87 87),Z1063,Z1063⟩,⟨Z1837,Z5278,Z1837,Z1837⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨Z194,Z3533,(R Z7683 u24 24),Z194⟩,⟨Z1281,(R Z4792 u84 84),Z1281,Z1281⟩,⟨Z2022,(R Z5538 u87 87),Z2022,Z2022⟩,⟨Z2774,Z6865,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z3759,Z7838,(R u65 Z434 65)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5042 u112 112),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2202,Z5871,Z2202,Z2202⟩,⟨Z2879,Z7240,Z2879,Z2879⟩⟩,⟨⟨(R Z773 u80 80),(R Z4052 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5127 u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2330 45),(R Z6404 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7463,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z3280 32),Z7611,(R u1 Z44 1)⟩,⟨(R (R Z1116 u6 6) u24 24),Z4552,(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨Z1876,(R (R Z5336 u84 84) u87 87),Z1876,Z1876⟩,⟨Z2647,Z6787,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z289 70),Z3579,Z7714,(R u70 Z289 70)⟩,⟨Z1314,Z4870,Z1314,Z1314⟩,⟨Z2054,(R Z5603 u112 112),Z2054,Z2054⟩,⟨Z2797,Z7073,Z2797,Z2797⟩⟩,⟨⟨Z500,Z3810,Z500,Z500⟩,⟨Z1494,(R Z5071 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2229 107),Z6120,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),Z7282,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4126 u78 78) u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1588,(R Z5147 u78 78),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6462 u24 24),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3145 109),Z7485,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R Z7639 u24 24),(R u65 Z115 65)⟩,⟨(R u70 Z1137 70),(R Z4702 u112 112),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1918 109),(R (R Z5408 u84 84) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z6812,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z325,Z3632,Z7782,Z325⟩,⟨Z1340,(R Z4915 u78 78),Z1340,Z1340⟩,⟨Z2073,(R Z5693 u112 112),Z2073,Z2073⟩,⟨(R Z2836 u87 87),Z7140,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),Z3831,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1516,(R Z5089 u78 78),Z1516,Z1516⟩,⟨(R u43 Z2249 43),Z6200,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2979,Z7414,Z2979,Z2979⟩⟩,⟨⟨Z901,(R Z4164 u78 78),Z901,Z901⟩,⟨(R u32 Z1629 32),(R Z5176 u78 78),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3185,(R Z7511 u24 24),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z163,Z3495,(R Z7666 u24 24),Z163⟩,⟨(R Z1170 u24 24),(R (R Z4754 u78 78) u87 87),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1981,(R Z5489 u112 112),Z1981,Z1981⟩,⟨Z2750,Z6835,Z2750,Z2750⟩⟩,⟨⟨Z360,Z3688,Z7798,Z360⟩,⟨Z1371,Z4964,Z1371,Z1371⟩,⟨(R Z2100 u112 112),(R Z5830 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2862 u24 24),Z7206,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u45 Z634 45),Z3882,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 Z1533 32),(R (R Z5108 u78 78) u87 87),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u109 Z2313 109),Z6336,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7435,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z959,(R Z4266 u84 84),Z959,Z959⟩,⟨Z1775,(R (R Z5203 u84 84) u112 112),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6596,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3206,Z7551,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3260,Z7579,(R u65 Z27 65)⟩,⟨Z1076,(R Z4450 u112 112),Z1076,Z1076⟩,⟨Z1856,(R Z5293 u112 112),Z1856,Z1856⟩,⟨Z2600,Z6712,Z2600,Z2600⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3540,Z7697,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1290,(R Z4798 u84 84),Z1290,Z1290⟩,⟨Z2032,(R (R Z5561 u87 87) u112 112),Z2032,Z2032⟩,⟨Z2778,Z6871,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z449 65),Z3763,Z7844,(R u65 Z449 65)⟩,⟨Z1466,(R (R Z5057 u78 78) u84 84),Z1466,Z1466⟩,⟨Z2206,(R Z5982 u24 24),Z2206,Z2206⟩,⟨Z2883,Z7258,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z778 16),Z4076,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 Z1575 32),(R Z5132 u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 Z2334 45),Z6420,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7468,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3292,Z7619,(R u65 Z64 65)⟩,⟨(R u70 Z1124 70),Z4616,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1880,(R (R Z5347 u84 84) u112 112),Z1880,Z1880⟩,⟨(R Z2654 u60 60),Z6791,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u70 Z296 70),Z3594,Z7732,(R u70 Z296 70)⟩,⟨Z1324,(R Z4897 u112 112),Z1324,Z1324⟩,⟨Z2058,(R Z5627 u112 112),Z2058,Z2058⟩,⟨Z2810,(R Z7083 u24 24),Z2810,Z2810⟩⟩,⟨⟨(R Z507 u78 78),Z3817,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1499,(R (R Z5075 u78 78) u84 84),Z1499,Z1499⟩,⟨(R u107 Z2234 107),Z6140,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,Z7292,Z2942,Z2942⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (R Z4136 u78 78) u87 87),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1592,(R Z5161 u78 78),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6472 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3153,Z7492,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3390,(R Z7653 u24 24),(R u65 Z125 65)⟩,⟨Z1143,(R Z4708 u112 112),Z1143,Z1143⟩,⟨(R u109 Z1931 109),(R Z5414 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z6820 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z333,Z3641,Z7786,Z333⟩,⟨(R u92 Z1344 92),(R Z4920 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2078,(R Z5720 u112 112),Z2078,Z2078⟩,⟨Z2840,Z7144,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z558 107),Z3848,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 Z1520 32),(R Z5094 u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u107 Z2272 107),Z6296,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2986 124),Z7420,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z908,(R (R Z4172 u78 78) u112 112),Z908,Z908⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6530,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3193,Z7521,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z167,Z3501,(R Z7671 u24 24),Z167⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z4759 u78 78),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z1986,(R Z5501 u112 112),Z1986,Z1986⟩,⟨Z2757,Z6850,Z2757,Z2757⟩⟩,⟨⟨(R u70 Z382 70),Z3707,Z7816,(R u70 Z382 70)⟩,⟨(R Z1383 u28 28),(R (R Z4974 u87 87) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5843 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z7214,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z663 109),Z3886,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1537,(R (R Z5113 u78 78) u87 87),Z1537,Z1537⟩,⟨(R u109 Z2317 109),Z6346,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),Z7440,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4312 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1781,(R Z5224 u87 87),Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z6616,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3210,Z7558,Z3210,Z3210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3235,Z7566,(R u1 Z7 1)⟩,⟨Z999,Z4364,Z999,Z999⟩,⟨(R u107 Z1815 107),(R Z5242 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z6628,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z3517,(R Z7676 u24 24),Z182⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z4764 u78 78),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z1996,(R (R Z5516 u87 87) u112 112),Z1996,Z1996⟩,⟨Z2764,Z6855,Z2764,Z2764⟩⟩,⟨⟨(R u70 Z391 70),Z3715,Z7827,(R u70 Z391 70)⟩,⟨(R u92 Z1390 92),Z5006,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2176,(R Z5853 u112 112),Z2176,Z2176⟩,⟨Z2872,(R Z7230 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z724,(R Z3980 u78 78),Z724,Z724⟩,⟨Z1552,(R Z5119 u78 78),Z1552,Z1552⟩,⟨(R u109 Z2323 109),Z6366,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3083 124),Z7455,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3267,Z7599,(R u65 Z32 65)⟩,⟨Z1093,Z4508,Z1093,Z1093⟩,⟨Z1866,(R Z5306 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z6760,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3564,Z7704,(R u65 Z237 65)⟩,⟨Z1302,(R Z4824 u87 87),Z1302,Z1302⟩,⟨Z2046,(R (R Z5579 u87 87) u112 112),Z2046,Z2046⟩,⟨Z2783,Z6876,Z2783,Z2783⟩⟩,⟨⟨Z478,Z3773,Z478,Z478⟩,⟨Z1473,(R Z5062 u78 78),Z1473,Z1473⟩,⟨(R u43 Z2222 43),Z6006,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2888,Z7264,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z784 16),(R Z4102 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 Z1580 32),(R Z5139 u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 Z2339 45),Z6438,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3121 45),Z7478,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,Z7627,(R u65 Z69 65)⟩,⟨(R u70 Z1129 70),(R Z4656 u112 112),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1885,(R Z5388 u84 84),Z1885,Z1885⟩,⟨Z2666,Z6798,Z2666,Z2666⟩⟩,⟨⟨Z307,Z3614,Z7775,Z307⟩,⟨(R Z1330 u28 28),(R (R Z4907 u78 78) u87 87),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2064,(R Z5645 u112 112),Z2064,Z2064⟩,⟨Z2818,(R Z7109 u24 24),Z2818,Z2818⟩⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,⟨Z1506,(R (R Z5081 u78 78) u84 84),Z1506,Z1506⟩,⟨(R u107 Z2239 107),Z6168,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2968 u60 60),Z7403,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4146 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5167 u78 78) u112 112),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2499 49),(R Z6482 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3173,(R Z7504 u24 24),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z139,Z3456,(R Z7658 u24 24),Z139⟩,⟨Z1163,Z4734,Z1163,Z1163⟩,⟨(R Z1965 u6 6),(R Z5438 u112 112),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2726 113),(R Z6825 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z348,Z3672,Z7791,Z348⟩,⟨(R u92 Z1349 92),(R (R Z4938 u84 84) u87 87),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2087,(R Z5743 u112 112),Z2087,Z2087⟩,⟨Z2846,Z7193,Z2846,Z2846⟩⟩,⟨⟨(R u92 Z599 92),Z3874,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1526,(R Z5100 u78 78),Z1526,Z1526⟩,⟨(R u45 Z2300 45),Z6308,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,(R Z7427 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R Z931 u84 84),(R Z4186 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1742,(R Z5188 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2520 113),Z6578,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3199,Z7535,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3239,(R Z7571 u24 24),(R u65 Z20 65)⟩,⟨(R (R Z1014 u24 24) u28 28),(R (R Z4402 u87 87) u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u107 Z1828 107),Z5257,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6686,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3525,(R Z7680 u24 24),(R Z191 u84 84)⟩,⟨Z1275,(R Z4779 u112 112),Z1275,Z1275⟩,⟨Z2018,(R Z5531 u87 87),Z2018,Z2018⟩,⟨Z2771,Z6859,Z2771,Z2771⟩⟩,⟨⟨(R Z404 u80 80),Z3739,Z7834,(R Z404 u80 80)⟩,⟨Z1397,(R Z5024 u112 112),Z1397,Z1397⟩,⟨Z2196,(R Z5864 u112 112),Z2196,Z2196⟩,⟨Z2876,(R Z7236 u24 24),Z2876,Z2876⟩⟩,⟨⟨Z764,(R Z4030 u112 112),Z764,Z764⟩,⟨(R Z1567 u96 96),(R Z5123 u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2327 109),Z6398,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7459,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z3274 32),Z7604,(R u1 Z38 1)⟩,⟨Z1102,(R Z4534 u112 112),Z1102,Z1102⟩,⟨Z1873,(R (R Z5331 u84 84) u87 87),Z1873,Z1873⟩,⟨Z2626,Z6784,Z2626,Z2626⟩⟩,⟨⟨(R u70 Z283 70),Z3574,Z7708,(R u70 Z283 70)⟩,⟨Z1307,(R Z4844 u112 112),Z1307,Z1307⟩,⟨Z2050,(R Z5586 u87 87),Z2050,Z2050⟩,⟨Z2787,Z6882,Z2787,Z2787⟩⟩,⟨⟨Z489,Z3795,Z489,Z489⟩,⟨Z1489,(R Z5067 u78 78),Z1489,Z1489⟩,⟨(R u107 Z2226 107),Z6026,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2892,Z7274,Z2892,Z2892⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4120,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1584,(R (R Z5143 u78 78) u112 112),Z1584,Z1584⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6457 u24 24),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u109 Z3139 109),Z7482,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,(R Z7636 u24 24),(R u1 Z89 1)⟩,⟨Z1134,(R Z4694 u112 112),Z1134,Z1134⟩,⟨Z1889,(R Z5399 u84 84),Z1889,Z1889⟩,⟨Z2681,(R Z6806 u24 24),Z2681,Z2681⟩⟩,⟨⟨Z320,Z3618,Z7779,Z320⟩,⟨(R u92 Z1335 92),(R Z4912 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2068,(R Z5675 u112 112),Z2068,Z2068⟩,⟨Z2830,Z7137,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z545 107),Z3828,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1513,(R (R Z5086 u78 78) u84 84),Z1513,Z1513⟩,⟨(R u43 Z2244 43),(R Z6186 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2975 124),Z7409,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z883,(R Z4158 u78 78),Z883,Z883⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5172 u78 78),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2508 113),(R Z6490 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3181,(R Z7508 u24 24),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z160,Z3489,(R Z7663 u24 24),Z160⟩,⟨Z1167,(R Z4751 u78 78),Z1167,Z1167⟩,⟨(R u70 Z1976 70),(R Z5459 u112 112),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2745,Z6830,Z2745,Z2745⟩⟩,⟨⟨(R Z352 u87 87),Z3683,Z7795,(R Z352 u87 87)⟩,⟨Z1353,(R (R Z4947 u84 84) u112 112),Z1353,Z1353⟩,⟨(R Z2096 u112 112),(R Z5810 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2854,Z7200,Z2854,Z2854⟩⟩,⟨⟨(R Z613 u80 80),Z3879,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1530 32),(R (R Z5104 u78 78) u87 87),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u45 Z2310 45),Z6320,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3019 43),(R Z7431 u24 24),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z936,(R Z4236 u112 112),Z936,Z936⟩,⟨Z1768,(R Z5196 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3203,Z7541,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3252,(R Z7575 u24 24),(R u65 Z24 65)⟩,⟨Z1064,(R Z4416 u87 87),Z1064,Z1064⟩,⟨Z1849,(R Z5280 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6706,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3536,(R Z7684 u24 24),(R u1 Z206 1)⟩,⟨Z1283,(R Z4793 u84 84),Z1283,Z1283⟩,⟨Z2025,(R Z5541 u87 87),Z2025,Z2025⟩,⟨Z2775,Z6867,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3760,Z7839,(R u65 Z437 65)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5047 u112 112),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2203,Z5972,Z2203,Z2203⟩,⟨Z2880,Z7244,Z2880,Z2880⟩⟩,⟨⟨(R Z774 u80 80),(R Z4068 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1572,(R Z5129 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3095 124),Z7464,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z3284 32),Z7612,(R u1 Z45 1)⟩,⟨(R (R Z1119 u6 6) u24 24),Z4592,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨Z1877,(R (R Z5338 u84 84) u87 87),Z1877,Z1877⟩,⟨(R Z2650 u60 60),Z6788,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u70 Z292 70),Z3589,Z7719,(R u70 Z292 70)⟩,⟨Z1315,(R Z4889 u112 112),Z1315,Z1315⟩,⟨Z2055,Z5606,Z2055,Z2055⟩,⟨Z2807,Z7077,Z2807,Z2807⟩⟩,⟨⟨Z501,Z3811,Z501,Z501⟩,⟨Z1495,(R Z5072 u78 78),Z1495,Z1495⟩,⟨(R u107 Z2230 107),(R Z6124 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),Z7283,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R Z4130 u78 78),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨Z1589,(R Z5157 u78 78),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6464 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3147 109),Z7487,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R Z7641 u24 24),(R u65 Z116 65)⟩,⟨(R u70 Z1138 70),(R Z4704 u112 112),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u109 Z1924 109),(R (R Z5410 u84 84) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z6813,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,Z3633,Z7783,Z328⟩,⟨Z1341,(R (R Z4916 u78 78) u112 112),Z1341,Z1341⟩,⟨Z2074,(R Z5698 u112 112),Z2074,Z2074⟩,⟨(R Z2837 u87 87),Z7141,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),Z3842,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1517,(R Z5090 u78 78),Z1517,Z1517⟩,⟨(R u43 Z2251 43),Z6204,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2983 124),Z7415,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z905,(R Z4166 u78 78),Z905,Z905⟩,⟨(R u32 (R u16 Z1635 16) 32),(R Z5177 u78 78),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2512 113),Z6504,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3186,Z7513,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z164,Z3496,(R Z7667 u24 24),Z164⟩,⟨(R Z1172 u24 24),(R Z4755 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u70 Z1982 70),Z5492,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2754,Z6837,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z362 16),Z3690,Z7803,(R u16 Z362 16)⟩,⟨Z1375,(R Z4967 u87 87),Z1375,Z1375⟩,⟨(R Z2101 u112 112),(R Z5831 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z2864 u24 24),Z7207,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u109 Z657 109),Z3883,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1534 32),(R (R Z5109 u78 78) u87 87),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2314 109),Z6340,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7436,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z962,(R Z4270 u84 84),Z962,Z962⟩,⟨Z1778,(R Z5217 u112 112),Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z6598,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3207,Z7552,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3261,Z7582,(R u65 Z28 65)⟩,⟨Z1077,(R Z4452 u112 112),Z1077,Z1077⟩,⟨Z1858,Z5294,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6739,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3542,Z7699,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1292,(R Z4808 u112 112),Z1292,Z1292⟩,⟨Z2038,(R (R Z5567 u87 87) u112 112),Z2038,Z2038⟩,⟨Z2779,Z6872,Z2779,Z2779⟩⟩,⟨⟨Z455,Z3764,Z7845,Z455⟩,⟨Z1467,(R Z5058 u78 78),Z1467,Z1467⟩,⟨(R u43 Z2212 43),(R Z5984 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2884,Z7259,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z779 16),Z4078,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u32 Z1576 32),(R (R Z5133 u78 78) u112 112),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u45 Z2335 45),Z6422,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3099 124),Z7469,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3295 124),Z7620,(R u65 Z65 65)⟩,⟨Z1125,Z4624,Z1125,Z1125⟩,⟨Z1881,(R (R Z5358 u84 84) u112 112),Z1881,Z1881⟩,⟨(R u124 Z2659 124),Z6792,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3595,Z7770,(R (R u70 Z297 70) u78 78)⟩,⟨Z1325,Z4899,Z1325,Z1325⟩,⟨Z2059,(R Z5633 u112 112),Z2059,Z2059⟩,⟨Z2811,Z7086,Z2811,Z2811⟩⟩,⟨⟨(R Z508 u78 78),Z3818,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1500,(R (R Z5076 u78 78) u84 84),Z1500,Z1500⟩,⟨(R u107 Z2235 107),Z6148,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,Z7398,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4138 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,(R Z5163 u78 78),Z1610,Z1610⟩,⟨(R u16 Z2455 16),(R Z6474 u24 24),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3158,Z7493,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,(R Z7654 u24 24),(R u65 Z126 65)⟩,⟨Z1159,Z4720,Z1159,Z1159⟩,⟨Z1939,(R Z5417 u84 84),Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R Z6821 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z3653,Z7787,Z335⟩,⟨(R u92 Z1345 92),(R Z4921 u84 84),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2079,Z5723,Z2079,Z2079⟩,⟨Z2841,Z7169,Z2841,Z2841⟩⟩,⟨⟨Z559,Z3854,Z559,Z559⟩,⟨(R u32 Z1521 32),(R Z5095 u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6298,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2987 124),Z7422,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z926,(R Z4174 u78 78),Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6532,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3195,Z7531,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z172,Z3505,(R Z7672 u24 24),Z172⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R Z4760 u78 78),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u70 Z1987 70),(R Z5502 u112 112),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2759,Z6851,Z2759,Z2759⟩⟩,⟨⟨(R u70 Z383 70),Z3708,Z7817,(R u70 Z383 70)⟩,⟨(R Z1385 u28 28),Z4980,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5845 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2868,(R Z7215 u24 24),Z2868,Z2868⟩⟩,⟨⟨(R u109 Z664 109),Z3887,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1538,(R (R Z5114 u78 78) u87 87),Z1538,Z1538⟩,⟨(R u109 Z2319 109),Z6348,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3044 107),Z7442,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z986 u84 84),Z4318,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1782,(R (R Z5230 u87 87) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6618,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,Z7559,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3236,(R Z7567 u24 24),(R u1 Z8 1)⟩,⟨Z1005,(R Z4376 u87 87),Z1005,Z1005⟩,⟨(R u107 Z1818 107),Z5245,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z6638,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z185,Z3519,(R Z7677 u24 24),Z185⟩,⟨Z1254,(R Z4766 u78 78),Z1254,Z1254⟩,⟨Z2003,(R Z5521 u87 87),Z2003,Z2003⟩,⟨Z2768,Z6856,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z392 70),Z3716,Z7828,(R u70 Z392 70)⟩,⟨(R u92 Z1391 92),(R Z5007 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2177,(R Z5855 u112 112),Z2177,Z2177⟩,⟨Z2873,(R Z7231 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u16 Z732 16),Z3984,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1554,(R Z5120 u78 78),Z1554,Z1554⟩,⟨(R u109 Z2324 109),Z6368,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7456,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u32 Z3268 32),Z7600,(R u65 Z34 65)⟩,⟨(R Z1094 u87 87),Z4512,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1867,Z5308,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6780,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3569,Z7705,(R u65 Z239 65)⟩,⟨Z1304,(R Z4825 u87 87),Z1304,Z1304⟩,⟨Z2047,(R (R Z5580 u87 87) u112 112),Z2047,Z2047⟩,⟨Z2784,Z6877,Z2784,Z2784⟩⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,⟨Z1477,(R Z5064 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2223 43),Z6008,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,Z7267,Z2889,Z2889⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4104 u112 112),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 Z1581 32),(R Z5140 u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u109 Z2360 109),Z6440,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3125 45),Z7479,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,Z7629,(R u65 Z70 65)⟩,⟨(R u70 Z1131 70),(R Z4674 u112 112),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1886,(R (R Z5392 u84 84) u112 112),Z1886,Z1886⟩,⟨(R u124 Z2668 124),Z6800,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z308,Z3615,Z7776,Z308⟩,⟨Z1332,(R Z4908 u78 78),Z1332,Z1332⟩,⟨Z2065,(R Z5646 u112 112),Z2065,Z2065⟩,⟨Z2819,(R Z7114 u24 24),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),Z3825,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1507,(R (R Z5082 u78 78) u84 84),Z1507,Z1507⟩,⟨(R u107 Z2240 107),Z6174,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2970 u60 60),Z7405,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4148 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5168 u78 78),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2505 49),(R Z6484 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3176,(R Z7505 u24 24),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z141,Z3458,(R Z7659 u24 24),Z141⟩,⟨Z1164,(R Z4737 u87 87),Z1164,Z1164⟩,⟨(R Z1967 u6 6),Z5441,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2731,(R Z6826 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u87 87),Z3677,Z7792,(R Z349 u87 87)⟩,⟨Z1350,(R Z4943 u84 84),Z1350,Z1350⟩,⟨Z2088,(R Z5745 u112 112),Z2088,Z2088⟩,⟨Z2848,Z7194,Z2848,Z2848⟩⟩,⟨⟨(R u92 Z605 92),Z3875,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1527,(R Z5101 u78 78),Z1527,Z1527⟩,⟨(R u45 Z2307 45),Z6314,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2997,(R Z7428 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R Z932 u84 84),(R Z4188 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1754,(R Z5189 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z6582,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3200,Z7536,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3241,(R Z7572 u24 24),(R u65 Z21 65)⟩,⟨Z1042,(R (R Z4404 u87 87) u112 112),Z1042,Z1042⟩,⟨(R u107 Z1830 107),(R Z5263 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),Z6688,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3527,(R Z7681 u24 24),(R Z192 u84 84)⟩,⟨Z1278,(R (R Z4785 u84 84) u87 87),Z1278,Z1278⟩,⟨Z2020,(R Z5535 u87 87),Z2020,Z2020⟩,⟨Z2772,Z6862,Z2772,Z2772⟩⟩,⟨⟨Z406,Z3756,Z7835,Z406⟩,⟨Z1412,(R Z5031 u112 112),Z1412,Z1412⟩,⟨Z2199,(R Z5865 u112 112),Z2199,Z2199⟩,⟨Z2877,(R Z7237 u24 24),Z2877,Z2877⟩⟩,⟨⟨Z767,(R Z4032 u112 112),Z767,Z767⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5125 u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2328 109),Z6400,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3092 124),Z7460,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3278,Z7606,(R u1 Z39 1)⟩,⟨Z1104,(R Z4536 u112 112),Z1104,Z1104⟩,⟨Z1874,(R (R Z5333 u84 84) u87 87),Z1874,Z1874⟩,⟨Z2628,Z6785,Z2628,Z2628⟩⟩,⟨⟨(R u70 Z285 70),Z3575,Z7710,(R u70 Z285 70)⟩,⟨Z1312,(R Z4854 u112 112),Z1312,Z1312⟩,⟨Z2051,Z5587,Z2051,Z2051⟩,⟨Z2795,Z6883,Z2795,Z2795⟩⟩,⟨⟨Z495,Z3799,Z495,Z495⟩,⟨Z1490,(R (R Z5068 u78 78) u112 112),Z1490,Z1490⟩,⟨(R u107 Z2227 107),Z6028,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2893,Z7278,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z790 16),(R Z4122 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1585,(R Z5144 u78 78),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6458 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3141 109),Z7483,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,(R Z7637 u24 24),(R u1 Z91 1)⟩,⟨(R u70 Z1135 70),(R Z4695 u112 112),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1890,(R Z5402 u84 84),Z1890,Z1890⟩,⟨(R u49 Z2682 49),Z6809,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z323,Z3619,Z7780,Z323⟩,⟨(R u92 Z1336 92),(R Z4913 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2069,(R Z5682 u112 112),Z2069,Z2069⟩,⟨Z2834,Z7138,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z547 107),Z3829,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1514,(R (R Z5087 u78 78) u84 84),Z1514,Z1514⟩,⟨(R u43 Z2246 43),Z6190,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2976 124),Z7410,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z894,(R Z4160 u78 78),Z894,Z894⟩,⟨(R Z1624 u87 87),(R (R Z5173 u78 78) u112 112),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2509 113),(R Z6492 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3182,(R Z7509 u24 24),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z161,Z3491,(R Z7664 u24 24),Z161⟩,⟨Z1168,(R (R Z4752 u78 78) u84 84),Z1168,Z1168⟩,⟨(R u70 Z1979 70),Z5462,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2748,Z6833,Z2748,Z2748⟩⟩,⟨⟨Z353,Z3684,Z7796,Z353⟩,⟨Z1358,(R Z4950 u84 84),Z1358,Z1358⟩,⟨(R Z2097 u112 112),Z5816,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2857,Z7201,Z2857,Z2857⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨(R u32 Z1531 32),(R (R Z5106 u78 78) u87 87),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u45 Z2311 45),Z6332,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7432 u24 24),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z941,(R (R Z4258 u84 84) u87 87),Z941,Z941⟩,⟨Z1771,(R Z5197 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3204,Z7544,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3258,(R Z7576 u24 24),(R u65 Z25 65)⟩,⟨Z1065,(R Z4418 u87 87),Z1065,Z1065⟩,⟨Z1850,Z5281,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6708,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3538,(R Z7686 u24 24),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1286,(R (R Z4794 u84 84) u112 112),Z1286,Z1286⟩,⟨Z2028,(R Z5552 u87 87),Z2028,Z2028⟩,⟨Z2776,Z6869,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),Z3761,Z7841,(R u65 Z440 65)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5049 u112 112),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2204,Z5976,Z2204,Z2204⟩,⟨Z2881,Z7246,Z2881,Z2881⟩⟩,⟨⟨(R Z775 u80 80),Z4070,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1573 32),(R Z5130 u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2332 45),Z6414,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7466,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3285 u60 60),Z7613,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1122,Z4596,Z1122,Z1122⟩,⟨Z1878,(R (R Z5339 u84 84) u87 87),Z1878,Z1878⟩,⟨Z2651,Z6789,Z2651,Z2651⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3591,Z7723,(R (R u70 Z294 70) u78 78)⟩,⟨Z1316,(R Z4894 u112 112),Z1316,Z1316⟩,⟨Z2056,(R Z5620 u112 112),Z2056,Z2056⟩,⟨Z2808,Z7078,Z2808,Z2808⟩⟩,⟨⟨Z505,Z3813,Z505,Z505⟩,⟨Z1497,(R (R Z5073 u78 78) u84 84),Z1497,Z1497⟩,⟨(R u107 Z2232 107),Z6136,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),Z7285,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z4132 u78 78),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1590,(R Z5158 u78 78),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6466 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3150 109),Z7488,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R Z7642 u24 24),(R u65 Z117 65)⟩,⟨(R u70 Z1140 70),(R Z4705 u112 112),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1925 109),(R (R Z5411 u84 84) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),Z6814,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z330,Z3635,Z7784,Z330⟩,⟨Z1342,(R Z4917 u78 78),Z1342,Z1342⟩,⟨Z2075,(R Z5700 u112 112),Z2075,Z2075⟩,⟨(R Z2838 u87 87),Z7142,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),Z3845,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1518,(R Z5091 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2270 107),Z6218,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2984 124),Z7417,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z906,(R Z4168 u78 78),Z906,Z906⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (R Z5178 u78 78) u112 112),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3188,Z7514,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z165,Z3498,(R Z7668 u24 24),Z165⟩,⟨(R Z1173 u24 24),(R Z4756 u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u70 Z1984 70),(R Z5494 u112 112),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2755,Z6848,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z371 16),Z3691,Z7810,(R u16 Z371 16)⟩,⟨(R Z1381 u28 28),(R Z4968 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5837,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u24 24),Z7210,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u109 Z659 109),Z3884,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1535 32),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2315 109),Z6342,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3037 107),Z7438,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z4294 u84 84) u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1779,Z5220,Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z6600,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3208,Z7556,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3262,Z7587,(R u65 Z29 65)⟩,⟨(R Z1089 u87 87),Z4484,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1859,(R Z5298 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6742,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3543,Z7701,(R u65 Z231 65)⟩,⟨Z1293,(R Z4815 u87 87),Z1293,Z1293⟩,⟨Z2041,(R Z5570 u87 87),Z2041,Z2041⟩,⟨Z2780,Z6873,Z2780,Z2780⟩⟩,⟨⟨Z459,Z3765,Z7848,Z459⟩,⟨Z1468,(R (R Z5059 u78 78) u87 87),Z1468,Z1468⟩,⟨(R u43 Z2213 43),Z5994,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2885,Z7260,Z2885,Z2885⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4080,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 Z1577 32),(R Z5134 u78 78),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,Z7470,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u124 Z3301 124),Z7622,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1126,Z4636,Z1126,Z1126⟩,⟨Z1882,(R (R Z5368 u84 84) u112 112),Z1882,Z1882⟩,⟨Z2660,(R Z6794 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3596,Z7771,(R (R u70 Z298 70) u78 78)⟩,⟨Z1326,(R Z4904 u78 78),Z1326,Z1326⟩,⟨Z2060,(R Z5638 u112 112),Z2060,Z2060⟩,⟨Z2812,(R Z7095 u24 24),Z2812,Z2812⟩⟩,⟨⟨Z509,Z3820,Z509,Z509⟩,⟨Z1503,(R (R Z5077 u78 78) u84 84),Z1503,Z1503⟩,⟨(R u107 Z2236 107),Z6156,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2956,(R Z7399 u24 24),Z2956,Z2956⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4140 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,(R Z5164 u78 78),Z1611,Z1611⟩,⟨Z2456,(R Z6476 u24 24),Z2456,Z2456⟩,⟨Z3165,Z7495,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R Z7655 u24 24),(R u65 Z127 65)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨Z1943,(R Z5418 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6822 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z3654,Z7788,Z341⟩,⟨(R u92 Z1346 92),Z4922,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2081,(R Z5733 u112 112),Z2081,Z2081⟩,⟨Z2842,Z7188,Z2842,Z2842⟩⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,⟨(R u32 Z1522 32),(R Z5096 u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u107 Z2277 107),(R Z6302 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z2988 124),(R Z7423 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z927,(R Z4176 u78 78),Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5183 u78 78) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6570,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3196,Z7532,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z174,Z3506,(R Z7673 u24 24),Z174⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z4761 u78 78),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u70 Z1988 70),Z5504,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2760,Z6852,Z2760,Z2760⟩⟩,⟨⟨Z385,Z3710,Z7819,Z385⟩,⟨(R u92 Z1387 92),(R Z4986 u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5846 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,Z7218,Z2869,Z2869⟩⟩,⟨⟨(R Z665 u78 78),Z3889,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1539,(R Z5115 u78 78),Z1539,Z1539⟩,⟨(R u109 Z2320 109),Z6350,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3045 107),Z7443,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4350 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1784,(R Z5233 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z6620,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3220,Z7560,Z3220,Z3220⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39704 ok39704)
