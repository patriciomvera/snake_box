import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s40280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 8781415867995595816972) (lf 57349)) (node (lf 26940786663433) (lf 105564055928896) (lf 140753863868476) (lf 26940786663433)) (node (lf 141300197695665) (lf 7084387486198430908456) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443580645) (lf 9150512914241415659596) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 747685509006147604) (lf 79791760605869319544422404)) (node (lf 130304007577765) (lf 954855485616750616) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 918839888643194944) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1098994317488193556) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 89620801110040) (lf 1071961175657136190) (lf 1812111379)) (node (lf 16443187379) (lf 1135019264605519896) (lf 16443187379) (lf 16443187379)) (node (lf 64327135043605) (lf 112157702848558) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 140751649882174) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120957017686156) (lf 109962706837576) (lf 8707664936990316838954) (lf 120957017686156)) (node (lf 1531963) (lf 9297996769550045495326) (lf 1531963) (lf 1531963)) (node (lf 1126020867216195738) (lf 8265042167208377647162) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 14020088513050138345532) (lf 6567833598545164107784) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204363) (lf 3522857) (lf 8707908114877520871436) (lf 1204363)) (node (lf 97318121824421) (lf 1135017070347386952) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 7822320299542938452008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1135020364117442638) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3490145) (lf 792724804620124198) (lf 5033517067)) (node (lf 34637904994319) (lf 100059182383128) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 112161729675340) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598572) (lf 950357389050527782) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295408773) (lf 123156241842200) (lf 8560036937906308562980) (lf 14295408773)) (node (lf 34638441930791) (lf 6715371534432717832222) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 7084387493895012302902) (lf 974871) (lf 974871)) (node (lf 2023667) (lf 8707493781512778776584) (lf 2023667) (lf 2023667))) (node (node (lf 855771900802154638) (lf 107214597963822) (lf 8560118009296671146032) (lf 855771900802154638)) (node (lf 1126004372998078618) (lf 7822338308443889827870) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810637) (lf 1008908578629353530) (lf 1810637) (lf 1810637)) (node (lf 17248936127) (lf 8781478916191355863048) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 8781388847497343172622) (lf 10000343173)) (node (lf 101716705222793) (lf 1117009268907638868) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893181639) (lf 9150593959243499175976) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 116009215262728) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11610988677) (lf 3244397) (lf 1071950180540858410) (lf 11610988677)) (node (lf 3288719401) (lf 1008906378532012056) (lf 3288719401) (lf 3288719401)) (node (lf 130855776895118) (lf 837769590141796398) (lf 130855776895118) (lf 130855776895118)) (node (lf 62129856913457) (lf 140751649718314) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48932092846089) (lf 918841536971112478) (lf 8781695104366632828964) (lf 48932092846089)) (node (lf 135802505322663) (lf 918828892587393054) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 7822320307239519846454) (lf 5973385241) (lf 5973385241)) (node (lf 141303956283609) (lf 747685508200841224) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1351717) (lf 918841538581725238) (lf 1153049059767681072) (lf 1351717)) (node (lf 34638576148527) (lf 94569274654760) (lf 34638576148527) (lf 34638576148527)) (node (lf 942181) (lf 918839884616663104) (lf 942181) (lf 942181)) (node (lf 141303956119745) (lf 720654015100207116) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 7010555459613533536270) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 819741997224149016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 900819992575541302) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 116007872462860) (lf 7315742795) (lf 7315742795))) (node (node (lf 927828394254614662) (lf 3252619) (lf 1044932980823097394) (lf 927828394254614662)) (node (lf 105564995944616) (lf 1008911876090232856) (lf 105564995944616) (lf 105564995944616)) (node (lf 7584096333) (lf 900825483422728238) (lf 7584096333) (lf 7584096333)) (node (lf 68727597867123) (lf 140751649783858) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671579275) (lf 1008898681950502947) (lf 855775192826740774) (lf 10671579275)) (node (lf 66524816023577) (lf 7084369466302363254814) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007709) (lf 1008906379606097974) (lf 1007709) (lf 1007709)) (node (lf 16980599019) (lf 8781388844198808289288) (lf 16980599019) (lf 16980599019))) (node (node (lf 88859811120682653817520134) (lf 918841538850160698) (lf 1098979471933276216) (lf 88859811120682653817520134)) (node (lf 35738356260921) (lf 918826688060964904) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925283) (lf 9150503904843137646664) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 87970325954572) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3522847) (lf 7231916387398939181068) (lf 155655)) (node (lf 57727112241161) (lf 918844288233209928) (lf 1153051260133146692) (lf 57727112241161)) (node (lf 1153027620231119024) (lf 8264979106917989695528) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676933) (lf 9298113888429124780108) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960357789828) (lf 3424599) (lf 1062937482922655764) (lf 109960357789828)) (node (lf 1062946280693907620) (lf 1134999473395925016) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 105564659908672) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408036) (lf 116010289201200) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10134659219) (lf 13086605336) (lf 1062977066146562152) (lf 10134659219)) (node (lf 12416491669) (lf 1008922871206674456) (lf 12416491669) (lf 12416491669)) (node (lf 102762974708232082422267924) (lf 113257214492718) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549861) (lf 1099005866588143720) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399822) (lf 116561320181844) (lf 140748897353770) (lf 10551960982613777399822)) (node (lf 33539064487963) (lf 8265006123018195828766) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389402717) (lf 7822338323837052616762) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 7231916385199915925512) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 1153051256375050252) (lf 7158066364012550996100)) (node (lf 101716705222823) (lf 1008918477656555596) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907840344261) (lf 9298059825442386935848) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 1117009263874408532) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3195235) (lf 855775199403425830) (lf 13624254603)) (node (lf 61026049810471) (lf 112155286683672) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 113261241303118) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135037413527748780) (lf 1062965521677123622) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2080579607) (lf 136352529055768) (lf 7010528450110397169700) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 7527028273677414498334) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 8264979114614571089974) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 6051171642093026263048) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454623) (lf 112163272884270) (lf 855780690384879664) (lf 123708011454623)) (node (lf 68723839311931) (lf 9298077834343338311710) (lf 68723839311931) (lf 68723839311931)) (node (lf 778271) (lf 1135009369001164858) (lf 778271) (lf 778271)) (node (lf 140754267586750) (lf 882780298319200264) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 747675607495917582) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 1117015863829921888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 9298275998224501112872) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 950357387037261832) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891447050372) (lf 3162479) (lf 828759099197292592) (lf 918828891447050372)) (node (lf 7583703087) (lf 864793387331960856) (lf 7583703087) (lf 7583703087)) (node (lf 6510207053) (lf 1008906378532012078) (lf 6510207053) (lf 6510207053)) (node (lf 7584194609) (lf 950363986791481392) (lf 7584194609) (lf 7584194609))) (node (node (lf 84628054252196339615170568) (lf 1008913529518686238) (lf 7010528451209908797478) (lf 84628054252196339615170568)) (node (lf 9076626847213796245654) (lf 1116987276192055326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 9298059833138968330294) (lf 8120901705) (lf 8120901705)) (node (lf 141303956054201) (lf 828750301493657608) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1315106069256880132) (lf 1008913531129298998) (lf 1153052358302613552) (lf 1315106069256880132)) (node (lf 106115691405495) (lf 900814494748966952) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 8265069192104676802624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 6493893502061884063756) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 8781442890692871716878) (lf 11208351879)) (node (lf 837764100167843978) (lf 918821190502694936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1044953874296258756) (lf 100067101769782) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7181262891) (lf 950352989393338382) (lf 7181262891) (lf 7181262891))) (node (node (lf 927828394254614662) (lf 3449251) (lf 882806692772347960) (lf 927828394254614662)) (node (lf 11289920813158002606098) (lf 918844280247222296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 794697) (lf 1008911876090232878) (lf 794697) (lf 794697)) (node (lf 66528306045013) (lf 1062965522885083192) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10805797013) (lf 92369916395560) (lf 1153025969352065062) (lf 10805797013)) (node (lf 11511308765289750265880) (lf 8264961087021922041886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1007643) (lf 1135007169977909302) (lf 1007643) (lf 1007643)) (node (lf 2056379) (lf 6789149491433807593480) (lf 2056379) (lf 2056379))) (node (node (lf 127005875298439) (lf 1008913531397734458) (lf 8781713129760258621496) (lf 127005875298439)) (node (lf 11806208975238779568176) (lf 1116985074618056744) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 9150512912042392404040) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1071944681640542220) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1153018271025725452) (lf 1138821)) (node (lf 31338833158153) (lf 954873085252239432) (lf 1153052362060709992) (lf 31338833158153)) (node (lf 565315) (lf 7379562412976084877352) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1117004865827897420) (lf 15369543845) (lf 15369543845))) (node (node (lf 109962438189188) (lf 3391835) (lf 792723705108496420) (lf 109962438189188)) (node (lf 1062946280693858444) (lf 105564659515416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7315497029) (lf 927851485944463432) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639757) (lf 130856044986478) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 107214866432024) (lf 1071986464424575084) (lf 1220629)) (node (lf 101167016476820) (lf 123152819290136) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406084) (lf 116555749425198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 720652915320127496) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615247) (lf 11543642147) (lf 8781695107665167712298) (lf 88521357615247)) (node (lf 94905178124558541550600218) (lf 7527172388865490616350) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305045) (lf 9298077849736501100602) (lf 15101305045) (lf 15101305045)) (node (lf 1153060609606910172) (lf 1153018270757289992) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 792721504877281294) (lf 4630585349)) (node (lf 128105521160359) (lf 1135019269370642508) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377247941) (lf 9150503887250951602216) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 1135030259722092640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3178857) (lf 1098969579281874982) (lf 11476885643)) (node (lf 34637770711055) (lf 7516569624) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097415308) (lf 1117009267364134996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110620845065368920025317422) (lf 950360687853895722) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 94568940027934) (lf 8781442902787499622436) (lf 10671546515)) (node (lf 105015777091751) (lf 756691606333358110) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 7379562420672666271798) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164280) (lf 6789041405042750504968) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 303139) (lf 10939662382) (lf 8560145030894435418160) (lf 303139)) (node (lf 173731159212093) (lf 954849989938020382) (lf 173731159212093) (lf 173731159212093)) (node (lf 141302345441441) (lf 7822320312737077985344) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050873) (lf 8560145008904202862600) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 1153012773601722382) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 136350381572208) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 112161729380398) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 116007604027400) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080497671) (lf 3441009) (lf 1044931881311469616) (lf 2080497671)) (node (lf 7583834161) (lf 954865381221548056) (lf 7583834161) (lf 7583834161)) (node (lf 7583948873) (lf 864793387331960878) (lf 7583948873) (lf 7583948873)) (node (lf 7852679219) (lf 1098994319367241776) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080595987) (lf 1135014319085289502) (lf 792724797909237798) (lf 2080595987)) (node (lf 35737953558569) (lf 864777994169073694) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 9150503894947532996662) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 1062937482117349384) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11611185285) (lf 1135014320695902262) (lf 140749434224690) (lf 11611185285)) (node (lf 12953575607) (lf 1008900885806055464) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1008911877164236864) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 8707502790911056789516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 8781478919489890746382) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 86868935032856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1044953874296258696) (lf 900822191598796858) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726091) (lf 116008006680590) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288457225) (lf 3219847) (lf 1098979474886524984) (lf 3288457225)) (node (lf 16308953267) (lf 109958679560216) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 927851479636181038) (lf 696403) (lf 696403)) (node (lf 139104933028083) (lf 116011227922492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14832378005) (lf 11543101475) (lf 8781713119864653971494) (lf 14832378005)) (node (lf 106115288719529) (lf 7084387480700872769566) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056413) (lf 7600923351756606799930) (lf 2056413) (lf 2056413)) (node (lf 68727732084797) (lf 9002758780282980319240) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8486322021408760414342) (lf 900825489529700416) (lf 1044942872669356092) (lf 8486322021408760414342)) (node (lf 1441187618913452080) (lf 7379517376979811090472) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 1008916275210747976) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 8781388846397831544844) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 828739301277106188) (lf 1138823)) (node (lf 57728186064937) (lf 109964249923656) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1008919573745631310) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3318163) (lf 1062939682751217700) (lf 2885787659)) (node (lf 61026184060971) (lf 123156845821976) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 1117002670294368328) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 17181179999) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1243039678052057092) (lf 112163272884248) (lf 140753864228980) (lf 1243039678052057092)) (node (lf 134152767963284) (lf 138546787516440) (lf 134152767963284) (lf 134152767963284)) (node (lf 778329) (lf 1135030259721961518) (lf 778329) (lf 778329)) (node (lf 16712130803) (lf 6493884492663606050824) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014031999119) (lf 136350985904248) (lf 7010564485504485965872) (lf 105014031999119)) (node (lf 138001528610987) (lf 900806794409476126) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 8265096210403906191418) (lf 14832804045) (lf 14832804045)) (node (lf 17249034479) (lf 7010591485112017682440) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 2483200005) (lf 3195187) (lf 1071944681774759950) (lf 2483200005)) (node (lf 128104984289445) (lf 1135020368882270286) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670170696942895236) (lf 8265096200508301541416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 116009886015530) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1207006482449645572) (lf 3342697) (lf 828755800662409258) (lf 1207006482449645572)) (node (lf 91277957943850287122169870) (lf 864791188308672536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532717199) (lf 1135030262943416416) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 1044951123436044330) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 878301993499017246) (lf 7010591500505180471332) (lf 12282159239)) (node (lf 135802102669479) (lf 819749700785061918) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004269683425430) (lf 864791191529979958) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13872496542763149099064) (lf 8781289765007005958152) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351843) (lf 837769597188259894) (lf 8560172052492199690288) (lf 1351843)) (node (lf 35738356244511) (lf 9298167906335885885470) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589652128) (lf 9298059838636526469184) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249018049) (lf 1153049057083326472) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 8707628892800135020558) (lf 2617319431)) (node (lf 58827831894059) (lf 1135043458626453624) (lf 58827831894059) (lf 58827831894059)) (node (lf 7047028745) (lf 136350985551918) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129196200) (lf 950352989259120652) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 43433863667727) (lf 3195253) (lf 140749300826160) (lf 43433863667727)) (node (lf 105564995944616) (lf 1135009369000722456) (lf 105564995944616) (lf 105564995944616)) (node (lf 925775) (lf 1008908577555300398) (lf 925775) (lf 925775)) (node (lf 16577880243) (lf 950367285460631602) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 878301994170105896) (lf 8781442903887011250214) (lf 1269907)) (node (lf 66524279136297) (lf 86868935163934) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885001) (lf 8265096208204882935862) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 6125057697579801018376) (lf 2056315) (lf 2056315))) (node (node (lf 30239724216359) (lf 878307492936286266) (lf 1153025970157371442) (lf 30239724216359)) (node (lf 12819325087) (lf 819747494782418984) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 7600977402648716738632) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 747685508469276684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751668233) (lf 3244363) (lf 8707908115977032499214) (lf 2751668233)) (node (lf 95119232770189) (lf 92362064068632) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181295691) (lf 102266125025338) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 950352989795991572) (lf 16040943787) (lf 16040943787))) (node (node (lf 106505) (lf 3441021) (lf 17181179964) (lf 106505)) (node (lf 133603213631667) (lf 954875276826345496) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 1135017065582231598) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 130856044576828) (lf 16443662549) (lf 16443662549))) (node (node (lf 990879889287708812) (lf 107214598930486) (lf 8560081977201117233194) (lf 990879889287708812)) (node (lf 16711688377) (lf 7822257243650597011486) (lf 16711688377) (lf 16711688377)) (node (lf 1728667) (lf 9150449853951027707962) (lf 1728667) (lf 1728667)) (node (lf 68726792364093) (lf 7010528434717234380808) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31338833174565) (lf 927848738507571264) (lf 140753058463804) (lf 31338833174565)) (node (lf 106115691323553) (lf 8264961092519480180776) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852564549) (lf 1135017065582559304) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 8781397853597086302220) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 1153014972490792972) (lf 90117)) (node (lf 57727649128487) (lf 107215269527616) (lf 8560172060188781084734) (lf 57727649128487)) (node (lf 141300197695649) (lf 7379535391378320605224) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638241477) (lf 8265096220299510841420) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111943) (lf 3490133) (lf 792721505279934484) (lf 110512261111943)) (node (lf 130304007577741) (lf 1008898681950502936) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772278987) (lf 927847087897952320) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 116009483894820) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422724115) (lf 107212987154456) (lf 1098982773421408318) (lf 3422724115)) (node (lf 12013838485) (lf 954876376337989656) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632900) (lf 1117004865827602478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114405) (lf 1062965523690389572) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 112161730093132) (lf 1153019372550635562) (lf 1302559)) (node (lf 34638710399027) (lf 7379562407478526738462) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810525) (lf 900822187572265018) (lf 1810525) (lf 1810525)) (node (lf 14020088509751603462204) (lf 6789194527430081380360) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1335435) (lf 3162411) (lf 8781695091172493295628) (lf 1335435)) (node (lf 101716168335525) (lf 927853686511222860) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115941660810297348) (lf 8265042157312772997160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1008922872280514644) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3514795) (lf 801732003874881574) (lf 9597722763)) (node (lf 61026184060943) (lf 102258474074136) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 1117004869317623884) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 950360687585460262) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1745045) (lf 123158389325848) (lf 1153012775078117412) (lf 1745045)) (node (lf 34638307680295) (lf 6862945487022662680606) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038938879508502) (lf 7379535399074901999670) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 8781280757807751200776) (lf 16577880247) (lf 16577880247))) (node (node (lf 855771350710796430) (lf 102265520603182) (lf 8707691961886615994416) (lf 855771350710796430)) (node (lf 1126004372998013082) (lf 8265060166213724373022) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2072797) (lf 9150593969139103825978) (lf 2072797) (lf 2072797)) (node (lf 16846282943) (lf 9002839845076273135624) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 1153011674090078222) (lf 11074084997)) (node (lf 128105521225897) (lf 1135023667417153620) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503794375) (lf 9298167911833444024360) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 950350789967396872) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758472325) (lf 3260781) (lf 1098971778305130538) (lf 13758472325)) (node (lf 62125695688745) (lf 100063074762776) (lf 62125695688745) (lf 62125695688745)) (node (lf 130855776862350) (lf 864791188308672558) (lf 130855776862350) (lf 130855776862350)) (node (lf 7584210993) (lf 950357389721616432) (lf 7584210993) (lf 7584210993))) (node (node (lf 10330428896601853558792) (lf 927848736225869854) (lf 8781713118765142343716) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 954857689606422558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 8265042165009354391606) (lf 6510288969) (lf 6510288969)) (node (lf 136905641238713) (lf 765699906710355976) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1315073083908046852) (lf 927848737836482614) (lf 8781713125362212110384) (lf 1315073083908046852)) (node (lf 34638576148511) (lf 819749701456150568) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 9150503900445091135552) (lf 876647) (lf 876647)) (node (lf 1157563659344150720) (lf 6051171644292049518604) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 7231916388498450808846) (lf 11208302727)) (node (lf 102815948431499) (lf 837756396002066456) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 918834391085056054) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 950367282910494732) (lf 7315742763) (lf 7315742763))) (node (node (lf 113259295359110) (lf 3375481) (lf 140749435043890) (lf 113259295359110)) (node (lf 1466419) (lf 105560632983576) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 918839882200645678) (lf 794701) (lf 794701)) (node (lf 66528306159701) (lf 116010825252920) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550660251) (lf 1008898686447255592) (lf 1044926379994873894) (lf 12550660251)) (node (lf 66524279021593) (lf 7379517371482252951582) (lf 66524279021593) (lf 66524279021593)) (node (lf 761883) (lf 9150593966940080570422) (lf 761883) (lf 761883)) (node (lf 16980598971) (lf 6272640657369000624136) (lf 16980598971) (lf 16980598971))) (node (node (lf 100616656707719) (lf 927848738104918074) (lf 140749836877880) (lf 100616656707719)) (node (lf 35738356260913) (lf 954855485616799784) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990851) (lf 7822347338732888768584) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 855771899526365196) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 8560081960708442816524) (lf 155659)) (node (lf 31339370061861) (lf 927851485340483656) (lf 1153055658179723332) (lf 31339370061861)) (node (lf 1153027620231119008) (lf 837761897184313384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676901) (lf 1008918474234003532) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3490135) (lf 140748226986004) (lf 900812293645844612)) (node (lf 8707655931444491223180) (lf 11543101464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996997) (lf 1116998272247857216) (lf 5167996997) (lf 5167996997)) (node (lf 13429734148749317144652) (lf 116010826072120) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12013707411) (lf 100066497314840) (lf 1071984265401319528) (lf 12013707411)) (node (lf 16443187365) (lf 116555749425176) (lf 16443187365) (lf 16443187365)) (node (lf 119311307415701) (lf 1117005965339246638) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549845) (lf 1071986467847127148) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613777367054) (lf 123156846370912) (lf 8560145027595900534826) (lf 10551960982613777367054)) (node (lf 67624059232307) (lf 864777997390446622) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820749) (lf 8265060181606887161914) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 8560081958509419560968) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3309867) (lf 8781316789903305113614) (lf 872488965)) (node (lf 97318121824393) (lf 1008918479804039244) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713432342661) (lf 7822338313941447966760) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 1135023662652325972) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403045515) (lf 3228003) (lf 1044926383753330726) (lf 10403045515)) (node (lf 34637770743823) (lf 113254932529176) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062962225558880396) (lf 1117005968829251662) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1098994318696153126) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 138551552344088) (lf 1153014974101405732) (lf 3691192343)) (node (lf 93696104703966975552176150) (lf 7600815249972386922526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777815) (lf 837769593765707830) (lf 1777815) (lf 1777815)) (node (lf 2039929) (lf 6124958618387998687240) (lf 2039929) (lf 2039929))) (node (node (lf 15101075617) (lf 113262784528430) (lf 882802288551755824) (lf 15101075617)) (node (lf 173727132655674) (lf 8265069173412979130398) (lf 173727132655674) (lf 173727132655674)) (node (lf 1843297) (lf 9298276008120105762874) (lf 1843297) (lf 1843297)) (node (lf 140754267521214) (lf 1044909887320457224) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 13221601413) (lf 3178809) (lf 8560036925811680657422) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 1117015865977405536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259987013) (lf 100067101294638) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 828737103797354504) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3285391) (lf 96767761154096) (lf 1171471)) (node (lf 4362477609) (lf 900822184887795736) (lf 4362477609) (lf 4362477609)) (node (lf 7583948877) (lf 100063074762798) (lf 7583948877) (lf 7583948877)) (node (lf 7584161841) (lf 950367285326413872) (lf 7584161841) (lf 7584161841))) (node (node (lf 10330573028832560988168) (lf 89620801781790) (lf 7231889380094826070054) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 1135001674701570078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 7822338321638029361206) (lf 5973286937) (lf 5973286937)) (node (lf 136904835801273) (lf 87970057519112) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11611218085) (lf 100066497790006) (lf 1153055656837546032) (lf 11611218085)) (node (lf 106115691405471) (lf 918828893258481704) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 927847083871420480) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 6789041407241773760524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 1153018271159943182) (lf 13355835527)) (node (lf 1053944578930204834) (lf 927828389891653656) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 972888033719779464) (lf 1116992774689718326) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 109412288176133265261412394) (lf 950356287928270862) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1006739465) (lf 3506553) (lf 1044936279357980728) (lf 1006739465)) (node (lf 11289920815357025861650) (lf 927851479636181016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 925769) (lf 105560632983598) (lf 925769) (lf 925769)) (node (lf 13724936103172250681444) (lf 1071972722139840568) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805797005) (lf 107213658914856) (lf 8560172046994641551398) (lf 10805797005)) (node (lf 12953526455) (lf 819742001116659742) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 9298276005921082507318) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846315707) (lf 7010510420318724866056) (lf 16846315707) (lf 16846315707))) (node (node (lf 819747502366670982) (lf 102262098051107) (lf 1153051259327840312) (lf 819747502366670982)) (node (lf 1441187619047702584) (lf 1134999473395974184) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 9298086864632337252424) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 1098966279404814348) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 6789203536828359393292) (lf 1204357)) (node (lf 57728185999397) (lf 1008916278633300040) (lf 1153055660595642472) (lf 57728185999397)) (node (lf 581699) (lf 7527136365566029725736) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1135019264605814860) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3440987) (lf 828752502127525924) (lf 1138699)) (node (lf 26941189349415) (lf 109962706092056) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167947789) (lf 954873083708735560) (lf 5167947789) (lf 5167947789)) (node (lf 139104127639725) (lf 134154579869812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46730922074131) (lf 107215269134360) (lf 1099008062188847212) (lf 46730922074131)) (node (lf 134152768077988) (lf 1117015860944044056) (lf 134152768077988) (lf 134152768077988)) (node (lf 8117540287063797563540) (lf 1135023662652096558) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147495) (lf 6051162634893771505672) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521357582479) (lf 11544060016) (lf 8781713122063677227050) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 7600959365160463040542) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305037) (lf 8265069188806141919290) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 6789203534629336137736) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 828750301896310798) (lf 1409392645)) (node (lf 128104447402121) (lf 954876383787122766) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 9298077839840896450600) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 9298276029010826690656) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3211625) (lf 140748629737510) (lf 13624500363)) (node (lf 61027123585063) (lf 136347495284760) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695823) (lf 1135023665873649748) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 116009885728810) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159251) (lf 107213927727134) (lf 801730897652367396) (lf 12282159251)) (node (lf 105015777091735) (lf 9150341752166807830558) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 7527136373262611120182) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466033208) (lf 639585917903945736) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 319523) (lf 13087146030) (lf 8781505959779352690736) (lf 319523)) (node (lf 1564735) (lf 9298113863140357341214) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 8265042170506912530496) (lf 140752589652184) (lf 140752589652184)) (node (lf 17249050849) (lf 1153025967338799112) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 6494019603950962294798) (lf 7231862348606289805445)) (node (lf 8560118009301034107016) (lf 136352529055856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7047028805) (lf 116559775957038) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425576) (lf 1062965519663857672) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3154370575) (lf 3457393) (lf 1062946279820984368) (lf 3154370575)) (node (lf 11216124835161333678120) (lf 1008908577555300376) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 647241) (lf 900822184887795758) (lf 647241) (lf 647241)) (node (lf 7986896947) (lf 140751649767472) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080595979) (lf 94569275613224) (lf 7010555472807673069606) (lf 2080595979)) (node (lf 35737953558553) (lf 900806791724908574) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 9298077847537477845046) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 1071944681372106760) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15369347237) (lf 864793387331960867) (lf 7231979458684443410482) (lf 15369347237)) (node (lf 12953575583) (lf 94569275195432) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 9150593972437638709312) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 8781289767206029213708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3342661) (lf 855761998687207438) (lf 1122313)) (node (lf 97318390292645) (lf 1116979577059786776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296242312) (lf 918836590108311610) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726059) (lf 950367283044712462) (lf 15906726059) (lf 15906726059))) (node (node (lf 122889) (lf 3375485) (lf 140749837697080) (lf 122889)) (node (lf 12550824083) (lf 1117002666804314136) (lf 12550824083) (lf 12550824083)) (node (lf 679955) (lf 1008916274136809518) (lf 679955) (lf 679955)) (node (lf 16712114419) (lf 116011630624828) (lf 16712114419) (lf 16712114419))) (node (node (lf 14832377997) (lf 11544059950) (lf 6789194546121779052586) (lf 14832377997)) (node (lf 136902151184567) (lf 7379535385880762466334) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810587) (lf 7822284280641524072506) (lf 1810587) (lf 1810587)) (node (lf 68727732019261) (lf 1153012773199069192) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1035927981061849222) (lf 900827140743299136) (lf 140750642249788) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 7527091329569755938856) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852630117) (lf 9150593976835685220424) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1153011673955860492) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 7010591487311040937996) (lf 1204359)) (node (lf 57727649128457) (lf 1117002669690388552) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 864783494948585512) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 9150593980134220103758) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033271307) (lf 3375457) (lf 1071946882005975076) (lf 5033271307)) (node (lf 34637904994343) (lf 11543642136) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 1135017068803883080) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 950352990869733412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220755) (lf 113262784528408) (lf 6272640672762163413028) (lf 1220755)) (node (lf 1499191) (lf 1135043453861691416) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 136347495825454) (lf 974937) (lf 974937)) (node (lf 2040055) (lf 6789032397843495747592) (lf 2040055) (lf 2040055))) (node (node (lf 720663361889681550) (lf 136352529481848) (lf 1153019372953288752) (lf 720663361889681550)) (node (lf 138001260109995) (lf 9150485867354883948574) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 954865383100809274) (lf 16980353237) (lf 16980353237)) (node (lf 17249034431) (lf 7231952413996934955016) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 140748226936846) (lf 4630683653)) (node (lf 101716168319113) (lf 1008922877850550356) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 954855487496159272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 116010825539640) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11610988683) (lf 3359083) (lf 93469226270762) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 900819985864507416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 136350985551984) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211053) (lf 1062965521945559082) (lf 7584211053) (lf 7584211053))) (node (node (lf 819742003734659206) (lf 837759151492251678) (lf 140748494700580) (lf 819742003734659206)) (node (lf 105015642841255) (lf 837764099294576670) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 9150449851752004452406) (lf 6510288981) (lf 6510288981)) (node (lf 141303956299961) (lf 1152999579059339272) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1368227) (lf 878304194132918326) (lf 8781532981377116962864) (lf 1368227)) (node (lf 35738356211759) (lf 1116979577060458526) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589619360) (lf 7600977398250670227520) (lf 140752589619360) (lf 140752589619360)) (node (lf 17248821441) (lf 8781713103371979554824) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 8781415869095107444750) (lf 2617368583)) (node (lf 10994520702000933650442) (lf 756691601501437976) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595147973) (lf 138550008840238) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020815994978472) (lf 950356287794053132) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113810124955787) (lf 3228021) (lf 828760198708920370) (lf 113810124955787)) (node (lf 11879678120) (lf 900825483422728216) (lf 11879678120) (lf 11879678120)) (node (lf 6510190665) (lf 102262098051118) (lf 6510190665) (lf 6510190665)) (node (lf 16846315699) (lf 1044951123972915250) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 837761900606865448) (lf 8560090982201348735014) (lf 1269899)) (node (lf 66524279136281) (lf 1116979577059917854) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454554312) (lf 954863184077553718) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 8389615675) (lf 6493992579054663139336) (lf 8389615675) (lf 8389615675))) (node (node (lf 56628540203047) (lf 900822190994817082) (lf 855785088431390776) (lf 56628540203047)) (node (lf 12819292319) (lf 837761893560336424) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 7822338331533634011208) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 792721504743063564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899151881) (lf 3342667) (lf 8781695092272004923406) (lf 4899151881)) (node (lf 130303739125925) (lf 819747494782369816) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 1116994973712973882) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 950356288330924052) (lf 16846250155) (lf 16846250155))) (node (node (lf 401421) (lf 3506557) (lf 882809991307231294) (lf 401421)) (node (lf 8929061901273685835922) (lf 1008918473160097816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728659) (lf 927853678659469358) (lf 1728659) (lf 1728659)) (node (lf 139104933028069) (lf 17180549180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 120957017735316) (lf 102266124582947) (lf 8781442906086034505770) (lf 120957017735316)) (node (lf 16711622825) (lf 8264979101420431556638) (lf 16711622825) (lf 16711622825)) (node (lf 2056395) (lf 9298023806540972556346) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 7231889363602151653384) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 22542605918217) (lf 954870336271843392) (lf 1071986461069115452) (lf 22542605918217)) (node (lf 141300197744817) (lf 819747498674798632) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 9298276015816687157320) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 1153012773467504652) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 6789194529629104635916) (lf 155653)) (node (lf 31338833174537) (lf 1116999922857476160) (lf 1153055657777070142) (lf 31338833174537)) (node (lf 141300197630113) (lf 7527109343968265453608) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638241445) (lf 954875278705459276) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 3539285) (lf 855771900063236116) (lf 110512261111941)) (node (lf 130303739076749) (lf 92366493253656) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 954868685662224448) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 116009618112550) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3422740499) (lf 11544059928) (lf 140750240350270) (lf 3422740499)) (node (lf 16443138213) (lf 1008919572671741976) (lf 16443138213) (lf 16443138213)) (node (lf 102762089264516544363790356) (lf 1135019264605519918) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114389) (lf 1098994320709419076) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960965571011592206) (lf 112163273670732) (lf 855777391849996330) (lf 10551960965571011592206)) (node (lf 34638710399019) (lf 7527136360068471586846) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321749) (lf 9150485882748046737466) (lf 6510321749) (lf 6510321749)) (node (lf 141304224768237) (lf 792708305234821128) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597579) (lf 3195179) (lf 1153049057351761932) (lf 1597579)) (node (lf 92919941079177) (lf 954875282128011340) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 900812291967615016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 9150593983432754987092) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3539297) (lf 828753601639153702) (lf 10403029131)) (node (lf 34637770743847) (lf 105557411610648) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629901) (lf 1135019267827138636) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930401964) (lf 116009617293350) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295408773) (lf 10939662360) (lf 6567806592340562624548) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 7084306415907579953182) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777875) (lf 7527109351664846848054) (lf 1777875) (lf 1777875)) (node (lf 2023655) (lf 1152998479547695112) (lf 2023655) (lf 2023655))) (node (node (lf 12953329823) (lf 107215269134382) (lf 8781478938181588418608) (lf 12953329823)) (node (lf 1126002723126591642) (lf 918821192918990878) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 9298167921729048674362) (lf 794719) (lf 794719)) (node (lf 16577847487) (lf 1153022668803866632) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 6494001589552452780046) (lf 13221568645)) (node (lf 128104984289417) (lf 123156241973344) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512007) (lf 1116985074618597416) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915945) (lf 950352988990685192) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552835717) (lf 3309933) (lf 140748898172970) (lf 112711552835717)) (node (lf 4362477615) (lf 1116992771199516696) (lf 4362477615) (lf 4362477615)) (node (lf 1071970524325265550) (lf 900819985864507438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584194665) (lf 950360688256548912) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330573011789929414664) (lf 954870333990141982) (lf 6494019617145101828134) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 1008900885134966814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 900819988549009462) (lf 8120967257) (lf 8120967257)) (node (lf 141303956185305) (lf 792721504474628104) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1315106069458231330) (lf 954870335600754742) (lf 9003074054247129382960) (lf 1315106069458231330)) (node (lf 34638576082975) (lf 837764099965665320) (lf 34638576082975) (lf 34638576082975)) (node (lf 942183) (lf 9298077853035035983936) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 6124958620587021942796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 8560081961807954444302) (lf 13355786375)) (node (lf 129205167038635) (lf 864777994168942616) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 954863188104085558) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 1098994316951322636) (lf 7449960491) (lf 7449960491))) (node (node (lf 113260302033034) (lf 3408249) (lf 101165807665208) (lf 113260302033034)) (node (lf 11289668611578869858322) (lf 1116998268757737496) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 925773) (lf 927847081589604398) (lf 925773) (lf 925773)) (node (lf 68727597867109) (lf 950367285863284792) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550627475) (lf 1008898681950724136) (lf 140748628918310) (lf 12550627475)) (node (lf 11511056563710617518104) (lf 7527091324072197799966) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 679963) (lf 9298167919530025418806) (lf 679963) (lf 679963)) (node (lf 2056435) (lf 6494001586253917896712) (lf 2056435) (lf 2056435))) (node (node (lf 127005875314855) (lf 954865386523361338) (lf 8560145035292481929272) (lf 127005875314855)) (node (lf 35738356228145) (lf 1008898681950552104) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990819) (lf 8265069196502723313736) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 1044923083876270092) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 8707655913298387664908) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 927851487487967304) (lf 8781713156148537688168) (lf 26940786647049)) (node (lf 1153027620231053472) (lf 9150422822457658785832) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16443547845) (lf 9150593979034708475980) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812293645844612) (lf 3539287) (lf 140747420958740) (lf 900812293645844612)) (node (lf 1062946280693907596) (lf 100067101294616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7315497035) (lf 1135012670757371968) (lf 7315497035) (lf 7315497035)) (node (lf 13429788191944845590604) (lf 14161281084) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013723795) (lf 107214597963800) (lf 1099005863165591656) (lf 12013723795)) (node (lf 16443187349) (lf 1117009263874179096) (lf 16443187349) (lf 16443187349)) (node (lf 121510330671253) (lf 1135020364117164078) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 1099008065611399276) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 123156845822019) (lf 1153025969620500522) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 9150449838557864919070) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 918836586081779770) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975724) (lf 8707655911099364409352) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 747685508603494414) (lf 1409359877)) (node (lf 128104984289447) (lf 112163273179212) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111478853765) (lf 8265060171711282511912) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 9298276022413756923988) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3260771) (lf 1062940782262845478) (lf 11476787339)) (node (lf 61027123585067) (lf 116553870065688) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472097464460) (lf 1008922876307046484) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929839) (lf 950356289807319082) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080563219) (lf 756694358199435294) (lf 7010555471708161441828) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 7822176178857304195102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 9150422830154240180278) (lf 1728711) (lf 1728711)) (node (lf 66528306077753) (lf 6272532570977943535624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 123158188531870) (lf 116561319460910) (lf 1098975073886765104) (lf 123158188531870)) (node (lf 1423205656265465914) (lf 927828392173748254) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1585320401457348696) (lf 7527172407557188288576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140753999085758) (lf 140746615652360) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 11074183301) (lf 3227961) (lf 8707610878401625505806) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 1135030262339436640) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 102266124582958) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 950360685572194312) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080497675) (lf 3342703) (lf 855780696961564720) (lf 2080497675)) (node (lf 62126769446953) (lf 918836583665713176) (lf 62126769446953) (lf 62126769446953)) (node (lf 647245) (lf 1116992771199516718) (lf 647245) (lf 647245)) (node (lf 13577312605488510992432) (lf 1062965522348212272) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10330573028832560971784) (lf 107212987826206) (lf 8560054953404329705510) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 819741997224280094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 8265060179407863906358) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360920) (lf 855771899257929736) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11342749829) (lf 107214598438966) (lf 855781789896507442) (lf 11342749829)) (node (lf 12953575611) (lf 927836092513239080) (lf 12953575611) (lf 12953575611)) (node (lf 1925349) (lf 9150512907644345892928) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 639588116927201292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1153019370671587342) (lf 11208417415)) (node (lf 1053936882281627786) (lf 954849988058529816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1044945627757707400) (lf 1135007173199233078) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 950357387439915022) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288457229) (lf 3539321) (lf 1062950677867495480) (lf 3288457229)) (node (lf 12550856883) (lf 954873077803057176) (lf 12550856883) (lf 12550856883)) (node (lf 925793) (lf 1116998268757737518) (lf 925793) (lf 925793)) (node (lf 13724936101522781798484) (lf 1098994319904112696) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403094669) (lf 1116999921246863400) (lf 8707908129171172032550) (lf 10403094669)) (node (lf 12416639145) (lf 9150404802561591132190) (lf 12416639145) (lf 12416639145)) (node (lf 1810643) (lf 7379562422871689527354) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 8560036922513145774088) (lf 16846250171) (lf 16846250171))) (node (node (lf 1035927981128999074) (lf 107214866874426) (lf 1044939574134423612) (lf 1035927981128999074)) (node (lf 1441187619047702576) (lf 6863008542915004121128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 8265096218100487585864) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 140748226920460) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 7010564465713276665868) (lf 1335429)) (node (lf 57727112224777) (lf 1008916280780783688) (lf 1153052362329145452) (lf 57727112224777)) (node (lf 614467) (lf 7600923341861002149928) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 9298276018015710412876) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3473755) (lf 855774099891798052) (lf 1006739467)) (node (lf 34637904994347) (lf 112161729380376) (lf 34637904994347) (lf 34637904994347)) (node (lf 7315496973) (lf 1008916279237279816) (lf 7315496973) (lf 7315496973)) (node (lf 130307900154029) (lf 17181179987) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074117) (lf 109962102112280) (lf 140753327358060) (lf 46730922074117)) (node (lf 134152768077972) (lf 1135030259721961496) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406036) (lf 123152819290158) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 6124949611188743929864) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014166282391) (lf 11543642179) (lf 1153055656434892842) (lf 105014166282391)) (node (lf 105015911276715) (lf 7822320294045380313118) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980386013) (lf 927843785336537146) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609204256988) (lf 8560090965708674318344) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 87970460172302) (lf 2483134469)) (node (lf 101716705222821) (lf 1008919579315667022) (lf 101716705222821) (lf 101716705222821)) (node (lf 7822338331541218279556) (lf 927833889731887144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 1135043453861691504) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 792727003643379754) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 138546786975768) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 123156845953120) (lf 7449731087) (lf 7449731087)) (node (lf 16040911055) (lf 950363986388828202) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546503) (lf 107212987285534) (lf 7010564478907416199204) (lf 10671546503)) (node (lf 135802505339063) (lf 9297915704756752678942) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 7822284278442500816950) (lf 1630359) (lf 1630359)) (node (lf 113643491687329514818043960) (lf 8559928836122088685576) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 352291) (lf 136352529055790) (lf 9002866888664269963312) (lf 352291)) (node (lf 35738356244535) (lf 1008893185466564638) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709823844512) (lf 900825486107148352) (lf 123709823844512) (lf 123709823844512)) (node (lf 17249050817) (lf 8781695088973470040072) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3178813) (lf 765690006005432334) (lf 1105927)) (node (lf 1400875) (lf 138549404860528) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 123156845821998) (lf 4899512329) (lf 4899512329)) (node (lf 1049465172316979368) (lf 1098994316682887176) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5301854223) (lf 3482023) (lf 1071953479075741744) (lf 5301854223)) (node (lf 106114751766697) (lf 102262098051096) (lf 106114751766697) (lf 106114751766697)) (node (lf 7584096335) (lf 918836583665713198) (lf 7584096335) (lf 7584096335)) (node (lf 8255332403) (lf 950360688390766642) (lf 8255332403) (lf 8255332403))) (node (node (lf 3959676955) (lf 92369915854888) (lf 8560081975002093977638) (lf 3959676955)) (node (lf 66524816023607) (lf 918821190502826014) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272265) (lf 8265069186607118663734) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302006923448) (lf 1098966279136378888) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8412490009117514285188) (lf 864793393975787578) (lf 8560145031993947045938) (lf 8412490009117514285188)) (node (lf 105015911309471) (lf 1116987276863143976) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 1116998268758130752) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 1152999579327774732) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1677795335) (lf 3162439) (lf 140747018305550) (lf 1677795335)) (node (lf 97318390292621) (lf 1134993975837704216) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 954865387127341114) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1062965520066510862) (lf 16846282987) (lf 16846282987))) (node (node (lf 401423) (lf 3391869) (lf 104464342564924) (lf 401423)) (node (lf 16308986035) (lf 1135017065582231576) (lf 16308986035) (lf 16308986035)) (node (lf 1745107) (lf 109958679560238) (lf 1745107) (lf 1745107)) (node (lf 139104664576213) (lf 127557509644348) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832279693) (lf 11543273518) (lf 7010555475006696325162) (lf 14832279693)) (node (lf 136901614297257) (lf 7527109338470707314718) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728715) (lf 8265006138411358617658) (lf 1728715) (lf 1728715)) (node (lf 68727329366077) (lf 6494019600652427411464) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1384489) (lf 918839888039215168) (lf 1062977062656868412) (lf 1384489)) (node (lf 106115691389089) (lf 7600878305864728363048) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693637) (lf 9298167929425630068808) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 6494001588452941152268) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 140746884087820) (lf 1335431)) (node (lf 57728185999369) (lf 1117002671837872200) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 9150449844055423057960) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 9298167932724164952142) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3408225) (lf 140748495519780) (lf 2885804043)) (node (lf 26941189316623) (lf 136350985551896) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 954875282731991116) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 950352991003951142) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295408787) (lf 116559171977240) (lf 6494001601647080685604) (lf 14295408787)) (node (lf 34638441930803) (lf 774711505487986718) (lf 34638441930803) (lf 34638441930803)) (node (lf 729111) (lf 138546787516462) (lf 729111) (lf 729111)) (node (lf 16712130791) (lf 630578718649188360) (lf 16712130791) (lf 16712130791))) (node (node (lf 855771900802187414) (lf 138550008840227) (lf 828759092486406192) (lf 855771900802187414)) (node (lf 855786745484361882) (lf 9298059819944828796958) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 9150539925943575281722) (lf 1810645) (lf 1810645)) (node (lf 17249001711) (lf 8560117987306438590472) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 6493992582353198022670) (lf 4630814725)) (node (lf 128105521160357) (lf 116559172206676) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 9150539916047970631720) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 950336496316022792) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13758472331) (lf 3178861) (lf 855777398426681386) (lf 13758472331)) (node (lf 1450033) (lf 918834384642424856) (lf 1450033) (lf 1450033)) (node (lf 130855776895174) (lf 138550008840304) (lf 130855776895174) (lf 130855776895174)) (node (lf 62129856946225) (lf 1071972721200316458) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759301641) (lf 878307491057238046) (lf 8560145024297365651492) (lf 31337759301641)) (node (lf 105015642841239) (lf 864785697058848798) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 9298023804341949300790) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456441) (lf 6789068426640514777096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400995) (lf 900819991971561526) (lf 8707908134668730171440) (lf 1400995)) (node (lf 35738356211743) (lf 1134993975838375966) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 7822338327135587500096) (lf 843877) (lf 843877)) (node (lf 141304224751841) (lf 1153051256106614792) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 6789194530728616263694) (lf 4764852231)) (node (lf 10994736881380318601250) (lf 94568603435032) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 110514274869385) (lf 837769597792239670) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 950357387305697292) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955783) (lf 3277173) (lf 97867272781874) (lf 113810124955783)) (node (lf 12886352044) (lf 918839882200645656) (lf 12886352044) (lf 12886352044)) (node (lf 7583932489) (lf 1116994970222805038) (lf 7583932489) (lf 7583932489)) (node (lf 9224480056519836713138) (lf 1062965522482430002) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1532059) (lf 900827139132686376) (lf 7010591501604692099110) (lf 1532059)) (node (lf 35737953443865) (lf 1134993975837835294) (lf 35737953443865) (lf 35737953443865)) (node (lf 778333) (lf 9150539923744552026166) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 6789140484234552836104) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 900827140340645946) (lf 882806686598266936) (lf 88858040197222780681601030)) (node (lf 864796144299327646) (lf 864783491727212584) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 8265060189303468556360) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 801728703997820940) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899282953) (lf 3375445) (lf 8781713106670514438158) (lf 4899282953)) (node (lf 130303739125901) (lf 837761893560287256) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893214411) (lf 1135009372222488634) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 116008409333780) (lf 15772246187) (lf 15772246187))) (node (node (lf 401417) (lf 3539325) (lf 1044939577892864062) (lf 401417)) (node (lf 12416606373) (lf 112157702848536) (lf 12416606373) (lf 12416606373)) (node (lf 1744981) (lf 954875276826345518) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 17181597756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120957017735308) (lf 102266125443130) (lf 9002803834970951778346) (lf 120957017735308)) (node (lf 136902151184553) (lf 837756399626174494) (lf 136902151184553) (lf 136902151184553)) (node (lf 1663131) (lf 7527172404258653405242) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347516) (lf 8781415865796572561416) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727112241189) (lf 1008911880586788928) (lf 140753326932028) (lf 57727112241189)) (node (lf 141300197744801) (lf 9150404808059149271080) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778560549) (lf 8265069198701746569292) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 6494019602851450667020) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 792710504258076684) (lf 90119)) (node (lf 57728185999399) (lf 1135014321366990912) (lf 1153049061109858372) (lf 57728185999399)) (node (lf 869299194036617376) (lf 7822257249148155150376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443613413) (lf 9150539935839179931724) (lf 16443613413) (lf 16443613413))) (node (node (lf 92368171745412) (lf 3359063) (lf 1044923084413141012) (lf 92368171745412)) (node (lf 792728653582860428) (lf 1116985074618007576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634004080183119200394) (lf 1008911881190768704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 116009886548010) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422773267) (lf 13087637528) (lf 140750643003460) (lf 3422773267)) (node (lf 16443138197) (lf 113257214492696) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632852) (lf 1008919572671741998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 1062977069569114216) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 116559776604244) (lf 1044928579018129450) (lf 10551960982613777399830)) (node (lf 33539064487979) (lf 7822284265248361283614) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 9298059835337991585850) (lf 6510321741) (lf 6510321741)) (node (lf 139105067245805) (lf 7010555456314998652936) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597587) (lf 3244331) (lf 8781713105571002810380) (lf 1597587)) (node (lf 128104447402149) (lf 954875284275494988) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747322053) (lf 9150485872852442087464) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 9298167936022699835476) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3162467) (lf 91270203015206) (lf 11476770955)) (node (lf 25841409253391) (lf 109955994992664) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 1008919577772163150) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 950367284655325222) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 13087146008) (lf 765702100633337892) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 7379454321087469649950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777863) (lf 7822257256844736544822) (lf 1777863) (lf 1777863)) (node (lf 2023607) (lf 720654014831771656) (lf 2023607) (lf 2023607))) (node (node (lf 15100813471) (lf 109964249595950) (lf 1153022671488221232) (lf 15100813471)) (node (lf 9224227823600260169882) (lf 9150503881753393463326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1116994970223247418) (lf 778319) (lf 778319)) (node (lf 140754267586798) (lf 855758700152324104) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 10000375941) (lf 3473719) (lf 6789149494732342476814) (lf 10000375941)) (node (lf 128105521160329) (lf 123158389456992) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893165191) (lf 1134999473396514856) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 950356287525617672) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13758734477) (lf 3342701) (lf 801737501433020464) (lf 13758734477)) (node (lf 62126769446959) (lf 1135007169977434136) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302231113) (lf 927841584031383598) (lf 5302231113) (lf 5302231113)) (node (lf 62129722695729) (lf 116010288382000) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560988180) (lf 1008895937332641822) (lf 765703200144965670) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 94568604106782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 9150485880549023481910) (lf 6510288921) (lf 6510288921)) (node (lf 141303956185273) (lf 801728703729385480) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10773348921001831055364) (lf 1008906383028650038) (lf 1153051258790969392) (lf 10773348921001831055364)) (node (lf 34638307647519) (lf 864785697729937448) (lf 34638307647519) (lf 34638307647519)) (node (lf 942187) (lf 7822347334334842257472) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 6272532573176966791180) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8707655914397899292686) (lf 10134610055)) (node (lf 129204227498123) (lf 900806791724777496) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668906121) (lf 1008906383632629814) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255266859) (lf 950340894765252622) (lf 8255266859) (lf 8255266859))) (node (node (lf 113260302033030) (lf 3424633) (lf 855785095008075832) (lf 113260302033030)) (node (lf 11289920815357227327522) (lf 1135012667535654936) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7584096329) (lf 954868679756480558) (lf 7584096329) (lf 7584096329)) (node (lf 68727597867093) (lf 1044951124375568440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627467) (lf 1008913530189774888) (lf 8560145025396877279270) (lf 12550627467)) (node (lf 11511308769138242404392) (lf 7822239229252087496734) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 614427) (lf 1116992771199991862) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 6567788562548890320904) (lf 2056427) (lf 2056427))) (node (node (lf 127004935774343) (lf 1008908582051905594) (lf 8707908139066776682552) (lf 127004935774343)) (node (lf 35738222010417) (lf 92366493302824) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 927851481917931592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 1062937482385784844) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 8781442889593360089100) (lf 1106053)) (node (lf 57727649128485) (lf 954873083104755784) (lf 1153051262549065832) (lf 57727649128485)) (node (lf 1153027619828400288) (lf 9297996775047603634216) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16443547813) (lf 9298167931624653324364) (lf 16443547813) (lf 16443547813))) (node (node (lf 109962438189190) (lf 3359067) (lf 747687708834709540) (lf 109962438189190)) (node (lf 1062944631225090188) (lf 102266124582936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710789) (lf 918844286689706056) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 116011228725310) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 7748434236364146507923) (lf 102265520603160) (lf 140753058922600) (lf 7748434236364146507923)) (node (lf 16443023509) (lf 1135023662652096536) (lf 16443023509) (lf 16443023509)) (node (lf 134704470204565) (lf 1008922871206674478) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 5239505895649074839560) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88521357615255) (lf 123158389948512) (lf 8707908131370195288106) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 9298023791147809767454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369933) (lf 9150503897146556252218) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975708) (lf 8781442887394336833544) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 765699907113009166) (lf 2483101701)) (node (lf 101716168335497) (lf 1117004870861127756) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907571875973) (lf 918826690477129768) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 1117015860944175200) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3342691) (lf 1071947981517602854) (lf 13624270987)) (node (lf 61026049810447) (lf 123151745138712) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 116559776186452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 950357389318963242) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691241495) (lf 878294296917508126) (lf 8560081973902582349860) (lf 3691241495)) (node (lf 101717107957927) (lf 8264898036627138740254) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 9297996782744185028662) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466164312) (lf 6493893499862860808200) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1335331) (lf 123158389325870) (lf 140749300006960) (lf 1335331)) (node (lf 173731159187514) (lf 8265096195010743402526) (lf 173731159187514) (lf 173731159187514)) (node (lf 141302345474209) (lf 7600959383852160712768) (lf 141302345474209) (lf 141302345474209)) (node (lf 137455464202430) (lf 7231979435594699227144) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 8781397854696597929998) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 1135030264486920288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047028807) (lf 109962706092078) (lf 7047028807) (lf 7047028807)) (node (lf 136904835670185) (lf 828737104602660872) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3154239499) (lf 3408241) (lf 882802294725836848) (lf 3154239499)) (node (lf 7583703081) (lf 927843783054671896) (lf 7583703081) (lf 7583703081)) (node (lf 6510207049) (lf 1135007169977434158) (lf 6510207049) (lf 6510207049)) (node (lf 1990771) (lf 1071972721602969648) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 1116999920575774750) (lf 6567833615037838524454) (lf 1269787)) (node (lf 1515577) (lf 837756396002197534) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 918834387058524214) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812360888) (lf 1044923083607834632) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15369314469) (lf 1116999922186387510) (lf 1044932977064640562) (lf 15369314469)) (node (lf 106115691372703) (lf 954857690277511208) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 954868681635692608) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 8559928838321111941132) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 828740400788733966) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 1008893184392282136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262138234951729288) (lf 864793394579767354) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 950360685974847502) (lf 16846266603) (lf 16846266603))) (node (node (lf 122893) (lf 3187075) (lf 1071957877122252856) (lf 122893)) (node (lf 12282388627) (lf 1008916274136809496) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1135012667535654958) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 140751649833016) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10805747853) (lf 1135014319756378152) (lf 8781695105466144456742) (lf 10805747853)) (node (lf 16711622839) (lf 9297978755151535980574) (lf 16711622839) (lf 16711622839)) (node (lf 1810635) (lf 7527136375461634375738) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 8781397851398063046664) (lf 2072701) (lf 2072701))) (node (node (lf 1035920284480454790) (lf 1116994973108994106) (lf 140750239547452) (lf 1035920284480454790)) (node (lf 1441187619047669808) (lf 7084369471799921393704) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 954873079682203720) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 6493992581253686394892) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1153019370537369612) (lf 1597573)) (node (lf 31339370061833) (lf 109962102440008) (lf 1153055660864077932) (lf 31339370061833)) (node (lf 1614019) (lf 7822284270745919422504) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 8265096221399022469198) (lf 7047274567) (lf 7047274567))) (node (node (lf 1812045835) (lf 3539291) (lf 1044925284241702948) (lf 1812045835)) (node (lf 26941189349391) (lf 116559775957016) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 109962706419784) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 17181597856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243006692703223812) (lf 109964249595928) (lf 140753461575790) (lf 1243006692703223812)) (node (lf 134152365310100) (lf 136347495825432) (lf 134152365310100) (lf 134152365310100)) (node (lf 9003002017000365523092) (lf 1117015860944044078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 6272523563778688778248) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014166282383) (lf 13087637616) (lf 6789203556619568693296) (lf 105014166282383)) (node (lf 105015911211163) (lf 8265042151815214858270) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843421) (lf 9150512904345811009594) (lf 1843421) (lf 1843421)) (node (lf 17249034487) (lf 828737102253850632) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 855771899660582926) (lf 4630618117)) (node (lf 97318121808009) (lf 1117005970372755534) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 9150512894450206359592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 116007872749580) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3309929) (lf 801734202898137130) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 837769590141796376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 1117015864433901664) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407344877774) (lf 950367284923760682) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282224791) (lf 819744752982736926) (lf 828752495416639524) (lf 12282224791)) (node (lf 101717107859607) (lf 94568603566110) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 8265006136212335362102) (lf 2023575) (lf 2023575)) (node (lf 13872496543862660726840) (lf 8707502788712033533960) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 417827) (lf 138551552344110) (lf 1153025970023153712) (lf 417827)) (node (lf 35738356244527) (lf 9150593953745941037086) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214430691488) (lf 9150485886046581620800) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 17249018081) (lf 9003056017858387312648) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1006706695) (lf 3244349) (lf 8560054940210190172174) (lf 1006706695)) (node (lf 32438747488267) (lf 138551552344176) (lf 32438747488267) (lf 32438747488267)) (node (lf 57729259970569) (lf 11543642158) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 950350790235832332) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301985295) (lf 3506545) (lf 1098975076840013872) (lf 5301985295)) (node (lf 105564995944616) (lf 1116994970222805016) (lf 105564995944616) (lf 105564995944616)) (node (lf 794703) (lf 954865381221548078) (lf 794703) (lf 794703)) (node (lf 16443662515) (lf 950363986925699122) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 819747502097350696) (lf 8707655927592038826022) (lf 1302683)) (node (lf 31339772715033) (lf 1008893184392413214) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711950553) (lf 927841586313281590) (lf 16711950553) (lf 16711950553)) (node (lf 9445854496202495295672) (lf 140748226887688) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368103) (lf 864793387533336634) (lf 8707718984583891894322) (lf 1368103)) (node (lf 12819325111) (lf 1135001675372658728) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 1135012667536048192) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677795333) (lf 3293511) (lf 1153025967741452302) (lf 1677795333)) (node (lf 130304007577771) (lf 94569274605592) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 1008908582655885370) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1098994317085540366) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288440841) (lf 3416479) (lf 127554087092284) (lf 3288440841)) (node (lf 102816619585683) (lf 927853678659469336) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 1117002666804314158) (lf 1728707) (lf 1728707)) (node (lf 16980549875) (lf 129756532932668) (lf 16980549875) (lf 16980549875))) (node (node (lf 87971266199692) (lf 100067102187574) (lf 7231916403891613597738) (lf 87971266199692)) (node (lf 12953526441) (lf 7600896314765679738910) (lf 12953526441) (lf 12953526441)) (node (lf 2056403) (lf 864793390553235514) (lf 2056403) (lf 2056403)) (node (lf 68727329235005) (lf 6789167505832317108232) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 26940786663461) (lf 918841539252813888) (lf 1071984262045827132) (lf 26940786663461)) (node (lf 141300197744825) (lf 7822239234749645635624) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 1117002666804641864) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 8560036924712169029644) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1153025967607234572) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 1135017068199903304) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 46734412161093) (lf 9298023796645367906344) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1117005965339525198) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885902347) (lf 3440993) (lf 765703206855852070) (lf 2885902347)) (node (lf 61026184060967) (lf 138550008840216) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 1008918478260535372) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 950356289538883622) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1220741) (lf 116561319460888) (lf 6567788577942053109796) (lf 1220741)) (node (lf 31339772796967) (lf 756691601904173086) (lf 31339772796967) (lf 31339772796967)) (node (lf 679959) (lf 1135043453861691438) (lf 679959) (lf 679959)) (node (lf 16712130743) (lf 8559919828922833928200) (lf 16712130743) (lf 16712130743))) (node (node (lf 855771900802187406) (lf 138550008840259) (lf 7010591507102250238000) (lf 855771900802187406)) (node (lf 1126004372998078634) (lf 7600977379558972555294) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353229) (lf 9298113878533520130106) (lf 16980353229) (lf 16980353229)) (node (lf 17249001663) (lf 8707691939896383438856) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 8560027918612425900046) (lf 9463472261)) (node (lf 128104447385737) (lf 116561319690324) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217785703672605851654) (lf 1008898683024703528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 950337595827666952) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835723) (lf 3195245) (lf 1044928582776586282) (lf 112711552835723)) (node (lf 35737416622121) (lf 954863182198259736) (lf 35737416622121) (lf 35737416622121)) (node (lf 113813011087502) (lf 1135043457082949752) (lf 113813011087502) (lf 113813011087502)) (node (lf 7584211049) (lf 1098994318964588586) (lf 7584211049) (lf 7584211049))) (node (node (lf 31337759285257) (lf 900827138461597726) (lf 1153025969217847332) (lf 31337759285257)) (node (lf 135802505322675) (lf 900814494077878302) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 7600959378354602573878) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283625) (lf 738678308946083848) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1466531) (lf 900827140072210486) (lf 8781695110963702595632) (lf 1466531)) (node (lf 35738356146207) (lf 9298275992726942973982) (lf 35738356146207) (lf 35738356146207)) (node (lf 876645) (lf 8265060184905422045248) (lf 876645) (lf 876645)) (node (lf 141304224555201) (lf 1153055654153191432) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 792711603769704462) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 86864505847832) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595147913) (lf 864791195556511798) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 950360685840629772) (lf 7449976939) (lf 7449976939))) (node (node (lf 86871016292486) (lf 3309941) (lf 855781796473192498) (lf 86871016292486)) (node (lf 12886352040) (lf 954868679756480536) (lf 12886352040) (lf 12886352040)) (node (lf 630857) (lf 1135009369000722478) (lf 630857) (lf 630857)) (node (lf 2007157) (lf 1098994319501459506) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 927848736896958504) (lf 8560118003799113007142) (lf 10671579283)) (node (lf 66524816023593) (lf 6863008537417445982238) (lf 66524816023593) (lf 66524816023593)) (node (lf 761939) (lf 9298113876334496874550) (lf 761939) (lf 761939)) (node (lf 16980599027) (lf 8560027915313891016712) (lf 16980599027) (lf 16980599027))) (node (node (lf 88859811084653856798556166) (lf 918836589504331834) (lf 1071957873766400056) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 900812289283047464) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 918844282663174216) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 828750301762093068) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 1153052356020912142) (lf 40134926082057)) (node (lf 97318390243469) (lf 864783491727163416) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 900825490133680192) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1062965520469164052) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225005487863463944) (lf 3383707) (lf 1062953976402378814) (lf 1225005487863463944)) (node (lf 12416606357) (lf 1117004865827602456) (lf 12416606357) (lf 12416606357)) (node (lf 64327672045637) (lf 1008918473160097838) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 17180647484) (lf 16980582645) (lf 16980582645))) (node (node (lf 120956615032972) (lf 102266124656698) (lf 8560090984400371990570) (lf 120956615032972)) (node (lf 1116998273120780456) (lf 9150422816960100646942) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056347) (lf 7822320309438543102010) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675216444) (lf 1153014972222357512) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31339370061863) (lf 1008913531800387648) (lf 140753461166140) (lf 31339370061863)) (node (lf 106115288670369) (lf 9297978760649094119464) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906709733) (lf 927853680941187148) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 8560054939110678544396) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p40280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f5a9c1c18b2703034c5e0535b8a8213c49ad537fa4424df61f5937b91424de645188628f83155c3e053778e3e04dc176836f068d4dd6088817aa6e7021c237537187aa04dc91247c183561f029b7c5470b594db647f885d07d54dae2cb93698aae1edc2db5367858e2f029b2c44108e14d8e47b88f4a6c316a41dc8155030d1f062cb87c10b6d4d7e37f8bd6910323a4440535d89e214ec283924f24414d6e283814710ff21fc47b87f4a6b31da438d87b9079a1ea29abc87f11ee20029a4c55726914d5630f87a6a6a71dfc2d69249a49223d29a8c3d7269f0bb41a3534d8de21bec2f3534b9146201a9a4c5950f7a16da9a3c8a1114623aa9a2c3eb26871ffc47f885ca6830efc5e0533f8e361c142a98750838f00f40e3533d8aa21674289533b8b32109c289533986c215340a55337814e4a0a316c62f0c5a14e299ac76926671c9c3d45253837618bc92953318bc2175403181eea65f23ac996c8a30ff54cae41b880aa65317fc32953278c02194a992c5ff0d454c8e0238028a64319cc053827d04dd4c7e17885e6a5bb189496e531d8162160298dc61f049d4b4e00780c8901f4b4c40753198ab214e298bc66f09494c56339826aa62717fc312822d0ca54c4638d8752a61f1994157809d04bd2096312822d2581205e02d82a70362205c0ef85bd0b86071497d9304902f06c440b881911de23c44058825038a16fc982530d815e12dc985c0df2613019c29c52618a4e14a4930530790220eb442cc8cb10b14c1604e82a704bd4c0e1fd82dea5d70cec97553018e3e4bfe2ac864f0ea54bf6056826c884b104424b8424a5f7208c4054871913221c297cc24305bd4bde95e880a839306c40e444a5893a12942c0449b8936160297ac6630d194bce1f982dea5cf1ae497352f1888a00a2977c4110a02108a976c1b1013a096c41388e1101e0722975c1bf0baa17740f9801b05f5486e332921aa5d306c42fd81c4a5cf197c34452e5901e238442b83aaa5c7154429c52e1806a4b7e0d885f10391494e03781f08eaf013c929474f8e9e14a43ab48b591c222d20b2c16702ca00a296ec06903e54b6e41387cd24fd1f163e2800ca5b305941d052d783660c7c17347c98f92003296ac60b0d414b4e4708856a5a3066406f467b8cf61602967c8e11181236646c88f1116510ee20b84a308754b3620885f90a021092965c49f0932160241bc8ef106d1ff60a587d98fb21ff2964c57b0959237e37681190fa6237a3cac83b11c2209a3c6c78d0ae21e52963c06b0a714b1620b843aa5871d9436e48dd8c3e194a437c86f11962372954d2a907594b0603481eea57f07ac0f680190baa09c2463c3e707551f5e3eb88c6a57b23bc40b481b8c3e1cfc32947cd8f9a206a457c5c90fae22ba95dc66304b94ae634f92b78cde19c42c0483385a6205c4778832a56b179c01481e90bce00a439492b382720d2a958c81911e2209294fc22103724ac40ea85cb0b9a4a7a958c00f002207bc2ea826c8f8f20dc3e392af90aa0eaa956c67304d920f608182e48fa31f4441e52ab82ba0e82954c82310a9212e41b88ef10954a9e41187e0a54b105c0288611086d4a8e20b80510c2210e23f8c3df05b91f4e3e987f0904723bc4114839903223c441c52a1814e09b294fc1ef003209b2258c52b069512ae258856f09554a76928817ea53702e446287e591321f9294cc551252f167428a52958066105c04c81b5070e040c13088230f8e1f843f580b90232122427e843aa5271f8c948c8e110d94a3e04c80b8a51b06e4028861103a94a2e460928991c2203a943c5f700720722942c67d016609ba455c7cd11561722941c67904d94a0641188ef11791aa62c8854f0b691a9635285cd0d5149fe0da805b054e077a073c8ff0ffd0396072801901cd49f67bc927d1bbe13346f3527d89ca13646ec527b86be0d541b08a7a95730d641b18ab89ef313ac26f84d31bfd3dae02c861903bd0a6e7b58f631eea0a6c7bc4f6ba4f63dac14a8f64a4f70a941498f86a4f3194411c85ff051d49de0e8811f063149d60ad927381661602938c6d70c021c3a937c377081d49b629280ab24d702bc2c052698cda106c24e85e70d6a121a933c0ad0ce609c2932c3ef24c7239c4748860a4c316c43d3857b0979196e32d8b27173618dc5cc465b8cb62ccc31a8b308cb718e431d8bba8cb3196c2e58658a4bf0b441628ab0a4bb13d42a785389ebf080c0fb8f5ea4b7055c0cd525988c2116c29c52578cf21ada92ac67b04d948ae3b6876b0bcd11ce91581a302c30584014446d88e6149c2365253882e143c306843a8ceb19dc33a858094d7297c06b8a6aa4a305640ad8028a49f2274926c8f710fd492e0b080b4a49323dc44e5247837206ec12747978a721e5c2c052458f4216ca921c441248311f425f523f8882130a91ec441097d48ee3b487aaa473164c2d952378cf209c291ac5a90a9a04a41b0818b2467052c918c7ff11fe1fca1cfc26904da057433d867d0b010e761cf857f073948be3318688a45b185433286b0a45704c40af81a2a453180432846918d221a5c2f352278d261a642f3522582c60672911c54d06b61cca8fac3bd2439157635f86bb23e9146627885190aba141a910c5a50a7616142d6521f82ae067290ec12f030d029605280a90b01486e0da82ad070a097290cc1b1038d) (ReplayFast.packedGroup 6 0x574176839d26a60e840be876d25414e0e53b812927254dd63da9408a6a715c42b983a0a68313c43738506979f1c2c28a4bc981222f545e39353163a29dc1b08129179e2f141dc93610ffe23fc42e8bc917ae3a5e1d483ea979329dc0488bd50a9a4d4c58e8129178e0d845e78bc526c21ffc47f87f302963a5ca0f855500f62f225e7cbc726a62c749a08bcf178e05749a98b1d14ee04a40488bd506c215342d4938326e950861eb9334a83f4ff474b541d826e0f6c90f4e979d2e2f42a05c11127d705740bd4e9781222f545e385450b4a4d4c58e8a7706c204a474b8bc507724d849e783ef0ffe23fc3f980fd02953a5e9a98b1d14ee04a45e3809117aa0d842a285a5179e05740bd8111028e1fcc3fb88ff11d21ffc44f85ad0ac63a5a9a9cbc1026e4d4c90f538b830e4e069a183eea6a70f6c5e04bcf978e2f040488bd50ae215cc2c185970b3a168c5e88bcf17ae4884373889d11ee23d49c7938b17893a5e9c08184979749344724bc38b4a15142c4935297832f045eb8bcb01222f545e1871528462c742d4812f27d606ac5e88a770a8a16241ad8e970b5a228444f88a311d223ac3fb873302961b7c373807b179e2f2494cc4f525314fae5e19423163a04bc5e5940b17a2165c53b8e9702f615e43dd941d21f24fac88c4e97978602445ea835b0a9a1c540888e97028e4cbc911540ba8462c742d48bc117ae02445ea8bc30e2a15142c485ad1136228447f88a30ffe23aca10941f0b522f0c0a7815d2815508e5e581a528462f449e6c597279a1eec29585b6a847055c5e581a517822f5c0488bd517861c542d285450b1216b445088a311d65084a0fc17b1d2e507aa10c09117aa15142d28bc117ae16242d688a1114623ac5e187150b3a2f3c373941fa44629da429c8f710a550762cb8bc117ae02445ea86df0dce3a5c5e7854f0a29210e47f8842a83723943994e9797822f5c0488bd50dce048c5e74bc1979602445ea8bc30e2a168c74b81ab034a2f4458e8a770a8a04bc1ad87b50eba1e3c36f9223178250662d288e311d623fc45187ff0ff6062ca0bc0f302953a5e5e585a30f6a1d7487c8e970f1e1e4430393eb02fa160425294158ce21a8a9f5c95302ba056c0ac8bc504d243141c390e30dae0bea9f3c30d02f54ef60ae940c910f23fc443852297a71c8439285e6979b06949e683d30a6e1ea25e5cbc301222f545e3835527d64e542cb81a706fe2c749f38bd726da2f140ae876917a60b841688ec509b213942c08bcd08fa2f2a9b6c3bd26da4ef29f3d3950f662f0c048837f17aa4f9c5e3529789ea4a5aa09c6df0e6550462aa85b2a6db1ffc1d4936c90cb219c43253758fe64dd40a353d791420ea49eb540f858a0fbaa06c5a302f5502e5e283c3243950263ae87a8a80f01ec0a554058e16166c3c753e786aa4f9c5e34bc1878e2f02a01c441280311f425e53eb978602445ea8bc706aa0dfc9f553fb8f7e4fea9ffc3d924494ff63d993fb8b2a16da9fcc5490c6a1cda9fbc3c9080d0f3e0ab83cea7eb13e42c053f38c4a19529c1c8ff0ffe4e0a9f8c07b02894fbe29b93ed879648929cec85d10c623fc45187ff11424e740c353eb97822f1c5e982d9058e43229f4d36f025222940c3880990ce20229f3cbc105ae0b148d353e590060ca4422c8e910894f8e44f93e191d21fda9efc687242d4f7638e87190bcd4f6e2cb93c0a7b3047401453d38b464f4a9a2d345030d4f5e9bc83eaa7ab23dc47a8780a7a71d8c3c753cf90ba218c47f88a30ffe22840c385630b594d7e375885711b7238446d4091a6be1c6c0488bc70f724f3c3a885570ab22f445e484e717a54f2e09583c327954f460d293cca79f02441bc8bc6a79b0f4c90f5387a70e1ffa9e5c5470b4a05549d18186a7931d9c3b285e6a58713e496153c7900e4de41f653c58ed20f643d753c389ea166428a53c189ea1452288c4270a214efe86a90b5055242829dec12f26c14eee431934b03114ee62ff86a0a76f439c1f390cca76b13d428853b38b461e3a9d8c8a311414ebe2d1878aa75b0dbc3a853a3a462051a9cbc12926c102469cb8090a73f055c0d140918e364e7c58e939907be2f4c17090d91da64e8c9d78539275a02429d7c195026e1ea48db8bc30ed20ed45e253ad888213645e653ab826a4ea62228538a7471564048ca77179201ec7c8808f811e003c048539f94ee04a49cf87690eba2f145eb83a907724d843ff88ff10ba4e641f6539fa72e29dc9d18bd702521c6c3d483b327324e7c3ff88ff10ba0fb41d48bc507ae2f0c9d3c35307dd4e8e9af87b127461e3a9d2c61f0bfe19529d1c5950b3e2f442718bcaa73f16a49c1539d8a3a16b29ccc2c517814e5e3db9394a6bf29dc9af8bd1270b1edc9b3c5570b2e16ca9afd35f0b0a16249c2535f8a8e16942d6889d114223dc45188f510c64d7c5e99397178e1c6c36f9399271e2f149ce87af0dbe4e5c5e3939917a64e3c5e2939d273e4d9c0ae83a105da2f0c1dd8bc0a7431bcc38185e6a73f254c1a98bc305da0e841ce816725054d9e5e99397178e4d9c1f7539d87660f5c5e18bc106a64e6e16383eea7331d643b4877f07522f129cbc7c1272b2f442768bd2a727061c1e28bc0a7230bb41ce538f8eb60ea43bf538d8b461e429c5c3d727130bb41d0538791fe226a1e7c3cf026e06729c2cbcf0dfa)) (q (ReplayFast.packedGroup 6 0xe2e1c58874a9271d743d553158f664c529e7c7b328414ed6228888690ff21fc0a252b383c64aca9cec6df24451f163e287eaa6bb1b9c91153158e4e5022982c75d0f4d4bb63198738a5cf0bb41a152bf8a661d4a95dc44108d14a1e02080450a2549e609c926980ca14e27b5c43127693d7e2c885b295731b7c47fc6810ef523de099802891eb16642138511095612a4303847f0d4123c61ab88f491df49e432c48e98b4a4f3a473c5a52739238614b92ec91ab02a4934439f837a0e7a466c58526b9071e2fe81c6919706ec98a48c9837a4afa45fc5eb25cd22ee0de9314917306cc98244258bea1092456c35f157122a61008f5e907b06dc41e48a784123daa451c1b52575219e0d89286831316a40c441dd83660772174c1b705d10b9e0db82e685d706dc17542e5836e0b920efc1b303bd097e0da825e84b706d412d4261836a098212ec1b504b91086208842088471044211450989e214220e2c1b10389141e27885068a0713c4281418d8b5206320c2c5a90309062e2d4818a838706c40e1482190ce208243bc8a310ed1f2e47087ca8fdb23843f6484d91c22132447c8f1111d1f2647887c890d723c4435480d91e2203244cc8f1117d1fa646a87e8903f235440f487991d221e2444c8e911cd21ee47b887a8cd723fc335487591fe2222428c8ff10a120be47f882e90b7216c43a489790b6233244ac85b117121ce42d88728fab22643ea47dd91321f72427c8cb109d1fbe46587ee912323bc448443f91de10fa3e2c8ef0f89224e47788c88cd722ec33545c9915a1722448c8a70b91223e45485c88ad7225c2b5488d912a15aa445c8930ad52226447856a90f722442b54523911a148a43cc8890a4521de445852288f721e423d487590f611ea21fc875087d1f5643b843e801b1f5400647cf8f9e00323e5c7cb0019522e30c81e183660782a41c12f030f16a40c345118aa2166428852238e2a488a8fac5a923e94cf627a933ca59b00ec96652dd83764b72987c1b5261d4bf60de92fca6030dd498052c183764b0299bc1bd266d499e0de9266a4ab06f492a5237837a48da21cc41708711b7627c86dc821f13ec08741d5837207520f8c1bb03e107ce0dd81f284d306f413441ef837607ba0f6c1bb03d907ae0dd81ea8a2f13d428b451389ea144a243c41b090d10d620b8434886f105c21b4271837a09c2135c1bd04d509be0de826e84db06f413642fb837e0bea450c5551141508e1ea9422879f06941e74bc58eba2f12950c3d125414b0e39092c2a64306f4990482583762092942c1bd25094a7e139929ea55b155491c47fba91a165c0488c890ff60b84167941125591fee9c28c8b0122322431b8a9106c60b8403c82cf0ff6023c32c8f8a8ff715342cb8555290623ac45187fb0b6a069ca45814aa9071ce4a4187b31919524602284a8a91f055c1ed81370345523664384ed1911522e0948b3c8a2b154c2ce84f502461c1428a54898a8e1ff4910548788fa12b23fec7fd114952162d186ff0eba1ec43c754838dce3214a3cc4f528f1520601f8086a8ff18ec1b18659011e3e72a3ec6010e1e51ee2eb8652a8f3167436f81230a2951de095832ca6ab1c949aa54758eba51425e7c59d09ea048c5e75473888214e2a27c41d08d54dbe22f8538a59f140476848a18b2616d2436d2cf10d9220e44188fa8fef16949b788a1113e228c47488eb0fee15341b1807f0c76513a2d6c5a50b5951c61ac87150e652f0e3ad8bc2a8df052c9978736a8db164c253546b8b5204a40c35469a7c2052aa33c11127811ffe28e87fe8ec31d843af85e6a8cb15fc3c95463a7c6050a9bcc7f711d221841f54807900e4de41f4544fa89e052a41dc8e1107551869a38736a75b1c7c37f93aca8bf13ec29c545d8e4e0f72a2dc35928b31c5439b5457858251560ec90a0a8a718cc39a545187b64cca282c4f10a094e2e2d4938a8fff16a41f7885d10c223fc47487ff11ce061ca27c5210e6d51363368bd2a8970d4416683eea8931ec4a23c71b0ea151163d89420a887200ca20c84506594fa62d493e8a87f0e74a1ec167250706f4941543b8bfe179aa1cc129028d50de0fb90c8a86b01e40a5543389e20444283521d8b520f1c90e48839146220aa18c659221d4ab6048808f255a3e42a17c041010d4ab603c807d152505360de92ac8287053428e8142a85b210c42e5399a7c221829cac51d0a360cb2288c4f50a214cee27a933aa68b22945eac86507e1234e46a88d2978f451482282af22b12f163d88bc18e361ea258ecf8722a607ec8964a7783b20cb2418c8d5106123d6095832b0412052a3b6c5a926890d161a288f481234e543b681ab272a1db40488bd5178e2f045e281a7163a29dc1dc812906c24d849cc87fea8570ee409483eb26864d829ddc5a9058a034c9dd83eca8534d8c42f4bc19782509e1eb8bc897af15345eb539991fe21749cc83eea84b2f2c39953d9824a4f62a11c137283f058c0d153938b361e4a9c1c47d0b012f263b4815d2711254e3b193888edb1db45e48bc112a64cd63dd836b08152f5e0a3932f0e652f461e487bb26690d1647b88e486870d0c29b83448edb2f045e4809117aa2f443b68bc527262f5c2c485450b4a16b41e78b1d02aa226c47f87ff27054e4e5e48bc112a64a86393937492a72f241e88bc08edb2f245e089530792) (q (ReplayFast.packedGroup 6 0x3252ab0c3732ac1559637394c4aac7039ca7655618e3e1ee4a9f83d12abf1d543d487ad0e06553e30f93c8aa6714dc0d1553180f618d462f5529878e513e069818a8d0b1feca27868509da2a642ac8cb70a5254a49508c66aa530d6c3da937507ea0fe4aa791a6a69f16041d1898d8cfa02cc1364685a89e15642958529089254b43fd952909da263454c8cad197232dc0d286e7168a54c463383d106960d1c0eb82e318aa0b240698685269e31da342c1290b521634278875b02aa0f140c28801100a214c926936310f620c41c985070a061dec15d82570cc6045434386850d5e54cc210553182521b9c2249223298a238c47280e701e654c29a7c52b0a520f249a75553878a0622a27d44f2aa61fea4a9c15d12a55576323864d0bcd554eaa992a10f6a13b44c78a991316319caad955707f2315416491a706b61bfc65b555baaae1d743da85a30f22181c9ba944d0f55556636f95578f6a55563ae93b2aaa7100c1fa875d26ea1eac392872109da263c4c585a30f221e3caa8c6072a9319b42f3552ba68e488aa27d44f2a5554fe3dc9446a89f513c2768cb8aa770d0c189929f0739513ea2784ed153154ce948847aa89f1feca969529289e13b44c7898b2a760f4420484e509b2327c653844108fa12f416d953f0e4e1ad4a99553f8c9a10a4234553b8ff654fc0d28b450252262c4c7858d07fa54ec65b87272a8e0244959954910fe044427284d9193e329c92180df2a870044aa1554f85923152aa6c2ed2a971da41d055498ff606945a2953f07fa54ec3938129196e551c04892b300e6139426c8c9f194e1684220924308fa12f423886b30c9a037c35080bd0959551e03c953d06c623acaa2d32d0295550e2d080bd253954fe36f86e7196e1c7c3dc8750aa7b0d8c31b8738a89f16343fd952d2a5254f42768c67034a2d14a9f9543289e32daaa1c98b131e1c6c3aa87510c9e190c04893a100f20d5c7d28eef08ca139498b8c9eaa83193c3aa553f8dbe1b9ca238cb6aa7b1634a9687fb09da319c0d28b450f7232dc373944fa98a01cca27553183160f0c0c285692a6154ee3dc87faaa7303540c255378b421602a9ac89f27c2226c421812b028e052c0888073062a094417181d7065554ce1e893c90f5154c69b1924d0b1a140c283877f0ef600ec1d586870d0a215c9488420a62f11fc2d084a9094e05ac98b552f83aa003c0f7552daa5a2a5c2a38cacaa5b150429d8a98aa5354a4a95c4ed195954a6a95834f06d60ddca96809111d654a49d886e72442319c54c8079298954b61a7836b06ee024431b873928b61b9c636552b869e0de465b8a9d196206945a48129291201e41bb8090aa5331b454f8cb90256549e03c9488aa4b0724a91c8731029548635a86b30bcd547e3048436a413107c904551d91e61deaa8dc75b10e954660738188aa2f1edca235515901223b2a89d3b10b5954464448732aa1f1da43d7550d990e05faa85c6232451542622084bcaa0f11dc43a47198e321b72a82c57d0959540e3068438a95f52bc28355018872182425654ff80d207caa7ed465281953ee31d945aa9f349440bd54f7a99e1e4aa7ac71b0f4d216e42d800ca9e7192c2f354f18c224b12a77c31124e20c62a76c3c302aa520aa75c66d0d4553a6031824aa8eb1ecca3a54e78f661e3aa72d4250a0d538e3ae8792991312940be4c87809610da63fc5031107220c3bd47fb99121fec27684eb190e536463f54e181ba496aa6fc0a3019153762cb817ca9b714dc0ce54d98b2e535e2aa85b4a94704dca51487f90fe141a988c5590c9e4c42a6ac3ab29a721643e754d1826e1c9c1ed8346a99f15ec257463183ca1ca431854cd808a0222a65c72707b61ebaa09d413278150560ae87632829532602f8088a91b0f64a19c7690f514ea603393a8a82b1e443c785810c0e50527afc6df286532362a881232675322e2908732990b011401f84aa95231c8c17886dc8ff732243fd8a9091eb029406447fb99121fec47a4c838a9e2f3a3fdd48d0ff632063d992ac98df153c7af48998cbe17ac31f868b113222ca62fd4b9265e516259ec04101111fee64487fb11eb13ac63f47fba91a1fec642854f191223d4548c4e5190123d647a816f26751fee548948d034e2cf40948597191232343fd85410b1a13ac27284d918fe32046418555255a110492187b719161b9ca6480730106531406f8c5f18de52eaa64c6e70b1a1504094944f08d6317c637c41d18de140aa53c5d70e1d04ce09994a6a97702f4a5d4c6f8e4e032c43e80e7031606141d9814f02aa31bc3b483a30f5e531e0569282a98b52e49979222a89f150427881290b521c5491188e311ca221c926843d289e140aa33c6df28cd530e33a84b9090d51661ad9458a98304dc1ed8727069552fe2a88bcea97b1d742c054bb890212a2a5cc12b06b6052a447c88f116552de0228434a96b107428148f7827223daa59c5570f7a16ca927c5850dce48849278502a9631414a57d24d113a16b2a56c1230e1d52ae0988028a57f156432792bf08dd52a60398144a94f0bbc08754a58c1a10daa51c3db03392f2e5e58502a8371504373858d0a0e4d6c9268521283552862cb85b4a93f1c542a084f10dce163491188e311ca221c926844d0a0552762f89218a93704c408754998c5607caa4bc6750d6d525628b92a50631) (ReplayFast.packedGroup 6 0x168c3c896172c322f14994878f2c221a6434e870b0f5619b4b0092c50ede0f7c1d8916722d6458c890803d0bfa584c96a43b18eba1ed42d1878f0f22001413b8409061a4dd4392872104fa4a84b0b96192c221dbc1ef91231376204442c83b122c926ee2f881c9038a00e401a820f1fad001695093750e421c943da875d0b461e44b0b9619178a4ca43c796110d321a7438587ab0cda5804962876f07be00144dd914d2292451c88d9615229526ee171839d0f22461c8c6832313760e0c89381fd12ae2564913518785c60e748c591872c350016171839d25424dd439087250f6a1d742d187912c2e58645e293290f1e584434c869d0e161eac3369601258a1dbc1ef961f2c3a0014b10913c800b1dbcb118387000a581c4dd5623ac3a47bab0fd61f22ca448c002c5f10009587e8b591632c3e4482b10d1ed2406587e2fe8005870e0eb4002885710aa4a2441181c900060982b0ec38d2c370c8c4ddc9b91376489ab0cc1bb03e2007c91340058b8e16fc1c383ad10ae4a2441d81c9000a0baab0bc37705aa1022b0ac383075a17c401e961390ae4a240e4561185020c2c204560f870e4632b06ca47142a134451a560b92b22734a3089cea30f582c1c68383230d582e8f68387231558261ac9460a89351243295197a32e467c1c69172ac0f44fc1919122a23b082488e54618a8a18dca3085acac0b0f1c66e5603878a3332b00c015002e2f4aa7fc62b29fd57fe2c8854f0b6d57f627184ed15f957ee234824708d5576e0d295daabf315142d655f78f561eb439293c8abeb037406d8028abe722dc31f488f911e18faaf8c04d0a2d57be2ec85df0d6d57b62e686b6ab1307cc392862b0f5d1f16016946b031615940a9815100ae21e408c84130f89519e44493e128cd4cee2a8851126761b7c0889588836f06cc0db832aaa5715142c487752a5557ae2ce93eaabd315340a355e78a9a54c2af2c15d02f9519e2a6922328ce051aac4c7152b11504e2b8857307454e8e38a854d29da055440193a311120444a0955e387ea4362af0c5512675577e2a88470821f043c01455dd808e012c28955db82ae05f20b0d5c10342067c09a81608303167490f95c102ae14ac09a819f02f2144c051804b005105de0bb8573030157663ad877eabaf028c07155d58a8e16b2ae9d2192ba318fcae7c895102957360ab85a102f5572e86390cb070e42d2ae4c163033d571e295853508dd520e37d9482a95f1614a5755c5834a570aa91c0c10051526ea91842082bf057ca4d55c38b4656faae0c131243d56fe0ab817aab7b167c34e8790ab771f7445b55b98ed24fbc3d455b78dbe2f5aa88d511100552ae09a94aaab6b14fc2a48aeca9b715cc2b883d329b60f4c3d454258dce5092ad9c5930b7156c6343875b0f0156be2aa85baab5b01cc2355425a84a140a9adc58d26b54e8e09793a3290556ae38a958aab531d9c3d755a7a5121f8aad1c28724ce0a42ab8c109027522162a295a2889b13c4226887d110a493444387d911ca052422887348a3304a49d1946a8a13013c962444d89e21464284844d02921fcc3ec888711da55c2226c44d08ae221c4718734ab4b04bc0958a72ab4714fc2a68b08ab43162c283559f8c46188429c559d8a76150429e8aeeab372c342a38e24a8931804a245599836a071a407c1c5101e0ec2acbc12b028d56562a6888927c21cdc2908146a4ab0e8492a839cab270044136559184fa0532ac7c2d50521563613285e6ab1714fc373858d29c956260958bd6ab0f15542db55859f823c9c07b9030ab070ef409788e907d556060ae954aaaff0d0c1818248aa5754ac2d6442d885a048499e4991932211a2abec7d70d1555ee9f09579913e4882abbc6e70e6555d631281f2aae748c4a765569a6c62002ab3c01101112a5654a92ad15251bc63df85950aae1bc2006c873001954b60568028a89317fc3c64891912221a2a1ec2ed0ed25534393839d287a1eba96ac3830759265633992d48d0b0d6ca0d40cd8ff606ac34287fb019a4a844ca543586c650d29aec6df1112488a654c0a704d92f260319480932b2a6c65a8caf2ace54b442d95570b461ed43ae87910c0e069437b8b47025213c42d28993132e31a465d8c790e2a53b440184e309ae21e46508ca9087a11f4a9084bc93230114962485baaae168c3da875d0f22181c0ae83cd24760e8c9ba866d037a14bc5e9866188361602068c60f0e1d0336a2487fb2a5a1a149ae8a9b0ff632d465781a5168e32f4094858509e216941e88991132a32ec373924f2442226c44e80e7249a4d8c283811502262f2463c81550eb6061443a877b019a03540688661091e216a9aec1a526ba2a5c54c8a5d151a04bc910956911351fd6278858d06b61c5403d86e702961fcc3fa932d110e493447585032ae3112c39a556189d2326a9aeccb5195e32f46348cbb268f4d749a39220a8931a14a248a9aa8d3107425454498ff61a14a2494690ab2264c4cb9560a8931fec342944928d155be2748b3eaadb31c42748c76a8d332d42748c96a8930694a968b4718d204a42ac87b926b21c6c1bc875518f2193ca768091100601e41ab94688df74e1c91046858ff606ac34246f18eba1c6c5e287a707ea51243aa87910df61bc430f9548aad719143b0556981ce54a454555678dfe555a325c64b0e9d1a16276868509d6)))) (q (q (ReplayFast.packedGroup 6 0x4e360dd938ca39b083c8e655b18e2a5822acdc58f2b6150d62a69434a98b1534a62553d8a9a54f262fc54d18bd530e2b794c2a7770efc9dd47358a9a1cd2892c3772c91447e6ec911e89ab1354892481b8c02206a891c5f1224555361ec95b8aa532214acd54b9825e54a2927c53b249d51661eb954c88f71534a2c443f8a9a52e220ac41508f5104e209843e8fab104c3ea54f38c1a53cab34c22b1791599e30f9328aae30184ab85015890a4052b32c5a32bc956d62a695b4aa2f02b413454bb8b4252ea0e3c5572a2d06c60d881c6919709dc4654425806e10929e6c6d90bba175c35b86db0f5d16462a78590835306a49e654b38b2a52ca961c2f525851bc63789348acc74f1c0c452e389ea4b8a28fc0e70b521d6c9b081550a3e21d2b30c581298702bca6153518e4e4d42b2fc31906221b5c38747358e2a0d6c39a565d882e1674b2dc1230a25596638d8538acaf0ea4ad849a1876e0ed44d053b7a76e0f841f190c8acab151c2a08a3a932f168c0be4985930a1a1c4cb54fd82ba0f34aa5546d931e28ac2d080c7095d44be20b841b28d9448637388829edb168c091870b29f93d6611b81d491533d6489788a9224208347b64397872e1602b29cbcd051159462d1841b09ee593e0ae87630b01282650484c909b62832504ca23099e28228aac75d083613dc2d181570b0144be7ac8f8b225e07ec8aa564d847258d2b25c59d0a2559260e582d504a5591e1b095e8ac8b072c189555fa23a1a7c33787a69107163444185068b23164428954f38a1e10e23c1c64529e51df62ab87b70e36557ca8b45618efa15843c153a387860d6c9d1443b8096182421d5643983a305c3738c1eaa5f189411086052a5d590618183a0ac7f06fc0de83a4ab23029cac8563d8dba179a33fc67f0bcd229e0d988a6ac77040c01688df8da2237a995d32b05d558e647483ee876301241d856378b9a0752b14d629243158d63029633809207529a2d345244158c631281ecac5f1b44175562d82aa51aab15c605047e010c0ea561d84665872b14c7dd1025589e185878eac4b215c41d82e6ac4718940f8562182de0a1ab0fcb87083e2e0a97dd2fb03915876312806303e1586e331825eac33018c043546f825251bab0ad32b0391584e31581ecac2301a40f5522d8cbe1a2a25ac4b524594e36312938cac17018c0f7560780c607aab00c0632ba318940f74b2b81ae034c595438ba5ee461a1c4c3890715556e9728326a71b07bc00f85e6a6eb01648b5537384564bf603192d78c5607ba96ac2ab013a097a925c05903c1475e22c863ea3ab0ddc04751d382de0c428e7c66504bd47362f886c10c2a57440e2518b8d82185431f518780b60ad48b5518180c600a28b5c61b03bd459e34a85e6a2c749fc958930ea2bf02b491b4c3589ae13b461a515b861e05fa8a6c62b25810c9e01a81c2864b0c9c2908324a2970c4c2878310a29300bc90c513d80de01a425f51358ce609dc97e5133806a4862893c5bd0b861a2a88fd11f1bbe133c6ff4dd989c23762892c4cb09a237726ecc4d509ce376288fc4c909b6379a88ec66d0d3d442e030913ca02b036c9254fd788ca180c02284389f2b17fc303874c9ecf01a4ac44f5b8b42031c0bf4bcd84d609c4053829093471b4496b4993808a180c2328436930718dc31a8c229303444486a86c7221525ce5238a4b1392259c4d7863706b207648af495b8c6e0b0c0ec9154800b1d743da80052ab64dd439285330f562f3420d85df004a007c4b686b68d4709c414341af8eba1ed4a0240059eb600149ba87250f6a2f1416a944912b5001600281bd037200542e987b50eba0a241439405087500169ba87250f6a2f144c09449130206f40df839d0bc206e40d785d3000a4dd43928bc503ea264c4d1897d12e644d48e991cd202a00f42fe81c7102621c47b38983092e1a8c7eb4f67891210847b2c4490ca1268e00a8023134603227adc1bf000a1ed48ec8973837a06fc1ce897d254225dc1e08972930306f40df839d000a256c4c98981239e47548bf838512f9264e3da9616930317842e9875d0f6a2604351938c93034dd429985290eba1ed45e292a10b3e1e3c36f899912ee264c31a8981255a11bc4c58073120a1514a6249a38f6a1d742cf879126ea14bc252837702d6102a4adc005037a06fc1ce81b90376256c7ad9125226644d488f82a5224e268a4adc1bd037e0e74950895712b63d940df80050f6a47627b2c3c112a93d6e00a81bb037e00740438f669eb33d6c107820304363d627adcf5b042a07f47b24f5ba23a3d6a7b3cf95042a07f47b34f95a2b607ec7ca513d80820232896c31902160bea893d135070a4492891c1fd03893f5e8eb8385230106460c88fd6a23703342054fd78156037a4ddc75d271900163da875d271a4dd43da875d0f5600145e687250cda1adc299852f0eba555c2d187090d4625ac23e858102b625b606f84be92d7007400f8bd292bb25ac04843b18c160752002d3750e4a1c8438885330a521ed43ae87ab178a4a843b783df0b461e443c7866d0d321a743859601258a5844b0b9329000a06f413b9227081a10241a783b113760c8c7eb895d12d707f4101912c92bb007c4b5896d0c6a4dcc4ae4fd7a36244f48f6920303ee17f440749bb938a27042c5960b035627221d8d2a126ea1c8439287b50eba) (q (ReplayFast.packedGroup 6 0x5743b483a2a3d3468c36191e88ce31824338869ea69f1da49a757398eca1602b9bc87110264862b9ac6730d3d5cce2ff86512a77175434f53f78ce609c2610c07b00f230821e4c3c927ee0bb4a9d57318b2e16e21acca8106b22afab97c5290a560d1ab96c35b17ad5cae02f8086a2271a1c889570bae165ca60d597278b2e1eec2dc572583720c5a999c3d12665422684490ecae4717342ee870eae4314fc2a68b0aac67183c13f9632ae3f0f440d587bb08154226844813f1ea15396a72965f29de0c4412585cf06760beab64c24b2d92094ab8ec2752e055c6e306971980964b12b86d70d2de954e60d587bb2bfd0cfe0949538867b0cfc19e8538ae2f167418596c6ae2b1c9c3d6551d8eb65034a8e571385061a92b88c2cf18115c3e30386090a2d5c362e785dd0d3d5c2e1ef970989ca0bbaa06c5a928195c1e319807300f2449459657058fe6039ca5c8d0eae07029c06457019102222ab7fc26307455bf69598028a89f039ca2756fb87822d5ab63d2992d8d5be6a1a8c38adef039ca5c56f58c0e1c3a2e4c329065a0bac30e85c8ade70d6c38a8889108a488c19486df05c60c52b78c079181155ceab99434addf0fd487c56ed8eba1e42b75c59d0b012f2e22092e28b1718ec2c5841f17955ba63f480feabe71f54af956e78b3a145ab72c3cd24755b8ea5c94ed15455b7e1e2962cadab0cec12554e9a24a072ca748088826705640995671879a102ab37c3cd2865570e18291d0aab304a4a2754e58092072c06442ef85de59c41e796df09c62c446b08df10a9a0d6cae18111079e358438a81232daa388c718858b2ab25392ae1c3cf1ac21c540d281572b8638c4b378e230b3a05eab6fc4e316225b7c7118123148a291c0d283d303015b7e1e78d610e2a0d6c2a6858b2dbe0444b6a94e52ab238c2b6fc3cf1ac21c541ad858b0a9a291452381a52b8605dc7189425083a06940ab83d327a257040cf852b0a6a04d405196df00515b860ab921f033e028cb0456df807e11aab6ec0e72daf52e467556d3835a4ef2177c2ef2ce3138c6e855638a5250ca247d363249a163c29f86e70a06123c39c53e5a972336a177d3e514e25b4c5b58bb52ac60dac2a6858f091216b444e889f11124f841778b3106c61534a1a80790a42050c39981110dbe1b9c5d8859d29290bbe9b1942716fa1d6c39383d106d625344a5858f0ede1224b388bb10b3a048ca4a86df05de1deab38d363249a163c3b786e726821dec08882ef8d020bbcb3856d3976a29c4ab1858f091204ac1ad854d0e5616b49a3889f176222242ce8123244611eca3386df0aa252541bb865aa7cb138c9f2437186e24aca9f2cb112ac64f941b5854d148a291c1e88727284e36843ad96d70222047c08d81232da6388c1b186e7110630fc34092b3196a00a40e580bb2b1d5b5ea138da102525b7461f94350fe6039cb6b962cadbb1c9c1e8836b148a291c3b78489196a0bbc0e583192db7181cb6cd11d2b521a7ab6bc3c51a294f9658893e52ac55b5608881232b16388a9f2cd6106b61c54094854d2da64f946d094ed0786200c44493e1108a1ccc23d843f06520cb436f82e304120c541bb8c3eada7044409196d1a836388a9f2cd6102ba0f343b483a105c60d6c38a81291a2a52e41e393e4ad9f1da493983a2aa4750d460542ef86d60b540e592b306220a24ac782ef014e548aa4ad495278121d644e9363113616a42c781550eb621d4247c48f0ef552562a89494ad9b5484a8756cb958652e455856c980c607caab1d56309c638c2b63d2a50a2d5b160dc8310ad835b0409794ed0316034c66d56c19a56332c0aa96c2aac7558c5da858714e25b049508b6aad8315342d696bf113d558e95096c11622161c5888545158616b442d889b2ac62b52b60d2a110b65b02b61c0d303115b062718da11ac253b440196bfa6ba555ab5ec5a302461c2ca4a41cf839e0c62b5dd3e32ba953e6b4494f8ad730d1439856b782aa0ea49dd56b5875250aab59c53f2b42448443e85692a315ac62aa923f2a1215d424293a901bd5abe2c783a92cae5ab6a1483ecad57003c00880dea5db0d842a69339028e01cc088831106320cec36f92ed049d5aa62aa9364ad4f034c1df96a5a702062a3ffc15507721ffcb4956a385960242b50c2cd01215a7e1f7969da85a0ca2b4dc3a92b3650a41f85697877a04a41b094c52446238c47680e710ca5a5ab4cc12906c22124421932d2696217499c9697831603c41f755b9839604ac38a8889108a56e4911832902221b7cb4ac2e3062d5a4e0aa83b927155a461dc81292c5a48c499c565b8b2e153cb2d568f8a9a0d8439b546f8a9a51bab46d0e721ca0e1485c5671ace22d2ab45c7b328115a26060811f02ed5a1e0ad80bb02f95a160e58248ad07106427b8538979714fc5e55681837e06ec1a4567f88e211acb3ec603258959ee02f9679807e022aa8dc159037e0bec2f192508e7313c42c5887a8b931f442e447318e62146c39c4bcb97961ce2a06c1552a35448629f912092730c6418886d705f524de49b893900514c8ea06811b264605f2b3bc59d02ba59d6091817aace7509c56356718d0e2d1ab37c58f083e5092b36c6df2c93165cb24566b8a4e16d2b24c54f02464f02b04c135021200a2adcc12b0e2a153444493e1108a11ec0a4832d0c6601cc0eb81cb0499) (ReplayFast.packedGroup 6 0x15342d48715077a20e4be6969910060cb419491f50316016c368856502a2035407882eb2672317c41f87f30c321f5444357c383960dfab6ec1d305115b5e179927108d24bc620c92f0abbb4f841d9978caa3b165ca8e85552f92577419e942709ca373c6eb8d390dce488cb6e88e2abbb0cf4a8e85550912577427281290b2e34e41ad946710065b5aaeec59702ba1da427a8581083610b4b1f85550e4e0f5cbdf87af2d9e0e8c33c8486aa3b1394be147d982461f62a54c36d25651f662cb817f0a9e57749ed433d8b2e0cf43ec951d29521554be4c7b30b6552a66e385970f661d743c786df06c204a4bca94a89b8f0d846e356a98dbe5d4aa8ed7d70fb12646220855513225aa23ecd7cf067a1f641ad84e50b2e1ecc3ae878f0dee1c24be48d3914062804393914a8fb30cf427287b30eba4ecc36f8597025215343ec814b00f650446da47d98a9a1fcc3ec80e711da58b439983b30e225a2a19ec129067a0d84a8e97d72fb15f361b081292f995f66bca8cdeafaf0d84094969301fa5a42beac2d11a395f461688df8aa3b547419e57838aaa165ca7c817b088a04e4bc157cd8e2a0ef441c978d90c20fbaa8ec36102525e54b5a84e519b5542e05d88f6a9535e8c669541786da0f72943c3612d6a371e094979519b534d61df8cda867b0cf42728dd6891f59fc238811f29dd0cf619e92872f9e04a40aa84cd1a6a13c4373848f100258b40c283c5019633942c7923d08ea54743438cea9a6b04a42c7875b099a15542a684891b8e373c2208687282e2004401936311124f843bd94350ff61b7c60b81cb1a6a0d3c93b83192cfe0444a544d358a9a052caf4807302225aa418c863306da11ec69a5287af9a4a1c24788012c5a0f1467084dd19d5505ebc6962ca50f137c6d8433d867a5f3a8a5d5210f4d0cf6b24965b282e0d8c1ad872b0ff60d3c20b86df0a9e13d419e842d2296139469c514b899a4a1c343914aa50f1d6c0aa858f02521dec47980e7030a0354272914b94025efc6e5433d8eb6596cb2486f90e1a1b7c091854f09ea163c2cb8489254a5294643914b0022004c943817f05f615fc39397d107660cf419d962d2a162004127936318365f4e343877aafa35b643d79237051d41fe06a86af20fd505ea0b97cf89ca35dabe6c4df1ad95f2e39387a6a82f5924b2d84170dbe153c27a854d02aa1d6cba994170d0e5f0c2168a011a725efcbe4c4cd1b955f1e43d8800af87137c6da54178b1e04a43bd88f311f6039c996941703095efe393859728e6110409c88f70b66494424285810f3212f2bdec0cb24795eae3cc8580af47153403d863502964cbc398578d878a339a939c11122411f3e939839e80bb01740a881530f9e1fbc08b57438e2a0d5439957098bfe1942b60d6c109ca2c4241cc36111124f84422847b2446591c99c8329065a1b440818838ada70ee4bc656c1af7e5e8c3b7970906c204a4b8581832f2e5d0cb6083812da60444af487f327c21f64073884310c223b4a3583eb02a20ebc42b883b2f7a1c54194962f24455b061b081292d825a4cbd556c182520d84bde872b03060f74bcb81ad21ce0dfc15e95b9100653b4b6082c719b15ef6bca8cc8ae875e8c2d1970906c25c2c0c184892f7a05743b181ad277a599408f88f52e065d0c74557bb86c25eeabdfd4272e120d84094970b2f7e5f0cbd557c58222591abe1c3610252060ca15969326c20af4401888927c25f041b681cb25da06b49db57c1af8234541668be4af830afc1638c3eaf7f5c24bdec36102525eacbddc1292d265ee662a82c7196920e61758839114d5ea6a138da4af1715c4bc557a3ae120d84094970b03065e8cbd481ad2cee5ec4bda8cc91a1e5ede3739696af6b0d84bd9c1292f295ec6bca8d18af5f0c64303965eaf5b1b9c3bf57a9ae125e8cbcb970b03061cac1ee81ad0f864412bd1d4272e120d84094970b0e565ea4bd197abaf2a3362bd4c183035a5e9e1b687c321e55e96b5a8c76a7ab217c2b493d4af4704a4b5a96931a320afc62157a18e4a1ebabcfc1cb0ff55e762be817eaf371c3494b5799877a1fcc9f080e7108621840c5832d053a0fbabcbc3bf077a3322bcac2c52d4d1c1e38386990f255e4e91b80b32f23056c2c0578f8dbe4a62bc6c3bd1a515e2e2bf817eaf134944badc8f72eb55e1e1b096b4af0b17442ec8652af0715e429c553b8b9654eabc0c5d10bb21942bbfc24925ba094abbec0a32ef5123e2d481550eb6123abbdc05f01bd5de603e8a80aeef0ddc16a840eaeeb18dc88754f180a253c2bb9c7bf2e615dc603d8f56aedf023c7ab576d83561efc2075449a6aa5122bb5c5cd0baa194aa37c07928dd5da60e58318ae935d2468c512da25a0c4abb3c1232a1b167428b92992e1e5432bb2c59d0a2e4a640bb970f190d5d8e0919298aec3167409194948c5b07ac0f6806d0c594f6e2a793db294a1642bafc12302ed5d762a68129029102ce0598270aeb711149715759837206f41435757837e0bdc95a57558f6a1e42ba9d2232a2b5454a7657518f6a5bb2ba7c5290a560d22ab1c7bb079a558c2db435986b20d8c1ad8bf6ace31eecb38574d80f218dc62f439382aa1d6c1c9574b879a101aba4d2672e8f0f1406982c920c15d161e88406ae870bfc1d257418f7606ac88c573f8a7e4d02ac7c1cb2b1d5cf63ad9120ae77))) (q (ReplayFast.packedGroup 6 0x5e3c1b08129283643cc088811502260dfc185830102ee07d484e90e32e36070c2fb91071016204c41b887105ca1fd4210578f80ba2af2bb1d6150e560f7c3b687c313d613f437391192e1a445429f8687091e5fec561975b86c25ab609497951995585639583df0eda55a63e1942093d71db4ab4975b13d65dd49b683610a9a5ad46928d891b16048cbfd84e70dbe4a646be536d957a4db456649eb8e560f7c3b687c32d5a16a4bc1848f02461514bf8908b1136227c07393e12c2a0d8409496b5029634ac4f58715077a1f12badd5690e560f7c3b687c32eb65dd4a8e83610a9a5ad48798d8b06da1624bf88c05113e1fdc31b88891afa1cc436f97631b1154765668afb02aa0ee41d485892a395dd657e97871b195d6eab4872b07be1db43e1975b2f061a1c88a90f907522b441b0872721e6557c1b685ff2eea301abc1cd9b2f0e2c2abadd5690e560f7c3b687c32d5a163c24781230a8a5fc444f888927c258541b081292d6a4ce4879836d2e2e302c84e87f7042a360cbc78730ac2b2b54ad8c3a921f155a639583df0eda1f0ca1095692cee221457c8e031c0a352c1b081290b125fc41de95b1193a227c47483ef2c2a30aaab4d5692d5b13842475569acee55a45855615857a56e2a8ec8e72ffe2aa2a05c2d107d90176373858d0a7e13c42d4871506aa0ef40979743284a562c47184110076039c421888723ea062c0db805ca50f17c4b0a4c8b85d617040e4476d8eda1aa4645940b06c25ad4943951d06c21b9cb5a81292f4604a41b088a12f2a334aa8ec8a109d635faa05cc8b0d52502c2c686e72d5a22842c985b50a4e5d6c0aa83b907524e3ca8e88f308fa12fc07380cb03115d6e2758acaad5b2b54b31d6b71561502e56896b71559322e354859319160d84b319427281604a41b0815d05a205ec0be8111018e57a49f0886107de0ef463256978bfa0722b31c3610b2655a4a05d40b283555a609483612f2a34429a8c36d26a1322e3b485932ad216d42928c8b08fa5d6a645c8a1191555a6585942702ba2b0c0bd871506aa4f6aa8ed5690dce5472ab4cad116060b4406a83b92cc554769dd951d05a22a8c1dc96acaa3b2c1c56a80d507724e3cab4818893bf165c9f54487814a121a3b6d7e713be1db41aa836115791db63b696b52a3a5a5c69297b71b115a5e094859702ba05ec088941b2bd2352c38a979919f95476b5a96492cee1b7cb4b8d248edb165c55e876d0e2a59dc0ae8af902f64f6e088958a93bf165cbf3942713be0d8457e8acd07521d6ca6b8ae90a9218d43548af90b1a1b9ca8e49df8e4e509cbf3876d02525ad46c689df13c24f6c6c486e728360444bd197831af94f6e4f089df02464f6cbc1d78318e54f6e09193db2d1231ca3b6cacd02aa0ee41d497e30eda2184444851d0dbe1b9cb248af8b02b01a406f53c7a78e061ac09d25f07d960462a297f0b01f1634b9f580d841e0fc2c05c52d0b01602621395e129764d2ac03c58d271d60161b08518b0070d84a15536d86aa4db2c00c3a92d5b1d6cb56877eacd7164cb359400aa3b54743bf57ff858e0fb2bfcc2d101aa598a9bdd37b2fe15d6e0ae8580a69710b4bad93d890931c54097832910924ec49a597f8affb33e468285111a255feeba188e311d6039c9d897f9a3ea158c2d657f79a0a316cbfac15d2fe71684063817cafe316242d65519aa322172bf7c86111121cc2bf6c3bf077a333a5eacbd511d9322e26c84eb15d5147628e8c8aafd70ee4bf4c3bf19bd5f9e2d5848eafcb0d541b08ac6afc70ee474b57e186be0b2c1f757df980618dc6c157a99a325ea4beec0d3058a4e02bedc4e51be15ac6b5885809cdf3b1407a8e6eaf9b40447c880eb20d55efe1688d14ae0709e4b8157bd8e4e0f5ca8747ff859a18dc1af87feaf37168cb60570ba66e0e8ab6bc58f271d5b060ae817e891f5c2cb60833d091e137c3d9859709ca504457856b38dbe4992b57c7090dee179a9c0c15507724e040c4448f867a123c2728b18954b2a940c4523f958e04bcbca8ab4954b034c55a448f954a0cf491f848f0dce2c2c16897cd2fb9123e91f8aa5067a123cbcd97db2d5e5efa485c6370e61123e91f8aa52fbe15542c7833d0b2e122439584412f7a5f841a783552f7e0574a13927b1586242c55f8687151a072c550848f077e034c04296b3022205fc18c83112e3602ecb6b57e1afbe2a942c797bd247e0cf4bdf97dba84e497cbed853f2fc21c541de9265a4ca1ccabdfc4e515a948fe91f833d2f7d5e6e1aa96af2f36509cbf0c4e515855abe1dc84cd160e0b44b5757bf899a1394583579b899a2b3ab58c7692d9e5a961d1867d090d59b616883f0a47f59b4bef85552cba10b427a8aa50b1e0cf42cb81832f7a5924091979b0df248fc0ae87690b0258fc241952117a65ac291fc555121e2b54bdf952105a22adc91f8355077a04bc06596a4af7b05541dc938f11e6039c28f84752f7a0622befc33d09be139457857dd95a20574a2c97db955a2afcbe7c2c506aa04bcb5357cd87725abaa8ec8f9111223cc073872f0a424d82552c33d09ca2b8a3ecc15d0fb11f560698aa4867b1394a8e836102525e543ea8449067a0e04a138c5f19955f2629787a68fab0cf4a13951d07020d8409497952f925a5c26f87d4af93137c66256998aaa11042354c5fad2e1f561b081292f2a) (q (ReplayFast.packedGroup 6 0x5cfeacf8652a8b718dca2d56d582221412b69c60925895aee0ae963eaceb42740fb90b2ace700bcb1bc5f7243155e6abc90f28f174d54b8492290f1558561aa8361158156e625794f3809e53ca943c727250d55ee47383ecaaf343641f390f8aaef1464a1c85632d7554c61d788591185548e28994a5278154762478c2caa27544c431469195221a443c955019eae42740fd90b2a9f704bc1de818aa9cb06fc0dd834c89cf0ef42735491891e2ba2a21d3fd0a525a2aa1fc1110a3150c60e88286a81f08049ba53e98e4e4d2a9dbd3d925314e4e0659242a71706fc0de839ca703509c6a5536d8e164e4a99cc3bf27354c26091870b2eca3db253bc12f078e29da976c12f078e48740ec9442a50f0f5ca2c82ed287e543a927d5e1061a1442677cd7b078a33ba91fc3c313d547d629a967ea11313841774d9f8b4215f4a4892509abf15f40be4d25878a33fa689c12924660612667c06b26112f0e37c8a9093d716249f448e986d65d12424c6a521111fde340940d08ea12b23b6c05f005110c629f957682271524a7d405d8eda10c41dc81130b560174bf287f71006039c9f0885d07de0af4474848f13d62284be885491786317c088943910912f0e2a48c6d153e54c465e4aa5aa0212a24f5cd53160256e465248e988621db402e97e507721fdc073885d0abe0fba46cc2c52fa91db63b6836100ba2c643b6836100ba044c2d5848f160221d645084eb15e91db6218805d0eda5a4c09497dd15691db621883b900ba157c1b690e70dda072c3b6884996320b1c55a476d86da0ee4094962d100622249f092ec8ddb316c1638cbc886310c41b0835500ba59cc56c461d877a04bc9c5455f8abe0b1c1668bea8abf347415f8c468863044c2af84310b560174247923f00ba04a4bca97f6886301741ef8d2f15b204bc19e85971b225e5402e8431100647d40a7817d018e31f22afd42700ba2b64227c1292fb1044e089844f00ba359409783552f61113e02e8113089e0d8458a444f80ba5ea4089c113089d148e02480a704f258dc136444f8a8a01742d497e50eda0ee43fb880301ce2024444884510ba226c1f792210b5a157c2c388750e2a04bc42497fb0e6e0cb429186d10bda1b2c101861d089e1bb446c863e90eb357c6368d530246317a3fbc3b902aa47d4b168ac68edb0174bf2876d0fee21d4073885d281d21d62a2805d10ea0174bf288a510ca503a43ac5ad0ac651ac8fa8ac68fef017455a8cdf199e59dc21895791a251db602e97ec8227509c02e876d02261fdc088854500ba21d40aa83b90a322c3c2c2922111ce226c44e889f07de039c9268889057a4d842838a9f0a421b7c39b863311d22a241b681cb21ce5b5418948e9857e2ad243acad91b3e55eca1c41138eda017408987f786c22b6458781550772488444d80e71549044e3b6805d0e561fdc1dc8155026621d4587858511ce0fac1f782bd02ee2a7c62f80bb05962a241b6811290eb0ee4b1680e7113648842718cb318be38223fbc54500ba1fda3b6c12300ba1db41b08a9f18be138c580476d87be1cacbd3876c8fef2b6409497e911d2503c66f476d80ba1fdc27e805d0eda2a2455a82bf01a64e023b6c3b900ba04a4b1696912d26200c44484e310ea1db46194875843601fc15f87310dbe5ff23fbcad9181e04a42ce817b029e5fa49c582bf19bd1fd62c687c58dce4e3a3b6cc5f012117062ce967489cf0efc660443182521c541de8838836f1c342188516822753949db405d8eda0f7c39585a90f861fd424488750fee01741b081290a9a5ad4879837f03ea06dc2c686e72836446408a811306020c2c871909d0386202c409883710e2170441e41b78eda1cac1ef87c317860d84b5a854d025216a44f597f11136227c073884327c257a499c811109ce1c541de81b70f89139e69395e109ce348a4f5c72b07be1f0c0c196d313d52f0e1b096b507be060c69583bd13d70f74882405da49e1b9c02e8ab715820ea45e147f78e560f7c3b687c306361fdc27e86e7223227ac1b096b5283643cc08a836d06020c2ca3e90e3213a443c943883c93d71fdc373858d0a7e21d43fa872b07be1db43e189eb2fe2227492693632e7e4e3c0888d248fef21d43fa872b07be1db43e1936d06c204a42a696b521e60db43fb94312fe2227c9f095e902225474a1a8c06aa3b1cacaf084e70cb25f7c88754318e56366460481230c6e5784a1847f786c25ad4bc18da11816048caf085890fee360a9b6c8750fea1cac1ef876d0f86493ead88ad1024634965478c5f818e05da4f5d5b115a521d63fa84890e560f7c3b687c30b520e04b0a88750a7e1634373911913d60d84094941b21e60454089837f06020c2c0fa90e3213a070c4058813106e21c417285c185d61c54ab285c1284a527c21049eb8eda1fd4b0a887500ba2b042768ac290eb0e0443a96770b4205740be80c718ca32b42748c5e90eb1684b3b815d02fa031c54b47f58e560f7c3b687c313d613f429f86e722325c3488a87f52a3a21d49b683612d6a362cbfd8d2490eb1b9c29f8e950d0e123cbf8924f2ff621d4695551daa465dd4a8e836102525ad48798d8b06da522403c8c04aa471b9c29f8e950d0e123cbf8924f113e21d49f08ad506c204a4879836d2a451fd639583df0eda1f0c4f584fd0dce4464b8691150a7e16a41c096152ec6) (ReplayFast.packedGroup 6 0xf7cbee85a130d61ed43ae87910d3a617cb7b986caa370574a8d54c38afa530a33ec53b2ff919c624c8670816719f40594973af0a25caa33c35b28cd11362a5844caa8f1534aa354158b465052a4fc12b293d4cee1ad933aaacb14fcab2557f86da55fa43fc54110fd595e2c79656896361ac38d81830b5606b43dc8547025212c440193e130ce1564c3783d107ea1d543278c3528d65f9ac37c5590e361ee43d687a90ece1adc32183790ea9619e26b8cc6896361ac38d81830b5606b43dc8129186e619c0aa93e529da58b40c283b301aa1eb43d487670961331e27684e91bcd12c666386b706e6187c31584b10ea961ae2a3812930d60554c37985f2eca490c0658185304b039c44d9824b0bf5f74c2f586fafba61b627684e91bed61ae61b97dd30c161a60698cdcb0cf13b4c32c4d71b29618e27684e91b0561862768da6b0bf13b426b8e1eb0bb02b4c0a585b877e0b1406982bab0b313b471a4d1fa972347ac2bc1d920a1615611682deb0a705747ad58518c861d52c27d3e30289613620d8417095d5d5e17c9756b08f01ec613522b8ed2198425684a90c1248aac1dc35107dd355e37f87b127a503666ab80d9199558fe06c983a986f58fc61b57e58dbe2332bc7d3b12fe1560e2a383532b0558fe0c185ab07be06b22b1c7f327c2039c44f8562986f060c2d581ad26b25f74c2481830b5606b41e6958105ea05743b483a32c7e4d6442d85a10cc25f7409485472fca611c0bf978f02220c0cc12889f27c2051403980cd05221a5434d8bd30bce543c35a861f0c56449445484d7186d611e1e685a1018e60da716c5890b0a38b20e7c377039d51ae03c98468ac757542b1946ab097154c9e15825afe26092c24c4ed162d611e1ab814a92db007c012841912d96116094818ab087151cbf85841877e0ee466a583fadbe2692c1ec0492e0560ee1df818ab0730f1469058378ed205741d187cf266e14bca875835877e0b140699060b0670d541de83eeb063120405a582d8d3a0a3a348c6910dee60b2c17c4ed18ad60b62f387090d2160ae16882c519b5198627b8660b05313b463c582782520d84b49490b86be242ac12d22109da38aa068c0d10621608e2768df8b0431c44c04581f89d213b46da581d81a63382c0dd46902fd5c2e0ae80c72e155b160df96c4ae4b06fcb9258198dce5e0ac0bc69d0f2558ee910963ab0171c2ca3257ff8252591a924c75b0b125fc49248780affb161428144e78772139abfdc4fb09f20beabfbc47d30161312bf6c2d118d15f9e27697ecafbb060c2d5837103595f562298420af6311f426057998866144abb2c47d2f3156deaf08511022256daa5ac7630e165f52a34c5a128d151962d0869d28ca3d6aa34c57d02d612ba9a0c5a1022205bca348504955b21ac4594371a96a5d941b89427155a1514bf8889b01ce5f7455e94b915512ab61e6942702ba1da41d185a1155a13d4bc780c70f9d2ab62a297f11136039c0ae8aad0a8a5fc444e924d0b120f7c9a04aad957e52e455654b58a8a5d94bf8889f11120dc41ef85ab2f6252d491184ed05de509c6a757dd87be16ac84454b5af621514bb297f1113e4f84094943507be16ac36f86e709da0bbc61794b51c095ec62a297652fe2227c444837102ba1da42d097b12fba5f9c91184ed1ab613d42c0847d2fdb135c6ab57e98a220c1caf057e786e205743b483cd07461684bf297dd2f621514bb297f1113e4f8409494350dbe13b444f88892faa356c61d871506b611ec1bb9418afcb10143d587a90a5e1c949c19256afbb1514bb297f1113a49342c4837102ba0f7c27e9341afba4d02bb2c37110b65d94befc4ed16315d961b8885b0b565f7cbb257e3a44238aabefc37109da216cbd88d6909d20d6c6fc933b1c56488444d80e729723472beec1111eb60332becc59d2f1d5f562d0815d09ea5e3c091849b0a2d5ec6a138370a73b0d8ca30437186e257f4bd883710b565f549ce962d07660014bb2c4ed2ec94e76401888909c613b470992a12aae4e746a757d5af6205541b883df0b5627ac1e284ed05de3402099c11b02655ec61b897b0afa3034c66f57b789ae37fabb0c36b2ec15ec61ef85ab2a6b13b41778d8ca96b0ddcbb0437189da0dc2a0cc6332a69367e2d080c70d360a4430884ae9543367c0bf4371a83215140c184d709d25ec456a8da91b2a360c09485892fe2226c44e889f01ce49349f08aa1296a50d439383d106e2302abd8c5452f6211f4bdb81292f4e039c44d97f1244237e4bcc8e2aaf4f05540c293e501965e9abdbcab116324f949c397f0af6305547108b071a12554e1e289eaa96b11f4921979901be366ca5d86e729694f960aa955295432a849f28d2a95432a84a7697a9878a332aa0cc4ed28315e8e0698cc0a83300141d995570dbe4a842a284d709d25ea423e97a315aa34ac094922306b65062bd1c75d0b421ed43c8869d000a0eccaab86df25422a84073889b24425e8cba98c972f32356abd4cb071b2a5d4c6ab57a7a48633d2bd1c1af16155bde23e9799019956e6b7b889aa7eb15fc2bd95b902fd2a860aa94ed2c5a06240698aa0a457179c91593f4af3b1c9c1e887acaf33168421395e102de12a255ac1291569554e0699552af1f048cb6057838b42140c283841d02225dd6bce84a8aecb0f7cbb1c2ef1c255d165ff86371ad1))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c17485c58b8a0782c4fc61b0cca0aa4c4f527fa57a208c93f85c3117163fe29385350a5a567c122845f0ca95e860f696132f4163f61ec8bc4b1f75f7424758f98bfe1a7ac7bc599084e129aa31d1ff23120aa48b252858752632a4a9d4630b5909be9428673263a09ba498c3b3168a320c4988b3912a62ceca2680cd0ff60dac3df840aa89b0edc4b84931876624cc49898f7076a513459d58f799060ecc0669442b1eb0ea463d58f38902038ac78c0b9254e097ac77d24d301d63b63578b52b1d737541648cecb1d30b1468d5877858a61daa37cdc117164dde2478dd4a6335a8c3fd52939fb603ac7a244e789ce330c5af83b71699330e1da83bb169d315694980b898a317ec8a449df99a22d441e18cc292e325c454549758c6e0d8ca37497198aa4c6462c89df18a225d44b881ab034e1fec59b87b318b6315cbc382d1189a159ca138c4aa6331edc628cc5126ce31628fdc3d526ed31464ef81ab13be47ec628833d034e2cda8fdd2ad189e13ac62b49dfa3f6164c2dc91fb0b26277c9b48c5893bf1ecc62d87bb0ff6277c3548c5293bf2a2c1b091fb1142313c62b86350dce163439888e5249a4d8cc07938f0222277c62651fb98a2139462b46218c42567c92c84390aa619628fbc6550ca61c7c98c455d8aba47dc36291fab1cf478c89d81f922c948ce03c8541246658b2c72c079011e3d22c71d2010e5a47e2c70c03d31bf549421054498eba5122c6ec2d5224a092c0319588adff00a40b296feb1b712ec072484b832e03921b4c3691096628ac6cc02d0bda115c2808423155a1902c6bc04104825caac6ac5f7226562e614f86b0ac131d742d18157034e4ff43d985250a5214ac3d3966124b506760b1819d30be047cb70960902fa02b4a09578faf1e23eaaedc2930659554e1e981a502ae536ca89c17b10ef576c372c11f2dc11b860aa95528d5b544c1f6468386aa0eec1f5466b87520edc1f545c986f6072c3c1824a8acf04a42a683610b520ef438a98330c3a499442e886110c615942b3856902a220e437286e101ce210c43b85c903160cb43568683054e19aaa26d4e70b2a1ecc3b187910c0e5a2ca26923aa6a34d44c5c58d38aae16de2cb81a70b6d63461ed98c6b19f069c9fe589582526252c66c5890a8e544cc4e58cb858e0edc1f648d591aa1602c64d7dd00b9631e09b97a6b1871d8c0ae98c32cc963162ab93ad8f7a4eb2644c1571911630e2529822b18304ac1ad8146b17f3b243d08ed28d2f055c3ae85a3270611f429684fb09f212f425f952101ba036c34b8029018612b2c5ec7030bfe1d3ac5dc0bf018a00a2c5cd8170e4e45341a652dba5b622e2c5bc71b0f595c3e12d825d0006002c995c5bf0b8e4cac0e453c1ae1e145c9e084a30aa2321abbcc625258119fe27b84f90aea15dc33f46ef8bf21bba610cc212ef22bb2c5ac60308714b5633192d4b167124422a842090df208c45146ef8a024bbc43786eea4a714ac19b9252a17762c487a8383071a42ea645c827251220ec64557198c065c62c58c383070e42f2c57c66304c14dbe233936ea4a7494c0f8806d0a714a2e94581c887170e2c90c58ad81de3f6ac55c0190022021ac54c6bb2459629e19c961cb14b119c04758a38da20ba2c42c31f310962860fc9218903b2074416989f83be001c12f589d86a63a5aacbc3532b2d501e2a59406aedf01ecbb7589b818e576ac4cc3d30009625e08f80c102fd62560aa93c6b127040c08b58919f5a115c8f9588f888611bac46c025002e032200ac023002a0322c45c2cb059e33aac44c01b0042038a90ac6c10d8e4852c43d53b2651618e31b8c06b04b6094c315885a57a20dc92585c505d1620e1619152b10343543d090d8b0ff055409783c303195b860b796e0b0fb17ac30c84590d8a18fac3dc241010d61e60568270b0ef0b4466556b18ed25ac2a99d6612a6561d60b18769278a531c1d15873ab123d9c09a81a2b0e30694c37c1570b8161b62a683610e65130625e84c1088e037ac35c05b053a077ac31d0912126086484b585f82ae067ac12d825041e082c8755825a1a2084c86454e78eba1654a7358238b461d8c3c855078b4e161ca83477d87ae1df29cdc3bb2735605e39387aeaffb165c0d585b6af4f069c90f575586625d52bb4c45708415d961ca9236aeab088c0f54e97876a3a5a9c3d387302103460688314adef60bc62a53f582720d1a92ac15d017a031c92a53a982aa0ee40c4534d8b42605a9a0c6490c864f227b5c4b109ae13b45834a17878a33b2380c3bf19b912c62d581830b4206b4b7b871b0f7212c43ae8bc50f1e53d4baa83f50cda135c380847d0d6a3dac27484ed12da285c9a64f6b88fa490c4b6934d198f007401180de8e031adc30f87550ab2331a258c5ab030606b4b7b87b90e3604a42a384b108fa1c0492194032eca156406586b512da3dac3d483b3304a062a7b5c5772752037c01194bb08524f22380c1830b5606b4b7b84b10f721c6c23e83df0252151c61b84e909da618c4b69823142e5e9c2c48801100649349f0870107a20fd46a2946b184a14546f793411ed61e9ca0087650ece149c3c187549ed71acc35a93a12ed20332380c1830f721c6c23e896d07be16843d487ad0eca548438080cd0b42031c6cf869b07fe12bc9fa86030e9d1c0638085531ed55bde2d58183035a) (q (ReplayFast.packedGroup 6 0x18404353f3845a4fcaa3cc1032c5d519e025843725324b127acc0431eb1510e022951ea6f71904add8080a46b4464887872d21e5474e224808891bf140401d810311bd20e638a88389d3f1dbcc644d698a7e1b9c74b92632e85359e09594669ac3156438f83752a8105e659e8089007e05e26adc0512be1353ea51857f29953516a5585389a7305541d493c69a570b141f64ccb87524dec1f64c8986aa3a5a641d25b003e00940714c699d8a3b0c18f8e9e97f73b1c3ba8ed0979f017ca40475f8ebe2a425b5c6e7295d2b0e38d94328e0b154c38283792a7d27361b0851d2c8d272e9cc814291ab1c6ca46478d8e0a612a390c59309511a5e38d87b7291910362cd858086d304b41b441818396637206cc3bf2d85021606c8529010a35a40c08b6b319e036438d8d67081a34e46b08ac306c215343908725010a35a43ae87110a52168c4e589cd179e356c910889f11121ccc36f8793244e31a20c0c40d1a722b0c06c871b2eb6359a06cc18116d603646b080851ad2272c4e684e32fce1a5c6a7467d8dfe1e349d998bd2ad61d3a0c0c0851ad219f40c08d5b0eff1d74a0241818cfa03646b081811ace02146b486ff2aa906062068d39010a35a4bee8181277a1dfa33ec0d91ac202146b487b13222359c0428d690cfa356ca5a840d1a721dfe69597d7158519f6bee818118be31a20c0c40d1a72488444f93e102225ffc56140d9958602146b481810dfe359c2d1840d1a720d8406c867d16d6055c9f38e8b0b461d74b0487b319121e4233ec0d9010a35a40c086f70e12168c20689cb0306510c3ae87b327fa1e443d3852507ba057446a966481b302146b481810dfe359c37b87091906168c2068d39139627340d38b6b02521d74b4587b30f220ecc3d3866d2a420f74b5780d926aa062c91a880300e601ec9f08d452ffe15549568111311e5c6cbcd4181810a539c6b44085881a34e48e98085069e2fec3bf840d0cfa359c8e981811a561dbc6b087c32fba52345b5477f8cfa359c042834f0a521c446658d610efe151444f888908621ccca3c8d5aa3d7048c94b4ccb881a34e4042834f23a62fee0d38b6b2d5a2b0a4a9c889086119f6042895306f62fea042cac323a60604695876f081a34e46658d61035a1dfc2a3889f111202146b387c306c2478c6349877234e6404a4682770e2247ac3ba8732810b332c6b0877f113a493456185470b1214546ad8c69010a0444282841d321902164a98bfb18d2072c28a8d5b23a6332c6b0877f113a493420681ad030234ac4e5985306320c446a786df05e619f426d841d1a8a1564327846908da0214c80826325e1332e56191d3081a34e42cb81a716d604a466580d32f2a0efc0c583611002200c4028d67249a4f843f485151ab6150438d840d1a7261dc561895317f6060469583611ace14546ad858d2bba044409f96c1016e03faaeec1450a0e01ec36f92ff1a89474e8e98d61030234ac63484e32fea353a8e9c59723a60604695815d139627349f5817d008e0f64b7051d3830234ac8e997f518d1474e6a795dd081a34e43b78b6b00ba4dac6b34953881a34e463482cb030234ac561835d00f2254c6ad81232cee614c6a791d316d6069caeec4e31ac1254e0c08d2b081a34e44e589cd0b1a15048e98b6b2bba35844a9811130a66442aeec597034e4fac088819d2bba050abc6d3e12f19474e2068d3902525a9c665477fafe2151c5614181881a34e4bd48181081a34e41d4875b23a6069c6b08ac30b12151c2d6889d114a4d8c432877f0f020fac1f686df0d020d3c1ae82bd2fda2fec0e5831902de0a428e9d1d316d54df6094835d2465474e56181550302103469c83a90eb64e5c09496b510024f1c1a7835d10a60af4bf68bfb07220e3c0e5825505c6474c14341818302359c9be936b1ac14df60c08d670a2a356c2c6840d1a720ea429d85ad114a21949be97a9876e332a9bec40d1a7261dc1f641819586103469c83610302356c373980711fa219420697a91a7106062068d3906c21dbc02e8b6b0752272c4e6812303020ecc3548d6126fa6042bd4c66b1995452e0aa89ea881b10341d9991516d62b0c1e68d2b02aa5ca46b0914b0f6a27ac6b4514bae5235842748d4513962734bd48d672fce1bce1bc85590e3654fc3aa87030de64d048a557a9ae523584c8a8b6b158610341d983cd1a5658b42718d4f0962200c9f08129286a2fecbbb8c68881b64545b5990f1a9e16842068d610356558c3dd8d2b2f524412206c40d321e353c2d080051ad264545b58ac30252151c25897f11136227c07393e13232359ca1a8bfb05aa332cb6f8d2b02ba60dc0be5919b22a2dacc8d8ac2881b00146b4991516d62b0c2068d610a8e5fc444d80e73232359cc8dd3591a565b7c6655919800a35a4561840d1ac2151cc8a8b6b2fe2227c9f0990f1a9e12c4094943517f60ddc203440d83561eec206590fb22a643ac8bc5590ea964564e689cb07a6069490f991529565a24634591587a60694c2f81a91ac2036cbf3487790ee0602c89c55928e564462718d4eb21f2dac271990eb1371684c4d590f9ac21f042478d66b21b138cbf38d4f08fa642e2d080c7095153de2cf869d29ed64262d08d5f095d641e182839cae7f1814b9f5905a8265792c81c1bf03760d0abb4c5ef2ed164060b1876907b20e8a174c00b000e) (ReplayFast.packedGroup 6 0x1e465e8f70889b326451c8c9b146e105cb2d8a330dce178c2e8870f0b2e06ac2b189c3025e16a438a802705f6005c2ec801f0f76246cac3835b141a113408880d106ee257c32b808d0c7601fc7db4c99993628dc2b189c313c6326451a87bf0b2a246c1ad812b035200144a183b32c5a06ac401958727c2501c5064c998ac6270c4f19899000a1d743da8943076650140aa94831465158e48d8563146a278c1e7894302aa4a8451c8c9913d5158e1e88562997b07644d54cb98aae5a0a64dcc9b1967521451c4c9b99364d644f14c9b86f2326c4a181a519571ee4652c3d30815326e3e08a3502aa326c4e183c313d6246a64dc7c1146a1ee41bc83d108163dac511c4e3144532661e289aa99231c7c647c1372d050dc61b881a5128531f62ca85b2912f225c4164c6d8bda115c9774c618aae1edc3a64c5b84e63d625efc5a102f92f462aa8d66969703b47884a9f9e863d1c1c38f4a952b028c96995d695272a4c53c807b17bd2a4e03c807d154d267e095835b2bd24f8cafc48af8366186c4574249849255d412944d18c2e1ecc30b84d11263069cad996088f1704ac4cf475f86a60d5454e44d18ebe06ac49884d10f16185a37ec6fd0f1d1e2e3c5808515361fec09785ab06a61ef6bca89708f171fec2d587bd091e1e2c63184eb190231823c5c5ab091e1fec3d98355077a04bc3c582d12f9e60ccb498a95107320e443047bd8f7a52146354a8b87de241e9cc94068f7b16ac3de8353120b5ecc4b847bd920e241454e87bd15160d3c1a8867d01212a2e09797951515267e03d854b06a62676bc6814a9263185c49894b3169124c652e875f09a2185c0d58b3906b6153438a8b470b561fec16887b30eba24c4b5993b28f171c541aa82d127f2498cc19475f8c2e16543d985b88ddb1d743c544d18c2e1ecc3ae945125424f3c26887fb0b5625c416e86ed15365ed45a346ed8f6616ac4b88595058e1bb4a088b3f1526609c63846ed8eba1cac224863523824d54b849229275d13462ca87b30eba5f2cc62899b13321ba49d997ed19761c2495695211932134465546e98dee1d7a371c3631f49185e62d94d91972045463686e30c2e1fec0d583d117a21eec63e83c522091b8ea6c8cb9022a31b45a59647318d185ea6c8cb9192232fcbda8a9e8ac706ac99a41cf87a21c9c1b987b926821ea208ac1cf16962a7c095899f133a185c65c85470dc632fc37485630a2a32cc9109483113605540a8815301ce31f40c593590ff60d4cac1959702960ebc08a936a8dd31b8c65f81cf16960f0c1de8c7d26b21fea371ca9f0c2e32e40e78b4b06b6323c63e815529da0f0cba993cb1006158ca4186df0222222421f8cb3253211ec22c8c9a8c2f073c5a58a9f0256324465f835b191e31f4a7683c310061bb49f0940688f304ac38a847b276a10fa0e7ca9f287a32e42a381cf197e14546599221113e22949f088652f5202441bd847926221b7ca5781110c2e1fec1a98cbc8c2f32e40d295cd194911e6a1e95611971073e54f943d197213a464d81cf19664cec65241cf953e50f465c84e919360d6c38a85470b4a04ac4cf899d09e2161491094891136227c452807300ea01e4421888711124f844328091087a488c23d95e90dbe1ba430b81110a0243a463e81cf0ff60ed419483eb07de0e2416886e308f257ca0e7c1a5039d43a654f889f111211ec319944e839f0ddc0e795cd02ee519c874544f82ae11c41ec85290a5661d40d1543d834e50f265eccbd2736316aa1eca9f192232fc35795e7197932962718ca4a50f165cab14c97879a50f2647cc971696323ca2794d2991f2d2c65c97dd2cee32cc910889b01ce4a1c6478c6c992f2a7c64b8b4aa9a72a7c3578449192e1fec3dd967106ee5dba64bc12906c2325a9b5c05729a5324665e936b034e2d2c54f87c10ff6316c1df84eb0ddb04a4648885d0dda32e4a6cc4ed19791bb6357944f0dda0d4c1b0835d197e02443db990ca89f06ac3fd46ed8dda0fba64bd79518b53246a278c5a874f5ef41eb876902c6508ca6382ed074d323ea5c8c5a8d5f536464b94d915261abc59f81292e4e1fec16884e5191e164c2d5936919320d84b5389708d5f53642d5966b192257743578970acd753642728c8f0b2659ac2dc85b50f4214ac90f55dda9b25c9c3fd84e5191e0b442d584b331e631c44b882dd076e5772c79c59302c64ffc3b483d90a6204d42c098f3033d4bde1dd8970911f4bdc8a446e38dd21b8c447590f8aaa1eecbfe43c986d60f22c86cc6d1ac2326a9f8c54b27e15c561ed9714af8f0554be3987eafdb4ecc38497ecb1bb08ccb00453d8b1a14f2c67d0ab0426423ac64c64f04a162f61ad90e6aed300c4bb4588f803e009c09d9682b10b0f441a553418e3615649a08754b1033e847bb82af1e6114f629e8506aa9f1c6cc5b954f0f5161de9cb94ed1519612eb09862d0aee53d28a8d08f041e42aa8a7c20d211d45160ec914522a20e1c8a757ff82aa1462bf6d4eb0f215f9e1989612af53151ca35c12b28d55d6e0f696130e4a4c12b70c1ed2c2207ac2ec800f02c15b0e1fa8004aa3354641f456ad80f20554689564787b62d2ab17d3e32b2d321e3018c86abe304fc01680808937012c24d88f4abbb620486647dfa57a22dc3ef924b0c820d6c04055bb912a18fa977c03b25dd55ae0819884a96b))) (q (ReplayFast.packedGroup 6 0x4a4919408d811a071e06884d909ae291a046c027022a26ac2f185d106e21c3c0e387bb01191efe51f86e714ad02364d585e30ba21c3c0d58597082e005c00f91072b0e5e0491a910f06ee02347ab8c2108ae18ee3738a2086e3009c0d585df0bb21efc9fd85290f89071eba0802786e226fc48b89a101a2009c0e381830772282420b84190aaa18ec49395ad2d2118ee0aa83b92ff20b4424783a9304e24ac6408918838f009c4df8917022a18ec2aa890d038e22849fe8941129a177c2f185d113562544387869f128a1b9c889490d8c7603440d384d912991f1635b93048c77009c1b8863b1291009e1b889bf122e26840688027082e106406a93a91006039c444885d09b20214523871506aa32242aa8a57124e1ecc3ae854d2d224ecc03986df28a611ba013c371137e245c4d08017004e009400f87c5010a24dc4e481a71142243416889c106c25a6c4e847c586e226fc48b89a1082e1c541aa8943129a291c0d388a1145a2834b2d858f0f8a28fa51ac2d107dd28ce168835507dd274600b8027004a007c49b915513a128364a6915514ad282648b8a090aa228ec4d08923137e0d840688025003e25240d680e101aa4df4819836d12cd28264d08923137e0d840688025003e1c9c6479683129206b407083b901aa40cc19990368f8b1f141a28430937f04544df89cf81a2135c52549c5876a195a4dfc115125226fc3d98115122e294c06892ad099628ba4dfc9a1022a245c06889c5148229642c689bf11e623f40738865272e253c0d381c7313a273a4dfc59714b20ea43ad841708361e0434084a7141124fe3858516922f034426b960d134204545068a1d1432245c4df9155127e288e1689826937f245c50e854d1356288450897870dce601c49f88f9034e50744449743137d283626980d09413133451749f982465b9a4f1c54d06c65ab24e2c5512cb9270e37389fa9357153cb2e49a19406250e26c80d0822b034426b811486fb15641be9540822b045406884d9148d24f61e799148e7343d4c5890de8b4f055419f44778f7262da08ac11508ee1f04267893c88ef0454068894329661f0450385a702aa11dc4898739100260fa39cc75b082e1ce4b2d89fa9287060c08a80d1002e009400f80d501c226843e089130f6e4ab4044894293431f044fb494393e601ec79d4115822a26ac2ab8943134224ac9d6890c934326ac4d0831b0aae1c6cc4749439342250c08a80d1075205541dc97f9124d26ae08a8371124526861b88115099e248a4a1c11512050dc626b80d0838f04dc6414115822a03442d3841708360dc43ad83a9038e0ee49cb8155100227ac9b189430a2a28ec278858d10f61e0423b868128d9250e0688025003e1edc07083a901aa41d20e3c71b022a0dc44a189a1038e25224b7c0eb1f59071e28a836f128a071c36f980712de23f24d0c5472fe222944b7c86512de0edc49a496f87520fb416289349287005c0138025003e04ec65c8943126e63344a4494387520ee40aa942b13d60d4c4e4465782aa520a1b8d485022a2544094936101ce226c28a8a4324424e145274115822a0dc48aa863b13a10e261ed8bc486e303441b88115099e0e041c49221113a4d8cc0386df1286195c31d897892870ea406883712442229443283eb0c76268232bc34f06ba195c31dc3db0c75195e2f1912d0396256231dc025003e04dc5114389804a007c5b589c8822b03441b88353099e0454c6681570752150474b885f10c24d8c9f095970222263c7ad8a2b2b36291a08ac3b506a604ac26780d106e2150427885a722aa055c52794890b0a48849bf80731136227c452884327c2219408a959707de044415e8f5b146211dc1c4832503ae08044b7837b2d09133e2ab87b70b6d0dc631d98d306e2133c8aa8a42899f28ec38d98cd138a323c2ac84cf142118ee1b887b10f6e290c51f8a3b2caa0ea4bf888a510ca632c4d643718aa65972068c3710c7628dc3db85570e36195c4f18cb9024e03444fc84170b6e250cc479361290a200451c93632cb60dbc519944712371b7cc03463b86e2246c06889f9082e0d844d589431412278c8aa81a7147250744e187152cb618ea504c95f06e126ae48d80d113f20d841b88a0914725ad44f1895f8ed2165c0ae866086e328348aa8a0d123603444fc895f146e0d8451a854714725fc4452886506e226ac4f1437192361da41b8859d14664d1ca1389c2935719ac4d54a0d92be28dc51a80d113f2250c5048e9f1471282648d80d113f25944beb89e292bf28d4506895f13c61da438d815d0cc21684a13988f0ab22822506ca3512be278c38d95ef2789257e48d80d113f2009400f895f1286283451c98cd13862dae09b83db1447038c9cf4a0d92be45544a1495f923603444fc8155077227ac6594657a8425234c47463b9466113621886e711ca4d8cc03437182c61982068c0d106e2216c51c4371889a28d464d8a3706e20344b3b80d102ba113451a8c9b146e0dc431d811102f61684511463b993628dc519844d146a158e2a28b6a889b03440f8c1ab250d034664c8a39193628dc2b189c30e2a246c1ad81f112860694c378a3327b603420f8c5631932246c51c89c313c60f0c0aa844d13d628d2068cc991472326c51b8a330dce178c2e8870f0ac6270c01382fb1236005c2ec801f01a20ddc4af81f1010e) (q (ReplayFast.packedGroup 6 0x1149d6ce4501d603dc7348e87015e3ab29d3caa508694dfe40a889510261f740fc84f500964e9c75c8fd7316a3914224802f00b229649bf53a789ea10ec75d804b0c321b1431f863d08921cb4a818ebea6ff171473c4327a6fe07e427a83268b7b07e427a85bd103220349d383278bfa17dc75b8ebb08760c9c72c53a78b7a2064406937fb14200e401a8e7926d739642e2c16f1d0d16f675a832103f213d42e2883710164daca4581e11d7216f4c50803d005e3adc9becfd71c894dae0fc84f500020164c50949d1c8a17f475c8fd71d6d17167598eb5064214bc1a7853103ae0d2c0fc85790aee13e427d83a305f63abc1c182e505ce00242e25355880a3b023b6c03f09ee13ec051876ca66b3ad4986c7a11d814ac61a796c4a48b39ec09f8e46936714942c048efaad61f6a057c84b015e4914477819707f206b42d887a1256112de2ba930c815f4cd41fc8197015e0f740ae81ad109649143cd84b70f42065c25e85751365064624a8f02815f49140cb83f90f361e8499a88ef2d56212c16e82df015e53241b681cb049d02be0349815032202bc25b84bca66b065c1fc859703593ef69918fbd09be5f6a991c4e31bbf13a42768ddea5df074c14752d389ea5baa95ac01f004a037a958d50926ca1214bbd526d8b422a92930c4e509da3772922c19707f206b4477884b07f2065c2cb82dd05be16cc0e5852524c212e43d1926d0b025decc0a815d282e093a25bc52d096e160291ed7b319ed481ebe583dc9973168425649b58036008406f49b39972121406f48ef87f20b7c11c82dd1096065c477816f02e205a44da920707ba491414785ff136615d42bd847d2f964ac495c49b38bfe05a40b881ad24c248f42c089b30f3648e2922c0ad01661302903c9b511de05a40b783f905be08e416e884b032e1da4903828f074a0c1c922847d090663e49e992b18f6606b2922c76902d205c42c0923d8a5a12f2903c197015a037c03583f9109623bc0b889b5097a15d40d68cb980ce01ac9308cb8936b23bc0b4817107f2212c0cb84b90f4616042929245035923be0cb83f911de14940d685750a5a15b44da884a91df065c1fc88ef03593ef670589af89d637724d4c4ed174923be1fc82df04860b7441281972d56212c2cb89b701be019c7de85290aae15544d483dd06924984bb284b90c3e26bc47749a99f7a153c2ab85b1032e5aac2cb89b707f20b7c11c824305ba212c0ae96c113520a0c2bd879129dd3ef60cb96ab0b2e26dc06f806700d632e629c879f0b6526de00c8023004a028c94e49b5a48a12f24d9c5810eba4ae24d7c16b135126b62df8260935313043d185808733199415493752562097a1cbc399072d269e16297be926b114c521490982c6552a2c8c4170836177c2ec85d1136626bc2c889a9225e164c2548909114216e49b489a70ca21ecc3dd89b50c6a1a844d2828321a124264d781a712d916464d792b50b2226d40d389348b2326cc2c889b70d0e17442ef84890d3e4ad44d78017003e1c6c3db8cb9135a269c484808900f63ef24d6c027082e106c012923d2d32064cbbd4591935e52cc4d787b3256a26cc2ec85d1136a16444d68c7d0aaa269c3288635083e481a2c8c9af0b2a1d74330841702d21642903c9af0f66105c90352b5935e26cc2cb94d709ba269a4d7c9af09da26ca49ad8fb1269269695a8a030592269295ac2d1058a26ca377c03b0ddd494e29b925293bf139c4ef52ad87b261d2943c033023148d6c178970997b163465e4a43807a290a919c54d3181237e2fc88dea45317d4c594cc3877a330a904c5f725e9445ea5f96bc9933009464c499584f62652630c71b18c1444e33693b8a1d3091cc5250c18bf24bba4b6c41b12d901763b7805ca0ff15d4a61503984fe59321d8c285076140ce16287fa8d23167c348502d82565bca7fac2d529d13edec8192b49ed719e4bc94f478b464c8a65fc54d300932f629f94249967151cabb4c9b82ce5b3a64cc0232a8525b64b68026991f048cc054c838a8e50e25c7c1232e2d2e36119960a970f05542c483a92af52dae2f880392ba5296609f808094af16842ce92c4948717f4a4d81b09483012c21d84a32bbe547a51fc297013a586a51dc5992f3128e6afe8b1109ca2bea51bc1bd0022009405681609303260451b86bd0d82442251bd0d30d724342508ca1122e20a8c8264a11853e0a7483e4a0d9fea403c15a8fc89413455c8e182b520cd27b64f690af0532427a4f6c29f052643024e8c08503b2311a4e7d1170d7644524dfcbaf17721b9c5db49a1971e2e1c3738b8c92a3173ca3d425d853219941c3825c928b4ffc29b93c4921b24345274943839653ba4a0c6e70e61221e2aa97fc8c771c540958886838f0c0c182851681a318ec5084027804e03440e384d913d924de25480c70d41071e4af81c692530b1408ac3bb274d03a6073889b2ba902363b4841b09ee0574a9b4027822a0234013892901d262644a740e9830604540468a531252009c06885df004a176400f87b50d6e03a44da4929811a04544e780270356023408a80d1002e009400f8929126e228450e81a9129e0224070807b01aa3c9a49bc115011a009c4d58a410356165c52c85df0ba228bc34f87bb14a61a1c20b95872412287248bc3632b2924363738a3a81d303a483f47c5a05a40bc154903886e3) (ReplayFast.packedGroup 6 0x12b4a78405b8a5e14941298eb10542213c75c828b1cf2010418682ff1d5e08c412098d72c3239a474e81fd00b6448c40592bd230e522c75e831b06463ad41f9837f0f421d32118c28b1cf208c40e085c5050d0a2e74382a104a63ac4145824107fe0b7a145c2531d620a841458e690072213c75c823103823ab4143820f007e070c40592bd0b863de474e45c38c3261aa145c2a10462094c75881c10a5a149402f828b0b860a1c01f94812bf653222e1c2531d620a8402f884f0a4a0904c55808f2576038a145c2531d620a8445f8ebf00be00e427a80452a061124c3d884f1d7217c415082531d623ab410781c3102a0a2c44a8e9d231608bc2e150c1808a5b4a45fc039109e3ae42f881c910164af415082531d6222fc75b90c11d3a0a2c12091268517213c75c861903fa0a840228815112a202c95e8231038213d4756986b1cd20a2c21c84490d9638e2145c5d30c121db41455127909e3ae430c81fd224e39a402d986b03be3ab41588eb526063b02893c2a1008a5caa860c2a1008a094c7588f79845e586271cc5f103fa186431f48bf846200e44278eb90be20724409887110164af415082531d6207048608449011e07d4120822f1d5a3a7430c986b1cd2532401f8286909f22fc4278e78917f0a8427a8fd71d6e17f401e82531d62091c04784490392204c438842109264daa427c2310382213c7568287117e309e07a8e68917f0a8401f82531d62091cb95484f84620a8427a8fd71d6e00f42fe81c9102621c408882531d6215e42b6884f02fe017c01f987a909f3adc2ba852d0ada39a425f80ef1cb20a0c75d84a709223de421046c18892023a150c6c106ce3ab4150825325f23ac2150c36705423ab2360ce451d72116475c8e45005e08540e18815112a17c41b38ead0462094c75880f901e6396473482831d761b14c3e863f1d3a184c11492c08b87453475e4549853e503a228c61f184d0b4e301846a846308c416982dc87c30cc4b0342d384620a861298eb107fe3a1a14ec5790ada05fa118cead1d66094c75882311d72083c04883770ff60f8c75a8ec1276a08c475c820f0be23acc1298eb101220ddc3fd81c5102a22543eb88110fde202c41b8ec11c721b0430a91cd0c7a0db415086df061a0c0473c8eaf00720a7408186170752624c08c883d293e5312150ceb31d6215e42bb84f50ada3afc150861707521dd43738ebb18ea0e9417f817f08a6170a150c5491c7213bc27a876f09a22a6c6578085196a04ac91094891136114431d429d8ede1e2445f8eba84633acc76082531d6208c474e81f70122091c1bb8e450ff600bc1f18eb50f423af414f940f103220340e142319d66094c758823101220834722961d06623ad41f1836b0ff5094e14e8e9d07c23ab410582530542204442782d2984f13e427b85ff2a9120d61fe8ec085a73a1c75680f51cd23acc75683e700d218940f781f304660c6c722836501ee04fc9bf8e5885430f84756820b038607148eb85f71d75094e1f08ead04163acc1f3829d1d3a06ec1a781c11d7217c40e2880d106a449c75d82890d8e1fec04882d31d82094c1508e690eda309a150c2a11d0e0ff475a5127a24e3a1a8ebc4f5007a00d475b843b1cb1449e1f08ead09ea449c21d8c26a24f0f847568eb31d720f9c0e084f51d6e449c14380cca24f05bc73c845307c23ab410585f1038a204c438829d1d3a06ec27c84f7239a430475e8ebf0c5655422e1c43b1d6d0f86958930d1d7a3acc2e183e12669170e14e8e9d261a3af49b98e450c5606ec1a784f909ee14b429785250b8619b42f385ff0c0e182475c8ebf0ea63adc237872d08ae36da2e1c29d1d3a3aecc2a8eb9224e1b1414e8e9d261a3af49b98e45005e08440e188150fae17dc8eb85c30d11449e29681c11d661fec147829d1d3a4c3475e93731c8a0844c2a8eb9005e070c40a87d71d7613d429287751d7e1b148eb912709125c6c75b846f08ae36d29d3c66d0d6d4dfe0b78e78a6ab4ac416f530d9d821aac2bb852f0f5e0fec16f829d1d3a08b475c81f50456185435f91d79c8a00bca4e8815112a17c48eb52b1a6aa3a1a613c0fb1cb1231e7568e590b7b03dc722438b88ae309a193c22b2c010a762de84f5053a17f42fb85f11d6e3aec75c843b1fae4eb472c429d8b7a0e2c14e80af1d0d0a76193829d063e3abc27c831b09f60bec7598381102221644638eac871707e4193937f1d6e00f4734838b1d7a4c342de429d853a3aca1b3c0fd1c890a7614e8e8685d31804a56429d85d239641938811109e202c95e85bd03f20d9c1b2816f1cf24ac409f8e450eda39a402d948b03ba3ae414e8ead07f24f6a1b3c32726fe3adc01e85bd03f24eba174c32726fe3adc01e8811109e16f40fc81c1016e4e9c75993d31d7e0ba418d8e87275e13d41b3872d1d723b0406683fd050e4f6e12282de85d33a1c0fc85bd064e204c40592bd106e20449bf8eb7007a3acc27d84f90fca0ba475782fb070221649d783aaa7a707e4193880b257a20dc40987e526fe3adc01e82e91d5e02dc2bc856d060e05fa9d7c3e71d5a3b040578e6907164ed2174c2e9092602e29d3d3ad0b794dfe40a88950b7a07e49bf8e59275e4eb427c84f51fae3ae430c93a7089218fc32086c50e561cb47608ebb1d7e1e24b7a53a78aea13d42b693a6a76b1e8475e53af8b7a)))) (q (q (ReplayFast.packedGroup 6 0xf644844ebd8d7248b275dc5f5006e108244cc6b91131038e05680e29d733ae407a80fd1e4d3ae67a280f320613ade75b8a7f24f62a1a75bceb717de0d6c60e4eb786a649ec5fe4eb58c160a047ac828125464a3411c84709d6717c410a92189d631f8c94492de9d5f1994154825e9d5b02640fd83989d3b1a748604e9b8b3e12b2743d0290d8a40922a9c553087139fe0de97652c7939e62d094869cd316649c14e598b32521a722c3330a7134f630282390ca9324e03392d09917181411c8652984f13b45f34885aa52221429d854116252c3e30c92da85a70b4c32c4aada17643721c6d1ef071a474252cc0d313c50e361c6918891df1ae43c048df83ca0d2a463c155247d230e164905e917f13b4042484fa9fe4592426c2870c2d20d61dc980090370b445a347db8bee4a2c34547c786321e24bd7474d8702499a396c5772f911a3e73f8f0d0a023c0a320c3610ebe2a322e1c1bd09f213dc2e145c58eea3c22118c57509ea15b411845c38ce650ea111c2232fcd16f633686070f121a820c8c493032112be19d949887c717ec0e4438b844a582a1b3d4790f2a096a1b2c827107651e218ed32b19160982150c7751ca1094e14c91ce83c3010c11d8086817f2ab431f405b80b617141c5405b87163acc0f08ead00b63a6c2bc857709ea39e405f825307ce0ea475882fd06160e9475f87751d760a1421d8c750a023ada129c31d00b63a6cbcf80bf063a016c74d838b00923acc0f08ead037213dc27d83b11d761dd43fd8ebf06160c1415080bb0052018c1b340bf863a0e2c75981e11d5a016c74d81b90aee15b41b283e31d620f9c3fd81cb03a612bc3c98791060a0a842de8eb9043202fc1298e4508b2304205fc05b1d3601240dc84f709ea13ec296852500c600a404580bf2e3611a22dec81b0c4a19fa257c1e11d5a016c74d81b9183e085c2e143e39cf20d9402d8e9b05fa3abc2bb830b1d7e15b43c986170716016c2578e9a86cb39e41c5805b1d3613d421d8eb706ca0bf41858eaf11be3afa1b2c38b00b63a6c1d8831d1d660784756852f0a623ac41f38365060a3abc2de82251d3a0d2418f83e31a7916f673c8365063a3acc0f08ead1d620f9c722813f15ce0f8e3c48ec086cb3acc0f08ead1d620f9c1c584f508763adc18e8e791d7e19042808ade863b39e402d8e9b071613d41ef85bd1d620c741828ebf07c619041b28eb70a021a3c1428a968d1f39e402d8e9b063a0c1475f83df0b7a3ac41f1864106ca3adc280857709ea15b43c98b0e86cb016c74d83051d7e0e2c75981e11d5a13e427a84fb29e210ec2448ebb0be61b2434788c11186213442c83ad07020bec18d83650432085c9be8eb88c833ac40f08ead00b63a6c0dc838b027e170e722876d184d0f8e75f83df07163acc02d8e9b09ea1dd475d8285019a3a1a18eceb31cf20f7c2de8eb11d5e0f8c18e83830f8e20f22dec38b00b63a6c2bb856d05fa0c2c1bb8eaf1d7e0ec43c98eb30716016c74d83b11d761dd430b84af89ea237c75b80c729e10e2e1c5805b1d3612bc0218e5903c23ab4b9580ed1cd10e2e257838b00b63a6c2bc856d03960ddc112823f02fe3ae474e8eb100b63a6c29785310a4a0c3c1818ebf0ea63abc1a4872d063e31aa257c1e1118d0f8e74388351d690e2e0f08ead1d66016c74d838b001e074402181cd01221fec722821b04020f9c1f18eb91d3a3ac475a83312c450e2e0f08ead1d66396402d8e9b053a0c0c1848eb107ce1fec0e582a12c3216f2150ceb11d5e0784756852f0a623a741a4828b83fe0c7c5f742538a5a149423841e180b63a6c0f081cb26a9078602d8e9b0af215b4145830f03c258cc0bf41e184a6391402d8e9b05160c3c73c802d03ea088411a82391d3a3ac475c80590c320a8475b845714b21f6c95e81e1063e0c1475742a180b2016c74d830f1cf200b427a92a308920c1452c88ef1d5d0a2e129805b1d3613d429685251d7e0a2c15081f5044208d411c8e9d1d623ae42f6872d071611c4951438b9d721864722805900b63a6c75b84570c8222c495e81e1063e0c0c75742a180b63a6c0268ebf1c8a14b42978525251a0c240ea8eb71d62181475c875308de1cb410e838a8517016c74d85790ada0a2c758823505423ae4b1a817e854339e402d8e9b05163ac411a928d1d6e14041298e4509ea14b4292863308ae11bc649428b84a6391473c802d00b63a6c27a813f051607d411082391d3a3ae402c86190bda1cb4c6c8eb7254611249bd428b84a6391409f805b1d3613d49468eb70a022a04102821d1d3a54bc75c425384a6016c74d828b03721db414e428b80b63a6c129805f046e50ba129c28b1d62016c74d82370aee14bc2b6852504a60c3c75f84af1eb258ac2e5860b1d721d4c75987931d761cb43ba82a1189112be02d8e9b04a60c3c75f828b008606e42bc85770aea13dc27a84fb0ada09fc14080b51d661e4c75d80290eea018c1188e9d1d763964758805b1d3615d429785310ada3adc257849706060d24757831f1aa5094e02d8e9b0af215b41298e7905163ac402d8e9b046e13d429785251eb258ac94685cb0c1e3ae475b8ebf0ea614043968c3d0543081cb058e9c8517016c74d823706163afc1848e7905163d64946860b05fa3adc75d8eb31d5e1dd446f428b80b63a6c18485790ada094e13f817e8463) (q (ReplayFast.packedGroup 6 0x2be44748e0902521edca108d89136b0b4469c496195f20d4c097896092cb13b47024961af2a33f24aac3612f6633f2474d3cf19fa362470282c7304e631470348d3a762610a404c59327051dfe7d6913b042a47e23bbc57307491b6620c841b097a009a2f4c2f325b1173eac981d4881b13d420645bbacea43621a0c34106761b749c6456b8162066a24fc71f06950eb6298852f068d0d662e594a686470f3487a83cd064642541d6835921fe216c24f91030eea072c30b449f879a0c8c84a83ad06ee439c20382d5044208dc18790a91e9a421409f8c97060a2a3418f90de86470f3419190f48793014c2034323879a0d6487f85f7075a07d419143ad879a0d6487f885b26b20eb484a849f219a0f242b590f5080e1eec1a785bb21fa1b1c6238c3f188a1dd4c088545113e2224399871511d202122ddc3cd075a425424f90cd079243d41ac90ff07be0e042dd86030c0243ec88181b10eea4c1a1e4c1f7041e08341e4449f879a0eb484a856b0802439c24f85bd80a6024224fc21303f208441e4d0fd215258047a643ad879a0d6487f83df07020eb487a83c904e609fc85e99071fc6026488198af0eea4aa21e4c2db075b0f3420383cd21ea0d6487f83df07020eb41859102875b1dd41d6885710760c2417e908528f2437a1acc3cd07920d6484a827b050a64121acc3c90ad60f349ac849f21fa17fc1ac840706ee16ee9ac83cd0ca62374392950e86b30d64200931321ce07e4854449f879a0f2487a849f0802433410785f106470f7c1c08322893f439c203821306b10f261e68e8f10b61da435284890b7642541e486732b22059c35093b91fc6127c2f490fd006a43ec96f845329350f261e685bb212a216c88286a5091242f42e7866d222616f435090fd0c1243ec1e490a903fa24d21e4c3cd21fa1da41e497a12b1207d40318a4308ae3d322e7c3cd220a1eec3b497bd22025bdc15482af21523d9c81b45bb879a44143dd885b0ed2182c4ca86a1217a19b4bde91012dee0aa414c90a9219a0884bd0456b879a441220ac6050ca5096638d991684af095cc6790a484af095c87581f9212d095e0fe82072125014e16a85bb00a61dfc20583cd12aa3a5487990f91d320f441e982bd2e62258c5fc896112ca259c5f28b2f181252e40698155100a202481d88d301ca58444da84b321660c7c0ed90e305f6173c2eb85dd0d9e1d9436c86d730f23afc3d39119218a310c35587710eea1ddc12b825909ca1b342b584150bda22aa4aacc3f2b5e2ab4542477f8b76014c20583cd07a20f4c1d982d50b5613b45f380851662302c0aa948318761dfc99f91cd18890fee2718c3086474b940e241a184ea504a029c2d50f76014c54184ed1509014e16a85bb06b230e41fd89550342014c45f87b506b64394876952b224d014e16a85bb0f761ed41ac8c3907f625540d08c270f72258c61f896718862fe4b7087150256579c1ad90a51846439c87290ed06460a941e086870eea436c85c8c09185a531481490f105ea09cc13a826327da56dc03981110e1e52ac214805292ab30e41ac87b50f760fec2dd82d5205e309c81a8955150540d681a8a8914b629ecadc9810a06b255c2768c3509d211f46238085184a4d1cc7b8c3aa05f0fec16a85bb0f761ed41ac8c39205e605c2bf8c392fe6422a817d0b70e4e640c0f682f1205e0d2c09c8c27217640d48e6cc3f150a311c6058b31270e5b7a85dc0e5256a457c06f952101464bba81ad03501a640dc1e291cca05f453431581ef003248dc61390bb18162cc4069902ea177473481780d3206b13b4597502fa06e40d41c2902e83db07b41a150b7a5ce5ef417681ed8c5607b261cc7b905aa1eec61c41a18e4e04dc1a58d4f229a06821acc5bb050242dc18c827705061a043dc87b50f760fec16a90bb2d1a0d6461ccc4109da31121acc3590222310c3ad9121024630e21acc1110246449cc08856311360d645f180e7283a4f94596512789da311a85dc111217664146078c090ac6048c603495592aa62f45fc50bbb20a303285bc27705061eec1fd82d5216e0c1c0bb50b7873a1ce48e68c0a984f309c5f2508b8f760b54617c3df21160bbc617508b92ae2f662728c2c955b5dbc6124959862224e40bd801b2a3525564aa8be492af13b42718c2e83db07b40f7872727e91ce639c90bb155a0e1485b4955965e0f1c5fc492f85fe05da2ddc36b07e6100416a91050b7629e453d83c1078e29f4aa68a5a8b7710041f9910521f20b541b5912706f20f7c2dd8bd9125e2c7c1e18bdb2dca584c859832321c60bfc17e908b213a00e497281c2925f25542c895528b7724bc4ac89572aa62c841e28bed2cde14a42dd91cf89da2fe2497c3c1078e473c4968b33125e2c8caf396e52cde2c9cb0985290a661c9485982a50562431481d8679015a495c5e9977b05a64d928e7c1a92a9a47362768c08a24f02145f3910507820f1c605954d1661448e17a86dca1bb1a7425550298e2a5cb2453d479114e0caa7bcc75d0f621e425b0c2c507765a7a4efd3e1205a09b6088923284d71aec36190d282cf09b44c6826b02ce1602273c4e713be2d841e083c716e12d86c1c8b608ebf3adc93d8f788c8319043af8c6a9ef30d741a88ac49e8f14bca994f27acc2068a784c1550772239c1f54ec182ae52aca708f469d7f5abc3b093b29213) (ReplayFast.packedGroup 6 0x47ca3aacafb135e1f547068cef0eaa3532677c3d11a4a47ba61cc4d91bf91f565158a290e36073c1be8d4d185a0f0c1678c308eab0f0c1ad8c38883f29a4536841f14cd1c0637396b8831343e49ce81890e021d545de8ba514e22df43ea89b5876e2d623ead36717760d841f5885f26c65b5c3fa86df2c922ec23aac4e516ea1d541db8b548eab29a49ce85970eaa2e9c27594111af91d568f782d1235e0f749ce85570e360b7c1ba8d610eaa4ed41228fac8e0326d424787010faa36a40aa93bb1a391f563ea8ab5877234d23eac7d526ce369a3ead663025250ac9cb8d39069e20049b196d7260e1b7c2ab94468e0326d438097eb23de1f5416891af015e5f4483a47d582aa0b449dd8ab5278d1c0634391fd0faa33bc1dc870099df163c3438cef15ae04a4168940b27aa4f1a677d65711e623f407388652c5a604a4dac9b51b1a384cb5b8d00936b61044da8b011b220b44c4a49b5a3de26d416891af015e41d40698cd4936b05544da93bb155126d609489b48313062450bcb8b09ca2e120c4d39d27a6123c0c493671ba906260c48cef07661a1c8fe8ddb142e35e26edc5570e363e54b6c41898b2e50440c484eb1b71062634391fd031235e43eac71b0aae376a0c4c1552b3623cc073962d0faa06229e9cdc1273a165ca0884eb1b594ed65c8807b14d14ece0d590f88cf702cc33d53afa3c644ecc73821126e63eb29d6cbb50d0e2e8a9c3d3870c2d4e760d690f8a71b2bec537848f16254e1e65a8687193d4e06b0f8b84a6fb35cc6bc86e71af530e661c937ca6ff2f941648c3e987330e41fb96eea6fb43948f183fd23b54dee71782c91a2d30e661c91eea6f30eec59b5035a6aa0edc69448dfa06a0212394c72911bd4dae38a812b26d53a3e70582c719fd1a0e2a6836107be04ac34183bb10ba21849318e951086277c36f811106523a3c1bf536b87760ca2427d1ff109e41d29b2c71506aa1cda9aac3b5077633629a8c2d1058a315a552c0111549211e4188846a66b0f748f7532b858a2f9a1afc71506aa4992166c2cd06bd2f56bf783f0954b1204552490b86b25c8c35b435f86be2f5448547338e2a0d545ea8732a61b0afcc454d7d9afa600c5c8526387d6498cc364b8787722e1a983d0fd31d54c0e30d98b89d7b17ac75e475f87be1d7a4dbc011136d4be63939884896b1afc25a52538a62494a891c20930f93ace0178eb29d77125c75d476b8ed6448a914c03124514bbe03497549933006464c44798a9a11e22b3d7870acd06061bb81808c43172c310419da71606727fac3771fe919f61bd867c8de71ee4379463b8a9a18ea25ac2af0969226630a8898a5275f3c68e4b4bab0a4a4c0788b4aa1170b448454a3b81da3cea092c12514754b968db80ed20ed0da61b4838ea5bf37ecaf08e14a5b34e0ca4b52d187724f1a95dc45d01154ac609c81e30691491e39f9246a5530b441628d10a51701e41ae814aa4f750b49ca523f810a34540ec8c3ea45b152c74a51d7876a3a52351c6950d453d7e7af8312a39b099414451678af2068a893c1d922b9446615a8bc69ebf3d7c18851138c061952880c69b22cd43fe1dd82bf307543f616898e887cb47bc1f291e2a1f70b1462c50f5826e0f6c39394c105fe0d32556c3db1559439ea4690e7217543a62c99486955b04dc5569422a1cf1c9492b50e3848608b4a6050df8e4e0f6c3d64e078ece61e23d6c7ad1c0e1eba85ed3050d262f4a85dc3d9247542a685090d104123d122b5d23722be15aa2eec5d70bb942569e494f4a1170b145ac5035876a40d2842d52101c940d61dd8cdaa05f0444bf25029a8a215fca5145dd8bba1ada7b3c3bb1a293d1e1db8d149d33565c9cc939a9d2b0d4c9bc95969d1f072cb4a4841858a15341b083bb02561c543c583ef16c2499442e8861108622249f0832d2d1e565ca3581db0bda51e4add88409c130d549cd4e078eba1f0a128c24d2c4e0942391c637286a1484b4743478e460d1a3e3c7c70511381688a82831fd9380e80880f51fa9176e2ed85e10d6d376e7ca955e9b7b618c6cd4d89a7c251aa6a5c57b0afa0e82695d3e12df133f61ff91e2986330c48d783f923dd30c61fe8c30993b0edc6954c978ae215ec2544c4781ee432261cc40321e930c620291a89857167c34e9750984f179c34d96dc818b0314a184ba1811e3e92556c2ed0ed24d424b2d4350a424e724b0c71b0f5d255608893f091d30ddc81646f192c225543dd8dbd11d22e843788e09184e25924aacaad12aa36f44748ba10de2382457c89659b120ea44b24af9a7fe14dca464aad91d2069c5d04a278ed22ab2512c597034e16e24aac8e903522e82474caf9193a255461588e91b7a06ac3dd977692ab38144748dbd0f82381c0d5807912aa0d8c31b97fd1eae43cc874910e92ab23a43dd8dbc8de32be45138a2512aa06a437892a110b62e847038d4b1b125d4c36f94e692ab36f44aa960917412ab60b183d9151752347a3923a92cb25545d08cfd058a2ab46c483b712ca380c2cb81a715f250746a5835302562a2ca6b8dda955b25545d08c27155a380a613c3d90ed2055c2cb81a72f4e2514c2f85312cc12ab65568e0915f2151cbf888a510ca34ac1dd9380955b25545d0960912c3259470149559c0a23a42768e0291d338144748e0712aa2be2474c7b712c2352ca108d890772))) (q (ReplayFast.packedGroup 6 0x2be41488ca095f303bc83a822b2e55221e0fe8e392b9e63523eac7d5045246ba3eac8870da61f548fe89af8c1623861408f588fab221c3418449203a125475d8871118a17d43ea98a9013202548ff918920ea09cca634887a03a20f480e8683110e47f43e0913b0bfa112424987d491ab41d497d930e8fab00dc3ea4887a27617f401b84492a4a3aea075c0eb104a41d2427c22525f920f607d91ae8fb3198c8c447d598aa1082341c6d3203a06243418dde8f83026404a8d7d23111b4e21a8fac8d07125424991fd288647ca14ccfad22761dfc0fd85ff27e645920f3c449048a08ac8fc91650d8a38e20c4c7d503ce0a640c4443581f2407214cc29905b646bc9d99318853310d48d78299011e3eb4341821b0402085c8fc916523c619641b796308d071a0c14c808f1f5a2a4c87c82c90356306a341c683058a0b445f3468387be4c3221ac59705be1f0444381ab00a6023c32c95e504fe1dfa1f5c0fd1f5908a607d901c83cf1f540f38229035649ba114c7d504520a662cb941084530624a1081e7235e1f5481a822926ce0a645a882c917150a667ca82c919d908a60f391af03121f5481a859721f2497c3b4822907664d9c87e836107d621740738299086a61148454299a35e057477e87cf23120a644b844358b2e057411483b324be07d41c081cb312e1f6489d843523e617f40d8803d11c2202c8c48837072a03b48e8901d02de4234188883d02060d3c1bd812b05d60fac87e88390da61a0a0f3c1890faa4ecca1081e6897708dc11c84ba83cf1f542cb941124fa0b740c487d503ce165c0ae8efd0ed243e42c084850452213c0579075001e0b7481a81f503961f6489d843523e64e044d7916530aa018c8fc98913039079e2cb94110b2e079c114d4330a5216ca0f3d0f9015e41d493e85971dfa057481a87690b02120c1ef82dd11aa007c00e800f03ea072c3ec913b086a47cc0d8881310e226bc8b2985500c6079c8fc8fad2ed208a49d08c608453018c1ef985523f262441148b63091e351a4d7c817135d08a61ef98550452018c8fc91e331220d4c513d30714cd26be8c482751c3523562cb815d1dfa1da42c08485109f057433096bb312e00a4179811b074a09d494e47d5831250840c4884f11aa26bc4d391af1dfe1f5457c8a27320205cc13b901d23fa3a3c24a8e0a935f3bfc4d78dd09dff069457c4d7da26a41d269cc03f02fd30c667f848f1a2d2e2605790f8909f213c0c44ac3af8237441678c18909f213c56191af134e37441648ce89587213c56190f9015e30c483a4ac3a3de2e24a109797158635f25c4cb5717120eeca108b68986330c40698c399a2a139467f4c31a1f2213c3ea8bb517123bfc8fe9823275a2ee2427cc31235e213c9ac8d38986330e43ea82d5263a110461896ab2e564dea618d0f907f20ffc8f182bd18621f5416a907528421da4bd0916505620c84664537b82ba59bcb7287690a5241fc969967e8fab3bf4a0a87d4a63b4c740478fad1a4b01e46925377832e43e299ac55927554c760478a8309163eb225dd89123f106260c484bb206b069c87c44d589aa379426e8dfc897730e425d8188935f13946df44bba63a12ec6e88e0b1b4234544d383b7235e47bc16f83db010a40d48f184df135d40d61a98b10935f07d41218241046a08a48fc8fad227645942f891492b9e38e225dc157263a3bf499a871b21f240d409b83db2e2a068c25d853909ca15644d750359dfa13946df8cff135e40d42ac91ef032a51ca99ad31d1d1e0f6c8f784e51b7e362c1db8cfe9d1f28e42728dbf1c1a3a3c6a68cff235e1c5434182dc987330e470584cd1c3130e62728c38a63b069487c5307a9222bca483c12b06a6241c1f552d195ae123c5664ddbaa3a31026e9cd4d091e358a6becdbf091e374a692c07b1845122e03e8aee83130624a42848a942f0554968448b8312122c9ce8a171afa376c87c8d25260e369c0aa93bb1a354c1ec0198fb1b19349687c82d1235e16543ae87911a4a0b7477f93149bb70624245939d142e43e47ca8d2519da376c98a4f95a6ee3702676cce3091e33b26edc0d305923e526bed39d142e376c87c8d251afa497c98a80d31f2b46bc05790749bb72b742478ae4942f376c50b90f90b2a1d743c894e70c0e3bf46928d35262a5f2c8c494eb1f2a2d645dd908b06c246bc8f180af066241d415391649f2b43e42ca875d0f223bfe16891af015e0a0c77dd0751c3703bc80e4ddb94d213945384d7d9552123c5594d61a6e6459269ccd39091e4dea69cce0b059233fa427cbb505922d5a245d3b309150a6614982970532213a69ac67301664c74138448b831234d4a4295570dbe4a842458d8b15f63834ba98d4c8917123c525848b196d34d6aab85a32ea2181c36f92a10eba001477e8a6f1292251c5b48b57168a42f47b591891a6a52145db4d3582560ecc1ad92230e2a478c47183f31086576c8d74d2589ce4cd2245c75d0b461e443498607091e38bc52490bd0996386c35a96ae831343e42458189035633be5da88f389ca2e8a245c189091643e23eac6a5270e47f2245c1ab091638c4246c4e51c1d122e77d8eff0916382c6d0858f02aa1d6c68a93e510024d8c43d848d0f01122e245875589ca362a245cefb0eaa123c2c786872b3647f447980e7281a122c9f28d1689171c6caaf86090916) (q (ReplayFast.packedGroup 6 0x202c95e9375230e0acc83a8b8923dd02a60758000800717dc8ff800100064624054916528c601640fd861b111e077a054c02f0bee209446a40038bee0034244800322ca07ec8a488150fae62a2001c0a7000209d4006822d012209a4b18821123c60cc41979254800346bc13791f9019202a400183eb001a08a48d786cb0912128c1d891f303ea08942f7845322ca079c30c91890c7e2d4445888b3257a21ac0ef8001084109be19b80c9a27646bc06491f9041e000c006848904f9032689d91af001a0fac00180a90192462411491af04de45940fb8489094600fc8f981b11486202c224927f299241d2064c003019246ba137c61f17190326ac88228815346bc8ff86c300060fac00680a9066e47e406491890cca08a425183b123e607d411284530bde1b4c8b240c9a3fe02a419b80030c160fac02181b9235e1b0c36c800d1dfa09ec4ca81d50b3e19f411d8cbb23c60324c718787061e09bcbcd849d072d0cde00183eb235e58ac14282288153000c8d7800d091244ec05491f9041e09f607d901d03c3128c49a91f2815344ec8d787d5235e47fc00183eb001a1224054916503ee03ec80e84a32b2247cc8c48a4308920782054c3eb04665de2001d1af045247f405491f90bd646bc363800307d60034244827d109e4594101861901ea0f9483a918904f2531a13ed1fd23fe197c05491af23f21b1c1f58003001a12243ea8ebd117a224c13e916504064c0c269889884fb010c112972a83cf09e499b40a98152000c1f5823f0c0a010c0068efd09563f5c23286550cb21884885878c81530fac00180a92c55000e8d78229227646bc00191f9041e47f436485f7001a12240f391650c3209f407a91ff20ea0cdc8c483e58cc60a4cabe881c866f031ca6341e7a27646bc00191f9041e47f41f5800d190a018c0f383370512024411780f5019220f483a43378c5619e499b9653284207ca0f3c3eb00c646bc8fc820f0d9217dc006848923fe62a444c861511821124229808b251222d48f9822f2c6e18f48f1803931c653cc8464003a35e08a48fe91af0d92003489d85f70912079c8b281f704fa47fc07a9075066e462433182930d1622f446088232512586c0019636866f02a4a63427d83ee17dcc54829f117a230495e928922d60004b1b41e7b1ba0faa0c4d2430d6d03268d783e508121fea054c0c7001900563b782391a7a322c0ea928d08921cac37f804d23e64804377908c801b0624341800d1dfa079c1418015007e0324054815b2e26168ca5e41e7802a079c14291af007e09f20f3c015235e00fc0f3827d8192028c3ea41e7802a44ec8d7827d017646240f391f90d96083c353866d0fb2112419b91f3082e10ec304889522ca06ec031862b276e179c37a869e912b083c14988878be2186471c88b111664af440681df0002486241ed3772ef91f66107944323e6114c19b46a7a3f217c48d7820f23fe4c8c224918b116222cc411880d04a6000c90c41e784fa462401f8efd132647cc0f391ff2646117c23387d903ea082cb3391e30e7a1a9a3ecd3230892264c19b91f283cf00fc77e81e70892117c233833703ea082c0fb91e322ca629c353d4b50a710cde2718a4283cf00fc0f081f503ee022c031916483c3566440592bd1046627c987916520ea08ccb3d401583c20fac1418efd311a0054991846d009618245208a5711ea110c33787610d4d07861f582831dfa5c4c99285a3256e05ac87c4057866247ba006c6830312003401f805703c208dc13f98ab019107868fe913b03c2079c8fc81fd2cd245920f3d13b0bee264c8f9803d09224c8c22498de83c347f499189570bee079c459880d0389015e341800d23fa06248d78057066e07d43ec91f9040608648b291e300c607823ecc6c9007e264cb1591f304f217d424891890cc61a2c45e8823147e0ce6b959074866f47f48d786c9007e5c0c8c486632646112419b91f90bd61b4c4ab822522c90cde11f895680af46bc00686831dfa44ec02b81f50416083c0fb91e323f24594031961d314e0cdc9b7967880af47f48d7800d0d060624364805709c6328202bd1fd227646bc991844900ae47cc4ab8083082e00fc14480bb037a00a492883390fab03d483a433980ae47cc4c991f91dfa138c44c90f923fe05bc0b9915f2cc25df41cd815e80af1244521400d8d063eb419c804907d609fc81c91f90faa07d4104821d2c664a340ea916523c648048f985cb253e0bf4184841100624b048c491d1211a41d40da809d020631b402b800c8fab47f481c91f904fe0124b8e80c92312028c33190750122088458791648da70a4c30c863f112a20721f5c3eb235d0ce67d681890d060ce407e91ae867347f489d8fad1dfa1b4c8f9804b0faa07d43bf81fb0422321c230845b22ca478cb3f862524a64b8c19c862c8fab012c2fb8fad2ce620543eb84e309da5c743ec868a8da744ec2fb8fad005e54949144683a03a1f548f986830c121b4c44388e110792d4614b829320ea4594112914c910f44ec3ea91f30da6264c8fc901d0d0601140c4883d0be2407401a87c1110e1f8c9449219042607f48f1916500c661ea443c4e301711a0e3ea91f30d06112480e91fd0da601144c9849523f21b142f5888729e220f43088c5b2312048c57cc0990cc6423434580332535221e8fc91fd0d8a407489d888722ca) (ReplayFast.packedGroup 6 0x4622045c007001a000400191fd005647e402b85eb091202a47d69373046e010c8b2861909561b143088c5b2312198c96d868b20ea230402f88b50116112431f40a9801a000400191fd005647e402b8434800f00ac8fc8003000244ec003877f03fa3582003c00d0002000c8fe802b23f2015c80e8035091263544058813257a1f9405c8007012a41d407c8fad21f24dcc02f8c85015e4594c3d91ef29160c848f140578bd612240539189036a198c02b913b04fe06cc0fa9633251a48048f98411038a3eb49b991650c3202a20e2c1f5251a47cc104821d2ed245948f1886904460c2417e8837211a47441c694788367015c89d827f03663eb411b82da8367015c89d827f091206cc8b29123038a22cc8f1886b046a5da494691f2838b016430c912308b222c445b92bd0fba492caf8831f211a0c0c8e841b3844245340f34057814e4624331848900ae3eb49b9916503fa029c8c486630bd61b1434588c12512071202bc5eb09123acc40a87d70d8a1a2a015d1fd00060004006861f00ae45940d9901d03ba0ab469e827d0002000c0fa860504de462404c86630c3e34f42248c8b001a122477e802b040a4a3c8f187e30fc21cf494888231d7622e4c57961b23e641d41c082a524b247bc1bc836f03320f72156c1dd03ea0004001805722ca06cc156828f05b50ab602b916503ba44ec0fd8fad001a000400181b3203a00d49d781f50c3e122492b82ad20ea490c04a86550172180c3f1822923e50ab692b847d00be02b416f80df095a0ffca6d41dd801a0004001805722ca06cc80e861f03ba44ec69e80f904fb3eb423284aa84df09cc33c85ce83bb0034000800300ae45940d9901d0c3e47f424498d510261f940ef918924ae396425580f91fae3eb20d9c61f23fa40e489d80a72312198c0d981f503f63eb45e790751172209c11481dd23e508a601e826e836740e489d80a7231217dc30f81b320ea49fc405967303623eb48f9824503bb119488941b3814e462481c913b0192478c0d98fad048a2f3a0d9d14910164af405f40c984860b7c1ff85bc817f016487c80af23de0a9419081dc814f19e407140578006187c000800d1dfa08b4b0981ef003201bc03691f70c0a508491b82db018e0a3a001c001001a47fc0018057135e3eb405391f90192459410484350c2a3eb424484a323e6624435f85ef017e5da2064c0010006015c4d78fad04420ec421a40a78002000c02b89af1f5a182c14091ff001a122481c8239203a075494687c1005601348f9908d082206cc8c481b50cca03248b294630c360164114881926ea08148f1830b05fa48048e885f9014d08a60da841110d61f2496681032b864802064c057000240e480e8825019106ce02b8003000240e480e9135019105362f88489094647cc01e97d480af44ec001800d091208a48fc85f1029a462402b916503fa06cc80e81e183be569c89941b38912078202bc00304d23eb48ff86650366000400684890456024410991e32cd240743e081df0fc2208c987825f20ea0ab402b961084d300342448eb310261f9443881df2ed209a20a6d13b045206cc0a6800284d347cc251901c829b44ec8fc800d091256440a6901d012600d475880b8845344ec0d9800300020034114826903ea0b6a134d18923fe0244122822d1f5a4594a318ead26ea407440c84a3101a06c48f942298002000c89d81b3001a3bf43399135277241d41148327048a0244c7382691c3509be944969684d34c8417083ff318508a67d68001000644d40f3c0f320e906ce00191ff00020034244828304ee40748c487c10cca077c3f187e12512208c12f930f28c60ab483a91ef104a47e42f8913303ea084c97991e28153081c8f1830905fa02a484640eb8b424e0a001d1ff23fa197c000800d0912000c8fc86150d723af445e88c11046224c94880eb03663eb40f3916504524624a31930f1d5e1ac483a80990966017caeb901c845308dc62d82730c1e1844048920123e6081c96691e3061242320f3c043046e4a7c8c4930f067106ce07591ff001a122475e88c50fca230494888b52ed247cc0d9912322c906ce000800d0912088494f928d231209fc80e8099005602e2075d1ff001a122475e88c50fca230494488bd10464af4000913b1d663eb40759189261e41d40ef901d036645940fe989e83bf00d494741b38456017caeb94032cf503ae00684891d7a2304944913b1d663eb445a88bd257a1ae4075916503fa38e48c381b1089241d48f9805f299903ae89d8eb31f5a0004115933101c64b8480e40e384ea32a2001d1fd23fe00040068489000640e43028239203a038c7d68c5b23120264b0091651d5e20ac3f280b9006e47cc232808e81c7000481c901d23fe0034244802b01c608e4302865f253e09cc8b281d501224a340d9861b009a08148f9908d23c610442fa830b05fa4804054d1d1014f4b343688890800747f48ff8001001a122489d80031f5a029c80e80350152038e8c4809901721f84411930f2c3641d441294628153003400091ff23fa000c7d680a7203a02a4064c0ef20e902a6122805f01c6500c642808a814f091489d85f70912029c8c480a90bee59ec224846523e662a401e886d084102a683a930f250262a2053cefd04ea029c2d0839e800744ec2fb91ff0006407406480a922c9032600081fb2292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34f62a394b9246251aa161cbbb16da0b0c5ad4025804a00640088021199934ee9ac8b3317d234ec5fe420f988238bc5db8d63114e345a106c215041e08347a74d3780f232a24d7c9af08060ffc8e048a7878e07644538d36935f26bc887495b94e2297c4ad8a5a9a770f1c1914d37878e0764c414c37986e5fd267ec4e31c2933b62768cba99cf3d2c7aa87751ea133369c596fe9953151c09487fd2ba932962a38129309e5752649c6f9258525162539591095117362e685d51289322e2768e12862b0dac18a4c8789c6363a591cb7d16fe25945914c85977a2dbc5df945b166931b69f28ccc95730c6455c8288928329ec56386371281318602180410631316eb91965298ab0b3c1648bdc988f06fc0dc8312971b0f0489349ed93da4efa5c4c1bf0ba606e42f2870f0625175e2eb835922592d460598580961f3d5c86c80f71fd92be627a8e6895c30c5cbe1831495430db4394434785e20d1a453c40122d11f3641d87cd114d290656b8d2d2f5230324a2d3c9302e19e4336828885870b0ca2a4819928a2064c804887913e22241ad941908f517aeb0a85ea84df07f4137402b840200aa427c1fd110d1f9e1ad87e689ab0d7442744c789aa131a30ac4fb0c2928ee1128166942f19e473f4959a7d6256241cc12b10710d061a096308ed71dac3c1875281ff04fc07f49af880243424cad61103d625be09a941e926b57a4b1d843e91f707bc1a148f59b122182325c37b0e06192a1b4c2cb06d12386381873f2a9d235628090ce919706f4a9684729173162445c48c587ae42da45dc5a125b122e6bc795d890432084476487b89e2163443d48b7843207fc85548b59a0a5b7c6c841b78b3206da459cad527ca2ac2458c1a7205122b60ec9156913307b4bce48978592339a001c02d0005225651d8f2491274b445314891ad6e2a9a1a2c6e70b1a10c41a295d8911f4904b55926c90e70194920473d8b1a1cf2436d681230203820a4d32f02911e1e3c38b1a8f931f2458c45bdacb65334030806524b905e60ab85bd003e05e22dec15702f216f4007801d00be0752226c54d06c21fd422688fb0a425512166c6e7059921ae571835b0109213e45683571a751c0638086a6907b391c07c8e5a842b3d148688215212120ce8668fe301ee3d3240ecf49188e3f7a40cd4c72b9120366b3886119111f9e38a94768fbf4ce49a1963e8fbb50a4b3647d9ad6e2aca3eac84119b51f26538805d162d1f0619a8e448f1b2ef42478e128f0f2c042478a748eff04a450b473d8b1e1bc237ac0f501f63c3a369c0f91f911ade4568eb68d63165c0d397a70a5616d2353c58d2f590ad615782b51ec51a0e03c807d15e519f607980f91fa518fe07c80f31f8d18f613d928c821f02ec928816f021d079e27c876503ce1ea2263d11f1be2382c2638e188c2b168c0ac85808bd72b841ad8d3683cf1e8c0f344d59bb213522e7c5cf01f617aa2f7c5a12ee9173e2e78fcc8bd703bc82f45cf81ea401a2dec0192acd15262d1964e8977168455044b58b46089e1138176829b053476340a981523e1407c9006896706940bb44878d3242f221ac4e31825089e0bf8157035901be113860500db58c431295d100de01b21f5c89709690f963ae95bc80571af4015439f80c249a21cdd4b52b3d0e5e2b892c8867315c4a6743378ae65412036c06d23ed0c9e315961303de0064a10923686434d4caf242e18b425fd4b4392368567069465242ad9a8a4c2a155c4eb24c10a9615591f108b23ea214cc2a505310aae22984551f550a961559049054a4152155c2b10556451a14cd07322c20a9c8c2427d8e3e15dc043808f0ab249e2137c6190be218f4ae79132815303f4054426984d20b04c454269a656306a111c60511b9088664c985304e1079e1cb8f6a83bb1454a7841d5a956496a0d1d4ab034507160b98487000d06ce1cd86db05f5062603d8df082cf010cb0c40e191ee0d22045c0e101164b1a0a6c0fb1cc102fe0568c92815303ec78e408b80ce0382018c823313d00ae2a4829f1065005614f916a801b112421b400782e605ac2c04003827e624a000c0010006001c336802b135e0a043058fad0d4200548fc800d03ea08240ea9165001e4b5a006c001000e00ac4d78fad001a00c421a40158c3e0052018c9af1f5a12242519039076247cc8fc8221046a12ec2f780312ed245948f1886910e221cc02c86190fbd00ae0018001000e00342448efd227600ac0fa93af01523eb49b9916503fa47e42ff98ff274a599c224846708ca1cf48f98539011600f42fe8421231221cc3f380bf03be407205fc03f296902a689d866d00e607ec3bf829922ca187c4128188805744ec003800300020034244802b1f5a022c8c480a9203a00d40ef87e3251248640d885f123e647e41228465274902a689d84a323e617f401e828305b609148fc97370299022e0038001226a564477d40578cda09dc45d876902cd00ae89d8001000e0034039805722ca00ac8c48435005e1224251828323e617f422a842110d24af4079907521f20b7405f8cfc8057001c00091352b2200aa02bd13b0006001c000800d0c564e9c23e913d03de07cc116942123f2232c1349188805740744b79074800f000c000800d091247f401591f90bd6015c80e8007011602a47d6937322ca081c8f184ab0d8a184462d830915f2) (q (ReplayFast.packedGroup 6 0xbbc520437186ee0dc453783f589da29c21b8c1490246002451c924f18be47541fa83ff2fba2c445698a8309160b3c1e18f8682930524200837700120d3c5628d5d1a5a2ff45b6960306e110061a7800906ee254c0a48403083e2ccc5dd8a7300f20b3cc8791d50cb2196c7dc84011f15107e0a4837700120d3c20f8c45162e369c5188e28883f0d3c004837712a6052420181ab2b4a107c2b98c0d187a53b42a088030f764f84ad79847029515ce0048149069e0ddc4a98403083e165c0d5807929ae1eec3fc441f86ee2b5c1e1990f150e0b3c8ea86830cb218e45794403962638946208da314622eda0a4c95306ee00241a78149010a100c5b78a6116422d7c5b3878d0eb618dc373858d28361cc408888e518be4d8cbe98b6488070524042895306ee123c20f840302221cf45ff8d652e8a354c16785728f0f19644d7473d891e02141bb834f0e7a506c6ac8bf7059e18dc2b9c9af035624ba201c48f080635946a981ab18bd100e247808506ee1cf462f81ab08060ffc5fc85731ab11cf60948bf30de2162e3739546883f02141bb834f158e2afc67e8abd1282317c472811131dd05264a98377069e259c3c3841f025615343c6873d0222162c6428b3500f205222c5c715069e162cac58baf176222842758b948f1b0ddc0d5840307fe2ed45978bb90ae62eba39ec37718be26a42c5c377069e1cf45d88bb516622e94373858b321e2e6239ec73d0f1a1394378478d8eb61c541a786e7086223949b1877b0d0e5c9c5d1441f8f0e1c541a78a6f14ea33f45368cbd2b56044462f87bb2b5e107a3c3c96706ee0d3c0aa83c30f0e15343c680c70b4a50fc62f45a58786100c1fa83ff29da407c2d2880327c203dc21f478d891e1c5437887ed0f1a25d461947ed8dce5d4a3c3c48f12ce0f0c1a78cfd195204443f695ab0f0e2c5443a8b188fdb0ddc5858b0915021bc416786371142475432c8c210fd933f61bb81ab08060ffc5848b1115062c542b9c2cf0ae532a624789670e2a0d3c62f87870de2545421849678e2a00241a7896716f62df45c08b790356562c0888c5f191713945ba49678e2a0ddc004834f091e259c5208c8b1952562c0888c5f03565bc4ab24ca9981e25d46d44c8b980e25d46cd4a41980a25d46c6496780120d3c56c8ad115a62b34ad581ab0222317a4a9c37700120d3c4a98e2d0b5622142d6889b113e039c9f08a4118622b146ae8bfd12ce2db2618d4ed166651ac539495386ee00241a785ab110a254a518c3c306e1254e4a988be92cf04a4a9349538e2a254c51889672fba5fc444f888908621cdc5d88637165928c64ca8a7513532cd4ba68bbc932b05541e184ed290638aa4b3c96709da2ec49a38a7092cf231c4b384ed1615259e2d595ab0222317c51c495391e25fc444f8889086236f439b492f91421962478c4ed1b51229e27189a8903f207c5b483c51991207e1e196fa8ff347547ab46398c721fb67d883f31f151eaeb0791d88ee3207c3fc45a5abc646da2b9c1f50dce18dc8e5947d238114cebd493e33021141e9f197f0842b15f42b984a9050a129a106c215041a3cfc10d90968013216c00444f385820b3c68a41f1a102080c843400983e200221b9c687110500b65e9943280130de401683cf07960ddc4ca81a527da0024c38832b2d1217442f189671392248c5258591121a1c3c0ec94b500f23dc2107c5410a0d00b61e6837906d600b42d0800906ee11e401685a10ae200241bb97a1041e33bc2478dd319fe229c705402d879a0dac016800906ee0d3c1bc8373165e2f946208bf902521c541e394b91006211419482e329f90dce2798403005a0574c4b8379271600241bb834f0ed253f4b3787ab004a1984bd085e905fe0c0429485370a5e14cc38880291eb647acb30888500e201cc1b98bb717722da4ab28bae86e704a40a587f31086374c53b8c30805b0024016837314de2c4c2478afb2fea100ca10402d80120ddc01684f3a7d60bfca7e402d87fe2a0c5578a6f005a2b0223ccddb165d104e2718e128343138c518400983420022195c1a52d124fb429a85310a564fbc1e5938b033a351405d84b2834306949f685350a560f2cae4938b31360ddc3b494fd004a5a2449794ab179e105c235932280130dac004415389c6322a004c00902ba53f417f8f5b26b20f7c67e9089191500261bc8008805b07641e382c101a6454cb089060801300b400440e3834205da016c3ff07e605743b494fd074624bc13280e2801335f40048377005a2c8461b84e317e505462b4815302a25354353402d805a0fd4201815d069e53f4a19830105fe14a43888f5b23d60cac1fdc4e31aa10caec0897dd113e254c5b3402d8b120d3cb3b802d1a6e2db2016c5893022227c44493e100f250d4654852108622d9a004c3771afa05741c0834f1a76100c004802d166612c41fd402d9afa151c01697f08203138c681402d913e4f84bd440098256151c2d283df0e2a5f749a398111136227c421888927c2488c39b95e9029604440168f5b00020eac3b8885710aa20ec3f687cd28f20464478832b09e600240808b2903b618ec23c9507082534ee1bb834f1c3634ec2c483cd0ed25e8469b82c29c3759dcbfa934709c61bc26efd3471bb313b45d84d898b1234da0d0c1a127d535f60ae94fd05fe3d6c51c4ab3a9722aca6b0c2ef15f9) (ReplayFast.packedGroup 6 0x449432d432389da2ef20c0c35b0202167400483df2fba048cb3b968918be2564a4a81cb0dbe0ffcba9878c82a70fd408097dd0246317cafe4101820200240a98a4b1ac62c4c0c081a507a64f4419584070a5614c46d18d1705aa014c316887483032c4c4428bb71c6638942c68d6300122e2468b83c7297220044018853249a4f84a358c4105aa072c7af82e3064606046d185d707265b2412a9621128506065258769079a5cec17a81811c5e0994275955d1be50c8e0e582d51ac6345ca5c880110a6034c1e38e3300120c8cbbb84071c5e368c2eb87a105920e4cb6490d520620aa496e90a082a704040048b8902a60694c4d83d327a25a24c2f84072b8214ac2988535026a0b54316808712e657d4b3f84c682a704040048b8902a6112c6b28d5907fa2da2397c1cb2b1e1a0493997ae87fb123c6a680c7025216343738cc901a61cbc694875b27ca278c40083fd17f11cbe4e494fd0ed20f34c2982f506060214088954710fe2fe403d82d50302256c6a1444b82a60404004844b177214cc68c444b8202054c397812b0012112c40f89df1006062a397c35b0e2a04ac00489bf17ae5314088807300f223c4597418bac5a100c0c5444b80122e24a7e83cd2e760bd4132844b129226fc5da94c52bce5d340398b97165e5574892444b891e112c088985319fe14ce1e389412971112e1ad87152b165c1491941538202221458a938d02a62c221fed36311fe563a0a9cac114de054c37384f1018e04bc24785a90e2a163455780d329722004401924d111221e4c0785030e5e51c4088863308962a0cbc58c99224a060452181cb2ef60ff48214153afea317c5578ad30222034cc07935730fd04060048101034a055c1e993d1033e5a24203806705aa014c043853300f213b47a483571279040644281531c5a16b444d80e7020235ac68f8bbe8203054c08084ed1775040608088be87f712c41fd47ed98da34b2080c153110a38b42d6889b01ce1fb444f93e1118e0404bd494b90962221cc3048f192864492443c0090ed20f34b9d8be904ca06044a198f902de563a080d861064630dc1e381008fdb2acc5624153910a00240a997dd0fda2dbc53a8bb302560d6c910948900f22cd416a88868fdb054cbee88852fe2227c44493e10fda22fc9a3847b2e0e10fa3f6c153110a5fc444f88892fba00245308a6d0ac61b9c088947114b6072cbd7958f018e138c534415380121fb4bef8153177a2dbc5ae974d06b60b2402990c882a722fc4ca88f12fea054a3f6c88500121624bf8889b113e039c9f089751306377c5b38b4d010a25942b186e70592014c590811121ae1fb40e5817712ce316a4c1d3e1001204a44c1943500a6101c3f683b3308a58b4bd1498380120d6c4ef8d8907660f224bad7f11136039c1fa88bf2dc65fd451c496f89da38a24b3c2852f5d19ee33d827092b7191caae9101239925166a589450739254e18c8c61167a53244b7494193be200a461cda119b2100c461492fa7ca2aba443c715113e4d74443487586ae2e3238ec71d0ab2614240fc81f16f6207c66c83c71a511fe67c184051f491fb6004974a880733640698b7a87e742cc84e81f921e5081e1e687690049052610390a080130024c4c81488603161c2c286f085870bbc5d24009829252140a496c32ee605242d195572d864f9c0a78377000a0ecc95082c300122da45608bf90d06358a004c2c30292555c38588850fda5b0c2d187b525420ddcbad83012d0e0024ba8869304e21b7c00283f3069e100c3fc8b2f16ae13cc8a247f98e2a5444a7642c382924a8445f81492aae1c2c2d196c327ce053c3da837728924a84bad800507e630ac3fc887505862cca43ac95b10ea2cc4a2b8b5890eb1384ba68b288ff300141d98c2b09c6520c37847ed82925b0c615800907be5dcc3f687558eaa36823f6d535190d1e362718c048f0f138c6c8473d95b236946978d3d19bd1a0e09494352462061a31cc48f271a296467f45a595ae5f7453144139b46104c5bd414986f20522246c7b929b50fde69b8b7c829305240d4814907ee626c24685739c5e138c708448d82920694b44837730e20f4cc4d81a530be5cac0d2921f0a6a14acb3f82aa87ef05240d483f70292626c1ef97630292626c1fb84ed09190fde0a481a902920ddcc4d8c2f029206a42b98149313661c41ef83f7127a0bbc37880792ac90fde0a4989b034a5a241fb84ed09ca28a4515955287ef07d4c3881a507ee617c90f82ab2e5614ac8fa4573829214cec4d8a3882930dac0a445079772123c7074413891e362a1b8c5890a0e2c8a0a4c3710292104c45f95391ac5104e0a4953906e2104c5dd841f89da2eda209c00906e21004ad28149069e104c7198dab279653b4088880327c2501c27192de882700241b88401069e104c0aa94ed06ee200c9f088c7188251ac28d92ed1a2d104ec308da288032c5c2768b1286e30524a9c8371010a10042768b6888030ddc1b88085029222fc6e98bf9249e18dc167878686e30524a9c83710802104c5da83772e9a2cba209c37708020dc409581490012104c61f95731b41104e09187150012104c063924f18be19644c185a52e2226ba209c97508f110061b8814908020ddc2768bbd0a662cc2200c00907be0ddcbee834f0246317c4ab83ff87fe104c38a897487ff1c542c488c728c2))) (q (ReplayFast.packedGroup 6 0x151403e97f1113a4934bee85890e56001c1e780090b4a2de41b886e7041e072cac781112f5d01fe281877b02221074340981a80fb0f7c03f80e300fa5d8a080c2ef1c1501f6071807f000e0f3c1ef83d100fa0bbc7058ba50b1235841b18d3681c701fc00383cf01c65fd40638e31177a34746d4975f27ca1bec71540e3818e05dc08897f30afe5fd403f800700120f3c39383d1080e01f43d782d503da0b841838303051e1a0407181011a2a36845da8a591621040608084e915e104061b1810081c70f4428880e306c65b44080c5892d1a0fda071cad52e7a2c2a03fc007079e040403f84ed0a0d01fe08080e30e56001c00483d1080e01f416a86370cb2023c0a983631f3a01fc93040e38202001c00483cf0e4e0f44c81840700fa0b540a980e3022206042ce85512d0e59749a541818a9a1cac2768181118a104a0c0c72b0eb618e44df8baf06e62e8a071c009000e0f44203815300fa640c3938101079e05dc07180c1017609fc14181810b3a4cf40bd84172f1106061b186370e5613b42098639174653bc34391e682a728e4080c153000e00241e8840700fa0b54080836331c904060c080c702ee0444bf9857f0af25fd42d0800700121c9c1e8840700fa1ebc15e82d50c6e1aac0f68f6b06060a3c34086cd11a2245c06381770222002400383d1080e0af4bf9857f0e4e1ebc355807d0c6e0b54bfa81ed060615e42d08f6b051e1a0436688cf249a603c091810082a7054c063817702225fcc2bf85792fea168400380090e4e0f44203807d0f5e0af416a86370d5607b47b58303051e1a0436688d1122e06062768b1482a7031c0bb81112fe615fc2bc97f50b42001c00483cf0e4e0f44203807d0f5e0af416a86370d5607b47b58303060e0a3c28886810d9a233c46b924d265a603c08084ed06c601e4bae8bae820313b45844007ae52001a074c159127101f600483c8800f0404074800700fa350c275808480fb27244e386f3010a13646aa400782024d6400487b9056603a440f851500fa2ee458a8e27025e15040c5880327c251ac621800705aa072c6fa824902a501f69ac80090f720acc28a871b00fa2ebc5ab8947129229bc2c6812b031a2e5c03d8181165e014c16a81cb0c96092449c811102e205bc08f887f050e3fd436f80b30c8a44b40f39094831b25244a38b570f721c6c2ac837d0de6612c59780e517560d5c0ec80d7208d01f69ac80090f720acc40f8515025e01f40c5880327c221140c68053000e096416a81cb049224e408893f11bda15041fa4259984613ac61f40078f72014c00482b30e3615641be871d04b2623c3a88649187e258c5f282c927421bcc9a088e1212a034c07283f924ae19b433b8e6b000e0a320c6c35728d6146c2a08a771a1d06060fa835700fe07640478f691192584cb08988080fb04bc2d4935900121ee4159881f0a2a2b4c5578b090eb6055406984f10b1a0634be3880108ea49349ac87b90a2a2c24557800905660604577959d05e601f454182d5039609247af89392ff60bec0b881692e7101f60fa807c85e7014cbbb807d80fa07640478f3b2c223dca0c0caaf124624843dc871b0ab20df4379984b15060394c2b40e981d222fa0a9c955127103a6179810126b21ee428a8009056603a453a8bb30a8e04ac910889f27c25ea40298b3507260fd2074c10126b200243dc82b30a2a0bcc38d818106560f0402984b102a60c0407494ec878307d41ab807917410cae1be89950e7a303a179c10105e604ac2a393590f720024159871b2fe2227c9f097a900a60cac1c983c107eb002416a81cb049224e4088816f028a568c03981128493006c009808904910f062748b2687271ee438d855906fa0964c478751163e24b459888e10de60b241fc80e5165641aa195c5472fe2227c9f097a900a6226c07388c7297212c466a8bdb06fa136c66942f38f72145400482b303020bcc2748a6685e7297c3dc871b06fa0bcc0ec8a5a85e7240c48087b90ab21bccc2580e514d641420c0d35903020f0c32b84d7123e247458186f309d22bb20c0c4ed15a9054e5c084b10f0d014e0048053081d044ebe6889501e203dc7ea4101820261c408981010b3a00240a98d631c662c4c5db82f31b4653b43ad880110064d8c9f0812303023834a4a858f0dbe1dec3438e2e8303048c6b18f5b2bc205646f989390a96072ca358c4082a7044cc2c81130656151c08082f32fe2226c073815305e6048c2ce84f50726151cbf8889f27c222749b1889b01ce162400496c50782253c5bf8c310eb60b540e589391572006c0108013016609c40c094f88783151cbf8889b01ce231cc34984487270bcc1c98b5b07822dfa1c9c8c72c090cae089840085e7048c00496c50b3a13d40ae94fd0ed20f34b9d9853312e0bd4179866104ca5254b588ccd0e1a25acb6641538fda2db2089c10130e204040a9811316d22b04004848f1a9a031c09197d91eb657840ac8d43127201ec0e5947f17f1044e0a9810102262ed409184eb172e578447941138202054c0898009091e048c2998393065633621c9d85319fd0cae1e194ed205a200a089c00914de4e3406381232fb23d6caf08ad302b22bbca7689391006072c44481131505054e0a988be83034a743b3800682a704040a98181064615142ce97f1113e22249f08d6708f610fc2a8863300e6) (q (ReplayFast.packedGroup 6 0x123c2a7965d12f625fc4be8a8f18e604a41b08c7909d60b4463885672b6e608462e42f3951e0b56b5b897085670acc65682d52e521fea16ac2b3195a13442cb8a9705aa31d41d482f31686069c0ab86af02f650742a5811123ae3192179c2b3195a134416a8c7507522a5c954877e85ab0acc6568a9705862d0c09482d52f2a314a16ac2b3195a2a5c4c48987069e0d841a98cb10efa3192161c1a707b22062159c4ed195d0aaea428616839f1b2c0e7427d818e60b212cc59b0e0d092626c84d31b69081e0de958c83cf079c8de86bb237d079e36286bf2385073e36186c92419071e07a80fb1f9506ae23f84ac831b432410d8f48831715bc6af41018d460a42003c765178500160029485000d031603c86e2800b001c950800480a713cc9bf4009882e129a002c009000a0694029408d839617a44a98c6101063332002c005018a001c5b48c2b114d00260d58052800b014c0d58053000e00141fc8c2b0f6a626406281010012229c5db4009801202341ad91a705922d5c2718b54820357f49c640c5820203140298007185606ac6e94101818a040402981ab000e30ac70684e51c5d04060628053000e00240028c2b07f25db442d8183271a555cb548412818b014cbee80c507f62b12062c0532fba001c004885b000a30ac1d99117190e195c4b7408d87be30ac1614053800e1ed49508009081e0b54bad80530b465d4414083f280fb331c95a9084800f002403e971f000d01f60468007079e0314677810100f9031603e808d000e0f3c08084ed129a031203ec07d000e0f3c0468bbb000e01f41e7808d083d0316004800707a2640c0e79322811b0234062807d1c66001c0c58df509d638c20c5ca4d149e073a0c0c59d018205bca9141538182542a062c153018a4d640c0808d000e0f3c00483d10f72640c5e096170ae215fcc4b827d031630e406983c520ee3ecc95a81cf1a49062e4f48da1039e0aaa0a9c0c502031684003800907a21ee423b8bc12c2e07b42bf8100818b023403e8d17030203146d196df10020f140aa875b01a616a471782c909d637cc0a984e51c19054e00383d1249a01f45258a49079e1684063818b191a3894442858d10f611d40c680e5280612a4bc186b30d6a107436f96d502a5063683b840520c1062e00383d1079e0024b4490372d0e23dcc0a92f8830302340c09359000e00241e887b932062f04b0b892315a62abc9a08a83011e0f142458fb28303023403e8b12811b062c0c0808d000e00241e893590f724cfc20584b10602575444d80e709c622d20c5c07d011a61620c0c08d2fbd054e0048319062a074c98f408d8b12001c00483d1011a4d643dc8477178210242b8857f05aa226408095fd2baa226c07384ed09c63634b6f8d008203625c28a87b90012031c7ad83072a7e1d3c2ac98b5274a12aa046c007011a01f42c495d5284e226c07384ed1b4e5b7c68d408db09201f60468101000e38c41e883cf0a0e031c03e8bb90012509c6d2815305aa072cac797491099054e58a8c43059e0d8c03c89e309b21fe40658e1d2486023a080c07d011a001c1e797dd0645038e1b1851d28690236046872b000e0f3c00483df0e4e0f44c8180e302024e340c089491746163c343942708261d6c0c597610dbe5b6c3bd88f9111254f40a98b2e8317252400483d132061cac4df8baf0ef6448447c8111111254f459782d52c2e072c2e687c72f5e2f320c0c007079e01f4395808d01c64e341ef810100120f44c81872731f604a4515813303025d8436f96db0df21c34aa3847905aa072cac785cd018202ec7db41818012001c03e808d07a2038c1e783df02021cac9c698fb284e104c515812932061bc4373954708f20b540e585cd19fe594c16483c52e1a46d20a9c2d503961734b2940e3811a01f4bee8007079e229a062d427000d023603e800701c6023427a83d10e4e031c2d080090266048c64c978b036e4ccc3d78bc3080a3dac143828d018a072c34a81ed1f6e105c0e340e3800e038c063807d0e560f3c0048885284e054c5da8b7b14de26fc5d7875b00fe2394a9e872f165d054e003807d01c6509c3958885018e054c0c5812903ce06340c041e7800e0f4439380c70012563c95981cb0d365ebc08f8b3d1fea194416a86252afd06363ad8129031a5b7c68a8d0f0b162f920c5caef09d62c420c0cda11b32162c6044153800e01f407181530252509c395888507a2031c1e783df03160b5420293330eb25e2c0c681110302366460483632835062e094872b110a031c0c5875b030220040c6807f0396388c68795a32e8d06060aa8129030a4e4c0c0418d9002200c03f8d2a831736842018cd91b320b2437395471812072cad1903d1186556c7e441818b4e5b7c6834153a84e1cac44280c715a62c243ad807f100224ba03fc6e70b1a1684926936300fd038e2a2807d2fe222749b197dd0b12001c1e7815301c602340c0875b0246023400483d132061c9c06385a1193205fcbc5857d02b24ccc3d78405246e367c143828d0d021a543bd86df2786356c28b852b2e5e105c97c929d1f6e44f49e6418196e613ac5be408d89ea0f44004815d29fa1da4103973b30a65ef40468265024222ec2e5975682a73234071c007284e001c1e7807d018e5f74071875b1bb21514bf8889d26c649342c485a10dce01fe03f980e81c7) (ReplayFast.packedGroup 6 0xb6c179c04b033a1fec11a87b70586134454e8b4919760b44094837d18f61ef43fd94270c810b0e2cb84d10586055c0d3941d0d5e05ec320811105e631ec63598f5076a48b454e42f389a20c54c0795ab1102317416ac8f90fe908d60258597046a0b540ab81a70b6e1abcad7817d02f614ac023819b29925dc216ac235033a1fec025859709a20b541798b49062a1b9c1b0832b1672488c475932d087e01eca088b3e8657134418a86e728422cec1d4875b0fea1c048f1920111fa0db418588650122603489d42d585e606743fd82d50c82241411a42f3a6ce012a16ac04b28420b54179936718f50bce11a819d05b71fec16cd7b512e10b560ce87fb00960b542684235833a1fec02584d1046a297416c942705e50b66025819d0ff608d452e9367033a1fec546832b153908d62cb84d1058622c40d38a8f151a57fc9b482b3153a19046b4419dae52012e11a82d90ff6067463b83b518ce2a6416d82d90ff606740258c76846b0b6c16c87fb033a31dc65a8a99046a319c025c04b06c20f0211ac2d90ff60b441b583ed10c24f8454c8235012251acba6854107e508d616c87fb05a22a643c58c9506d60fb442f936306ee185c3ae823486ef0b643fd835305a2067463b9657193e0ddc65b837b0fe246721bbc7f526760aca11ac2d90ff60b4454c878b192a04ac1a9836b07da21849f0885d1086168ca4294bf196e0acc44287330e2a48cc4ef86df06520444280879305c612d418b843b046a46aa1b5c2d90ff60b4416d819d18ee0ea430b85a3290a1d7465b8a9906c213ac1f783f9192a21744308c67297e210c44493e107ee1c54911923313be04ac15986df022214041948793096a0b8c1c3843b26420c5c11a917685b70b643fd83f516890b6616c81a5168a0f7c0668515024632dc2478c9f2bc232542758cb485b32a6416d82d9196d067654c819d079a0dac5a281a510310dae9ac8cb707be0dac06682d886d74d6465b848f193e16841e6876902ba262c4c784f515f2326c65384d3192a4cecaf093e918cd06763fd83f5033a2d1216cc2d9168a06741e79871313231dc63382b30c2e0d6c38a86e70b1a1d6cad5843102222394ae69363270e1dea16cc3df091e327c2d082d918ee0ddc633813307a20dac3938cb5074e0444091811f05660e4c95086168727123c64f81291316263c373941b2a8e0e4c0488bdf256649421d3c5a102f605dc64c857f0792605c941968c86ef05542a6835b078653b428c868310060444474809085b3509cb3b885b27d6319c159861702221a120cec19d074e319a0cec377196e521428a898f05b21fec066837907960674c2f84b32b9a537c01f938710910b6665a835305b2325416892f70f150b662ac83df02ba0f643b4973b0e364ab49cf82d10a6225c43e782dd0776168416c919e86ef509c63383fb0c2e0ddc159859d2fb20f64c1b43fb87b2263c1fe87fb0ec6509c633871506b604ac0ae83fb07410ff61e581a5033a57121bbc12b0e2a0d6c39584fd0ede1b9ca0d9565197a0444039807900f610740488c9507fa1fec06683cb06ee4fb49f590f12b8e49c49a943fd92120fee1718b6112e10f0665b83c10712185a1e0ccb723f60f3c4b890330ff631dc1d483b707b61fc48d4404b87f20fec30b8cb70eb60ea402582b30d4e0f0447e404b87f632dc1ef804a87f70fe430b83a907be0dbc16e97b923390fe61c483f5168a513465a85a3026e055c1ef83db0eba437c16e82d1317e1604793847d09b2329a1faca9907ea509c63b83f90c2e5214bdd8cb687f32a641fa942718ee5ee41be43f59532319c1a983f90c2e0fd4bd243f998ce0ef454c8353290a32dc1fc97b907dd0fe61de885d01ce61dcbe7883887ef0f7c048837f2896277c43043f59532509c633818307be185c1fa83f718ce1454159854101220ef465a88f528950b669c386a505b10fd65a287fb07ea0fde65b81ad00b90fd63fd8a9906a60dec1fa87f1035a43221fad7b90ff50fce1598515196d0df61d4877e85b70de43dc83df196a1c6c28a80cd081e0b6c275837d19290b6665a837906f60dbc3fd80912d42319c16c8ecd12e218b445643c982660d3c3fd872707a22a641e48cb7091e0e4c0618c9e87931fec28a87b922350e4e1a7898b131e123c1b18c9f012202f4b7e43738b120ea478442d786f61daa0dbc4d10a9a0c54373835e809704dc3fd81570b3a13d4091813302fe0dcc36f89f925324a5cb9284170936012c29483a70eba001c1ed87670c2e4e7c4db94c929be00a40db80691f6e0d341b682fd01220b5c1658b1d2ada0ea41db8a931f090dce09187fb072627e494c972502ae04cc20b81230b3a05fc02583a709ea126c09b875d07b6185c9cf83732bea32542698ca68727048c2ce8133026e1fec3858617074e0dcc63b898b15320d8439383db273e26dc1c98c95079223b41e0c86507810f261b0851d280e4f8443083c18cd625c21c9c42d25e24b8a1b9c12302ae16740bf81370b12604444e889f26c622249f0938f151e0f6c9cf986d0e220d8428e813701c60244a03836d29a231c4bf48bcb15290c5615983730d5e069c18a8b4706e60e4c2728b4087272cfc213965a86e713ac18a8b4706e3069c3544315862a54e43fd432baf9e25c218ac3150b560c8e4b897cf2f6a509c546431589a216ac16a84d10b56)))) (q (q (ReplayFast.packedGroup 6 0x281c1478a0513f61b9c14689f70bc6174438785df0d3e1f0c9ef8a02834316440d085df051e069416c87c30ba20a3434f83150556178c387841706460bcc516920b0922485a191c5452fe2229443292851c1213844f094211381068618a828d05b20682155c315051e0a342718a2e851b177c2e882d905560a3218ac31506460a36146804a86470b642e883150bbe0aae15586a0862b28ac1478a4b05b2243452781a50bc6174438785df148e1a7c3e193de85e70b6414787bf14a50b760ab899685b7055c0d394dc85b345544b642c387661ea439384e680fb009c2f184190ba2500403e9240851f0b0c1478927099e13b449142c3851e0694489892705a2012c481948512560b0c27289188587031c0db8923170e30dc488428fa70a0a3a159c4531f610a3e025828f148e138c1558a2c851f13b415981a513fe0b442e885df0096106c27b828f13920b0c4f4815d0a921a7c3b485a10cc10b0e09583530bbe1744b4989490556455434f428f834a27fc168828f009632440d68949058627a41be9485149d0b0e20d85df09ee17442a497f50d3d0ace025828d09ca28aa146c0c705190aae20b841b32150a3e2ac828f148e13a450c429787523272147c55909d613b450a428d8b42613211ac28d009506de20b841b0e4106be4d281a5800a012a098c28f0095033614b961b0f2a628a048c3b51465012e048804b09da2a6a048c0cd284e0242066c0cd0096024409887fb079e0b0a066c0cd0096151c04881310ff64a8430b97f11136039c9f29234833b1d743d886fc82630334098804b033a452cbeb8617290a33b20cec0cd02620f7c0258547033a06940db88a510ca06bc8198b36836f012c2a392212fe213a41598617297e2cfa0d7c3ef07da0d841d482ab169106960488727019a04c41ef8157026e0f6c9cf94e52a2e069430b85a30eba532c16e81af26a245d476483870cea59848cc86910c56187ca60915323620db417e895c835f3bc48d486752cc25a8c5508690834b0f7c02585470b120ea435684ed2066315a0cec3df009624cc8aa85910c2e40cc6654145a7ae5fc2098c0cd00960edcc1740cdb052012a048c091019a04c40a2804b0b5606b43fd8cc307ba067488286170f620b7486681b721f65f5c40d41458262033404887fb028a0ef49bc4145828a185c02585472fe2024409880cd0ff6227c9f0812b06a6052c45288651136039c1f7881b01e253ea0a2c04b0b56024409881ad0ff603341a985470b4659949de983702220eccacb8cb327c2206c59b8861022904c60ab80910ff603341a98131033a185c0d28145189a0ed41f782d118ad06963ae85a301221fec066804b0a8e16ac430886327c24ec4acb922102220acc25a84f5093624fa0cec7fb0096151cbf898cd114a06dc6268865022904c60ab80910ff603341a9812b0096151c3b483d9320261cc4c692d305664884a44889f114a01cc9f088652b2e04440988617268e05140ce8c5909d20dec62782dd319105163fd9033022904c62d198372f35033645f804a812308d402581310122317406682b32442226c07396df2469033611a809118ba04c416d804b22960f1491a409182620244066804b0a8e051415981af0c2e5fc444d80e70b82053c90e9234828b069402541318122033411a804b0a8e04c40a282b3034b48849a3889f2d7e185a0a2c0910096151c11a80cd026205140d285512add06962ce80910096151c11a80cd0262359c44f981105b50516025854727a2626429586172fe24d1c44f82b30b3a359a098c04b167231749e883d3313204c4c2f86172a2e5fc43ad8739113a0becc3893630dae0acc37386a721860e148814091819a06940488b3918d625e44bb815707a61234a894091834a033404887050b3a2d244cc899b07a621da048c04b056606940668091022205141bc8cab058713b45a3414580962d24ae682c28123012c910889f27c2227492685850256069406685470a0a23340a38145069e0d5c0488ced0dbe01cc20e92bf1956115459f41a5846a069416c82b30096145463d88c705b706bc30b42d980960b6491041a5846a012c6358c5d0e0a0acc910889b01ce5b7c62540cd819a012c25881a485b3226c07394ed297231320d2c04b09c6012c2768ca0819b06941ef80cd05b21c145a442d980965f7459c84e9167e4cec2718b40846b0f7c11a80cd0b3a13d40ae83cd269d0b0e65184e1197508d642d8617046a012c9ac8cec846b012c11a81110ac659dc1594235809657ac9f582b30b424d1c63184e1010906de8198c4c833b024402597a9189503fe05b80fe8097012c268819d0ff608d43db82c305e60c54373858d036e2a6c52e82d105b220d454742d9833a1fec0258235036e1edc1618a5d06460bca0dbc04b09a20bcc18a819d0ff6165c1b0941b022206dc16c815d07ae60dc0bf42d985e6012c0ce87fb046a1edc16184d105b22d1cbc38c7885b3012c26882f3062a06743fd82350f6e0b0c16c836116760ea43ee87f4836f012c26882f3062a06743fd8361046a1edc16181b705b60cac59c8d6916750caebc3897b12fe31741688566836f134418a86e7168e02141de9565244606dc47180f101ce611216dc04b09a20bcc18a819d0ff60d84a0d81110b2e05740bf853f0dce08d43db82c305b62ce438a82d124ca0eccc1b42db833a) (q (ReplayFast.packedGroup 6 0x1e4c3d986f7018e0f7c28ec4d7160d146ea428b170b461d7428d87b3018e5f7428e879326da1b7c58588cd2442044444d93eb01ce22ca28ec51b0f66031c07195fc8a37249420589ba8a331aac15c42efa4be1ab212ccdc105de3752025c25900950016002804a840f081c02541818302012a080c10100950236046804a842b08540254517ab46012a239c4730095115e22b804a804b0094025450795c2012a087c10f00950b86170804a87cb0f9402542218442012a27bd5bd0095103e207804a89e7591402544dd9c0a012a205c40b0095136ec4b804a89a35fcc02544cfa1ba012a263ce9d009512eea7b804a896b5fd402544b3b0a6012a258cc8f0095126ea32804a891b5a24025447b9eb6012a1fdd27700950e9e1d3804a864b1a5402542b78d26012a142c28500950a06140804a83a30744025427984f2012a13fc27f00950a0e141804a81830304025427b84f6012a139c273009509de13b804a84eb09d4025426584ca012a133c267009502ee05d804a8397072c02542918522012a143c69b009509be34c804a83a7074c0254263850e012a0edc263009506269a6804a81c71a7402540c7834a031c6d08b111a2a09bc7178dd1108211e2063c26f1c5e076c5da81891ba22c442a6804b02ae1d7407180c70d3a4d347ad86df061a0c1c18794d10522021415e849b06bd038e0ed8bb502ae06243ae80e31c461c2cbb3936c81c7382c1378e2f03b62ed40c48dd1162215341b0875d0b46291468a89a7076e0fbc42f8861249a22249f082b70f261b7c37b870906be4994ad080e3010a1c440888c3f29960f6c09b84b506da4acc1ef95d7273d0ade6e8826f1c5e076c5da818916220d84025875d148a1a6434983cd056e532c98280850f121c540958b6124660b8c0888ae0856f012c0c486930d32076c5da81570b46625c3ae8a4505e61ad41ef840709f21e842c09661090a068a0edc18903b62c446e883612f663452137d4850311076ea428e2e83132c44718804b1ba2062424680850256126c13783a9056e072c74b885d10be2184421936311124f84a038df1064a38bc3e181db0fce11ec427913a864b374428a871b06f6388c48d92fe83b71234042812b1c6206241378dd107520adc74b886127c2501c444885d1086012c0e581f5093638bc3e187e708f648cc89d81db16d50ade0c48dd1010a3a5c42e886110864f8461f8085093604ac6e8923f272a4a2a137ce3104de37445da8d1503125eca137c04b1b4234543b4815d091a021424d8e31031229141ec9901121261cc12a826505c60bd41fd871b04de1ebc91f8ac30d560c9442382b687f734546e888411c5d09be02581cb0e560fd41bd83fb23ca44e48ae827504de406a24dcf671ba1123671881891ba2509c6d083a92d6a2ed41ed8f4723b647bc1b787c2831337441a980850312509c6d08f471ba106266e88353010a509c6d083a906c238bc28a8e230b1a0d7461f834f091a2ed41ed94c1134e60048d486df04564c440c48fa6891b37444d3877e89170d4c0958b60890f0ee4403936084fb09f4025417582ea029223cd4270109105620287528423189420a4031a57a00c209fc13f04220206b14808088ef19e41c941538e3e0fdc1a54005800a054a103c005040d0236002808c88e70014c5d4457800a309a225c0052be900b6002802c887f001446542d7800a0b5a216c00510d9107e0029808821f001408742ad800a0ab220dc0050975106600295f681c300140704417800a35120eac00503a9068e00281a28827001484a440f800a4402205c005090d10260028ec0880f001475f4405800a4f72201c005142d1006002954e87ff0014b5743fd800a52aa1fdc0050b910fe600286e487ef001447b43f5800a1e0a0b0c00502c10fce002955c87bf0014a9043d3800a1d821e8c00527410f3e00293d8879b00145e943cb800a4f221e4c00525390f0e00292508783001423943a7800a489a1c9c0050bcd00a6002802886f3112432a4165800a14c4033816524d600a21bbc34303ca07b21b5d23b0e361f0a1abc0bd01860caa1a6cecb259e39ea195c0052956487a191c62b274d0bce18a82f3099a135c705431589b213942768dfc85e738642718dfe85b330dc025419d8b460672155c9b9051f1c9c0dd81bf07b604dc1a6428d8ed25aea144c16f036d07ce4d985b4836f5d6402541af8512012a0d4c00503e6006403481d483435a1c02540d18b2e069cadf407d822a0212013c5cb2bd9007e00281bd2a590026095835b1269001616c800513560024002965d0aa23ef2004c0050b32105c20d85df0ba224dc0044017818e012a002c005002e009c0d0859728220b6414780d11439005e00284eb05e500160d08027002e007c2cb9411011217442ec828f0ca200142f182d90e1e105c9098fbf2416480422b8a210752257c4ee4027834225b436c87a10d61001616c8005034a281a002c1a5000a0a3c4e18a04800b06842f1828f0ba20b6438780270bbe1064002807d225e06dca0082ab03521a84ac887a1035e0a0cc8091ad236a45f41c289d8800b0a340d085e3051e174416c870f0bbe27dc34f80050f76261490b42ab8342289403e428d8ba20b6424485df0d3e06842f1828f0e1e009c20b81a514060a34343969913222694bc2824523890a364f984dd1405068616c81a50342) (ReplayFast.packedGroup 6 0xe1c16045f58aee15e412a83a507ce0e647508ea7070e124c6b7439987ce0a4c0ff8bdc869b17d41a68ec71cc23a9472883991df117d672f8ec51d4639347758399813208041cc434d834a17d41a68e5c8beb15dc2bc8255074a0e1c2fa83e718d20b022facc011a4231a418f82171c850d3676180f71c910b065f68d2106ba2ada0f3c1cb0077069416f4003858215e42b680031d8e09fc0bf4003839606940f3830b00760b0418285790aee0a7433b963300b60e947628e7b1d86391c9228387159229f41a88661000500ee2bc856d00760a140bf403b8af215b401d834d00b500ee0f382c1039617d40218305037213ec0da829d2c661db473d8ecb1d863b347358103007610441c3809d315e209c3e580550cd5198617287ea8beb069416f8ec68583079c22481b90cc21a3c02d829d0eda0a141608e7d1de639c477b803b0bea1a12160c05b060a0b041c380f51cd90b0615e81cb034a15dc2bc8305074a0c2c16083e71cdd0b0660082c119a11a461f3821918011a3e2bc856d069b19dc0bf41e78a5a1494235834d03ce3c1414e867700b63b441428f0d0bea3a0401d844903721db473b8685947e209c948849108410d3613f829c83cf0a7425384f503ce0d3476586f1050a124476641e7853a19dc02d81b90aee14b42b6852503ce3bcc0d2828503961e4c78185f30eea1a1491788bd104628fc739876d08d51a161688657859e307a0f3c29d03ce06e4296852508d61db407a8e7083cf0a7433b805b03720a1432b868f0a021dd4330876d1cce28fc41687d70922079a33bc4a73079195e27a81a50396195a335c0bb00511986296852508d5195e32b82cb059e373a32bcc1705a230ea32ace610eea3992253c5750ada129c14284a88ca30fd4127464ba0b61afc82b4161ab82112c0b04649a44a28dc1fe464592ae2f640634049809a01240bb464182ee2f7c02083c28c730fe4068462d8b2a26cc63e461987ee517c014400982560fbc1af885d10c2218c421888927c24ec419487372fe217b400446178a8e58bcc2145e9876a241a044c05f0111047608e844a8bcf1ec41f24519905e14622f1c9cb07dd060600b818082a7640c0a94415988e10521e7c0f3079d177e01e96968ac306ec2b04477837a11da2ecc22f1791175e0df86d7072517461b09262821f030408745cd8ae21dda26ac6b70ebe135475b45cb870a0e1c8cc44d589aa2b922e4c0bd0169171e0d28ae48b8b300c61483a9182117067548eab0eea3a922a4c5770aea15242e28ef4838f071c80280ef20b916fe02f801e8b6f16dc7e080fb206116de07a98ac8b4b0e442a183cf1e5d166e8698491219d0e46079839081132cf469c80888b33047c08d80288b2304cc1bf458b8236047c00f45679e823d140fb8f3e85cb208c41b82e505ce002c2e382608ac3028c03480288a9738f42c045499e0e16022a1c0fd0de911de30f84768a671b7c29985610d8a1b245ea453391f223f444488650e621b2c1f8451d85c6141a28dc05f10e5144602083f6879f03d40778f18872303f4369425f806a02640ef87e30fc24a2441192190b7e097a1c7c4e309ca031a1b5c36b2a1d0cb638b8619065904b64698862819b1d6c5c381550772162429d9221138a492445c889b01ce214428f936127520e3c1c880a1025a0332090c12109ea0f3c1b4c1d500d6105a193c7a1064d0d5e1ec879b16a10bbe1db8cca83cf17d497a41cf839e079a0afc30f060a057a046c08d0b2e168451c408d85de023406342ef8a222c640d28ae306d229c40d380d126d250740888b17010a0d54ad581231615023628d808d010a509c56a81a515c62ac41db82ee811b0694571836914e2055c046835715aa1da41ec8ab107763bc49c1851c86af069457183b505df0694571851116321624046925f05de0d5cc00451b89c62bf2288c36914e20fa451c836914e20fa4063875d02ae062400b847b01c61b7c08888cd1616143c25543e98f6624c21abc6df0a76150c585851115e1035e0ab835717bd02361b48a7102ae023406b875d06e7048c38584b12a1a4db206bc1a5011a16741b48a7102ae2b8c58c83a915aa59dc28a81230ed20f640d387c309662a2a046cb0b06d229c40ab808d16321d7406b81a7018e0dcc0c4902f08f50dce0468b1906d229c406b81a71471035e1b48a7102ae1344b048a38811b069457183a915aa06945719427010a2ac41dd8b0b011a2c5cb9086e724be0d7a046c1a515c6509c0428ab107761da41b48a7102ae0f64c39990104ca095448482f5124a1c6c34b93c5018e1aac910889b114a20bc43290ff150a0dec0e583f524be093c15c808d01ae1c0c1ef8b0686d306941b480c70a362c645718ab106e60ea456a9427010a5f3c9c28b1686e72ac40698ae3077e497c28d8b1907d214cc58b83552d6e0dca1f4c3e92a3221740aa80e715aa53ec23c453386d24e14063437388f22b521b4c1a50a362c642d5818315c606b474f87c90a2a2c2c910889b01ce0da456a94272d950da6910889d26c6226c42880e702aa0ee41d4865726c21d6c5c3837306d2601a28dc75d0b46146c384826f0f25146e492851b0a6619b43ae8549018e1ecc20386b5160e13dc2668afc8a93146c299866d034a521458b8ae30eba249426b8b070d6a0f7c55883ff15225f3c04245338a36168c3ae89250f22))) (q (ReplayFast.packedGroup 6 0x18060bb946908f517e6b1283aa8beb1da470345c184ca125c48445498b2a097227fc035293913be0e5972a894f07d401d44a5848a00ea24fc44929e5125e30085d683e704ac163811507765a720b6c16d02de07ca237c5a30b7205ac316443b8146166217dc31706321b6c17d44359f3e3e6c24b8f1a885b4b2cb694107807e028c08343eb87d64c3a211c137243d104636490d887e70fcc908920f0d7a4702016c67900590fce90a91c70d721b1c8e442c18ba6178434f82c085670acc7d7845924050ace22a82b28783284450442a187860a842cc43ada9e2228495143a784e248dcad44399980229fc60f8bdd0dc22c921c5c5350a625eac2624351a9320f6c09b83c0869b1c9c1a443278ee2087a17dc36d05f50b9e1318d3505210b968b79141102e4642040c02f01010b060dc81bd035d0afeb528580849309246e584eb1b5d0a8e33683cc854302f45ef416582ca04249ff41658ed20f649ff816530bd0a560e5824e85171ba41d3425d8f665bb212dc36f093d07162d1879282e705cc95b84a50389094e81d80ef1fd908c68128ff303fa3fea108c3cd0f4d079621a8c18836b18e416d4191802e0b6a0a6c12308f5041e02f8028816b0d842a283bb0011000e05a8107000503c695488971b9d02d6078876f0006014427a94f1037214bc29885250396069401d80b5087618f402d819108ca053418783030ea606d4129834909a906d62bc84fb00c600a4b9598308323072c00180b50c7a016c27a94f1037213e4207843b007615e4296852508e21144312847b0a5e14c41818349069905360a68002820b15e42b6817c81e303c400184f5061e04120a6c4f5020903c600180f1020f13d4a788579061211ea078c00301e213d41818105a9e215e423d40f189ea000ca7885790aee03c415e8189016a09ec02d83a5020a041c0a68ee71dc63b541c386cb1b51053605a80f1057a041408381a503960532083c27b00b613d400194f1037213e4207832508763f5c22883f30c4a0d32082c4f5000653c405a81b909f2103c2bb8189034a03c429785310692079446c865704d103c600180f109ea53c42bc8577034a06240828ec51d8e3b0c766827b00b60e941c38d7b075e072c42a8c0f06a20b92082c4f50a5a149475a827f046103c634080b58ada13d400194f10aea005c25640038af215dc253800306120c3c18181a50396079c07880b5036a04147658ec71d862fec08384971cb609e402d83a5070e35ec60783af06a20b9442a41079b8a30cc1ae8b00820b129c0018309061e0c0c0e581e701e202d40da86810af215b408281070432085c0ff85490b8218941c582a11ca9041e08280f1016a072c0d284a7020e304c3438c1a820f0414253800306120c3c18181cb03ce03c405a81b5032203ec32a4105894e000c184830f0606072c0f380f1016a06d40d2810704f2016c0d2810703223714108810509223b62108c4911de506461f3816f1d19041e0c883e71de6398424b810683231a046e284910322398a0dac1a51dc63b147728eed1daa1dd4082805b04f2397c24b8dc5020f0b2c6194105834a15e42bb8255070e0e946bd8c0f075e0afc437885481e3079c0018303061e0c2422481b90aee13e4277856d0ede1e4c1d3827b050a184c02d81b501e23b8c7628ee51dda38ec76a8e5f082217e43688387013200dc1d7885710aa20ec94888db1156208c17282eb08461bac334866704b6041408384ff0e2a222c14a8293288103c62bb800306060c3c2b68793037213e41d381cb061203c4297853106920694108864309a908460d2814d8a5e14943a984d481e315dc001830f0ada1e4c0dc84f9074e14b42928625058102d60f380b500b609ec766800306123ba477b83e7061e3c342978531060605341a483ad0396069427a83271e1603c4b21821904223c1a078c1e7016a016c13d8ecd00060c247748ef707ce0c0c0a6852f0a620d240e581a5061e14943a986432ef20e2c73a8e530546085c5ee40b58a5e14c40018309060605341a4831b03ce072c1878449037203c405a8ee31dda3ba476a86d1070e17d417384510fa23bac414825c81e33b447658ec71d863b342fc8387050a0b9472d8869006e124c21040b580060c0c2978531061205341a481cb061e0134296852501e23bdc14282c104aa14bc29883490af215d427d8625258202d4216839881e314bc18d81a5009a13d429283e705163b7c76e828501e21d4c76d82192c8503c612a852f0a620d242bc857509f6189496080b5085a03c2145c3e7070e0b94957414d83ce074c0e581a500060c0c1878309037215e42bb84f50516016c1d2814d050a3bdc7868ecd1dd23b741f383870d224df46bd8d211e0e190c18f867f2c261702145c1e7039606940018303061209ec77b8ecd1dd23b741f3846f05163aa2237c52d0a4a58c4b03846e8beb14b4292846f00c650ba0a6c1b9094e000c184830f0606072c0f3814d0a5a1494b1882c081e339240788e6c873339440788e70858328ec237414d834a14bc292814d0ea61354129c52f0a4a1d4c2bb857904aa0e9427a8ee31d8a3bb47738ed51d460e1c1018c07181e1b9c606414d84aa08d40d28451029a397c7628ee51dda3b547518eeb013210442fc86d10cca22bc4168252829b053416083990bea395a160c5770af209541d28ec318d2) (q (ReplayFast.packedGroup 6 0xe8c6c28d4702aa0d4c30e43a38dae001a19ec00704ba0e0419e83612f6a0e8c51a883919890e8e003833d2f6a09741de8cc4867b4e14003825d1a8e0d4c91e425d800e09742378533067a5e1c448433d800e11bc299833d0d421af41b081290fbe509c669433d88de097400385331d3e02242cb81830e560cf45658a27122a1da4bde815d07ae0e8c23e86790a4d0cf6299846f284e0cf2299c65b0a66069c0b645338ba2299c12e800708de0d842a6853301121a8c0a2453388de001c1b0825d0d9a59b442f93630fea2e5429996488cb70974003846f0e56507453383610d4e0224366942716e61d6c3548b950e02196c1b690e48d9b001c1d485d08d4f06943b780070b561f0c18c86a688df11bc0b6938531a22e6a237c00704ba05b49c28af3284e3614237837c89ef0b44003446f858e33da19ec6d319a5097619e816d28ea4f3c12e84e509b22e4423786a084bb1ecca7393850eba1b3412e86a1099613dc6f046cd800e1b3436bc6d31446334a369d7b5000d1b369c285ab0a3a289a19ec16d0d9a2e7419e941c8d9b2bd4003816d270a37ecbda8cf88d7b509c56546b9800e37ec1d48d848d6f0ea4000467f858a33d219ec1a7173909762d186ff14361ecc12e840b056e19fa124c36124c905b62768088800f0694003981f0111001e9c281a5000e36b40b68b8315b60cf46db4007834a092423e816d17062b6c094859713e23384069800727ca52e40c298451ada34c40a783b30ed25ef435985278d6a5c2c9154007834a149c6dc93851b6e2b6c2a6824902da165c4f888011006493400b90e9050e19446d8854f1ace34c423e8123000e32641ef84c08ca31634c0c4527849205b4237c47d0f6648e4637846f0a4e223a28ec7b307c909260d2824882db4e140d281a70d5236c46db80d102222b6c2cb941d1a620d6cad58db904ba1d740b6960885770d4c5794089834a02246c0851d172e0aec6f9815d091e37740d684d08a3b02246c09427034a02246c08db3018e242417182bb1be62bbc1b08d430e2a07cc6794319834a55a215dc1a519e636cc0448d81284e350c1dd85151bda1c6c3b4815d14260b1415d8b9707b24f14c80890930e619e417a8aef2b3a0d4c095899d00e634940e5837b0ca10aee0d28db319e602246c094271a860b14a5c80e710ba04545774089857637d404494851be502260d28db301122e5c06382d1304e2bba15dc1a51b660ea40448b9702aa4eec6794089834a36cc35b8df502ae060c50983190266523c15d8df30d6202242b8850189b6112a15dc1a51b660c64a4780cb07b604dc35b8df50a2a096c6f681d70b1a031c1688cf3034a0f6c3ad83a9076e632c8d4885d10be0b7c871882f26c647b447782ba8633350c0d28aef025636cc1a983b50d6e37d41d48e970a3a217c4308df326c64f8428a8ded2b3a601c74a928b0dbe04442808c2306f6477495183188d6f06946d9948515de031c6f983610a9a0b4435b8d43076a024438a812b06be217443086df10864f84194923305c6044428346b7834a36cc06382d1290a37cc57783610eba523ca6580cb0d5633cc1db83ef10ba2184417888927c20aec39181d718460db4a6046ad8af60712335c0c10cd51a9ead88b728ba3509c5b942d585aa02243538b9681130b5435085d10d5a1adc3b7872b0752055ca4786b10ae202241ed84d715de0d8467983b723b63e9c1b68d248d6f1a84a1384d71b011ac60d287c328a11ab626b8d428ba31a9c577851d1b022424171812b0e2a0d545b08cf28a3b0694577812b0a9a1c541aa831b0e560ea41da8c890ba23a5442e86df0222210c28e83288d4f135c35042d58d4e1ab40b286a106c22e5437395b50e561dbc5cc82d50d622d8ca138b7307521d6c380865b06da478448591de8d631b9cba188ed10ca38245a942d5b1da2e620b2c0d102220b6c02381a70b2e50743588d41137a603c0b2888105aa348a358c0d102220b6c02381a706c256d42cb95ab141e18e40b283b31afe1abe1d48e948d5b56d45768a670dce03440d38111301e4934a0e88e52e862aea353c3710d4213645cc46a3876e2d4a350c1a51b5e1a8c6f28aeb0d4e37ac3508de906c21ab45c980d1034e0444a0e8d3f2b56048c6f146ad834a36bc3508de90d5a2baa350c6a30d411a9e3518de50d4e4e146f446a7834a2bac3538b931b5e1ab6bda8cf08d4f06943518de515d636bc1b08a0b05b6034431c8de702220ecc51a886127c248cca3a8d3e8d4b1d740e246a389da379a350d3851bc91a76097854706a658e234dc7b318f91a6686b88d521051a5e0ab81a28d2b06945ed8beb07522f72349c0850d26473a0c4c75d03111a4e3498bff0d2a1a5cb048b208d2f1a545f985ab270a123c5fe4695810a1a4c5ff84eb19022fc2349c8bf17f24e140d288bf17f213541bf8bef010a0b443498bed02ba1da416f8ec509ca13645f9880917e91a4e0d288bf17f229ec5f7808505a213541bf8bfd0752609c87281a716411a460d2837e8d1f04a4a034685837206f413e467f8d6a0ffa016d0bb07b200b4c804677834a0f72334c5710afe05f2333c0170cc30cdc2684657a4ae04c21a5c52f06965fea24ec4812f2102d638a80b482db034416d849d02d911be3ae87b308dd19560ad98308c7b530449c4317837e0c5a316c3b3073a139a309c15709a1) (ReplayFast.packedGroup 6 0x1a43c1877f0a711e0e2ab974f09a91dfe37e877f10651a9635286a28eff0c0c184834303490a9623682a5000d0eb635483ac81d311ec0e580e88813168c0ab84db034210223bec3fd079a3c9c3d74777802e038c148477185225cd4131476d87524922041c083000d1dae14084aa8ec3047c01f817687f7491c62341d18cd6055c06d844b0b3207441fd847b2db604c2398c36f2d011106220800684cf0e9c13398788c671c2c7b6975f13f2128c98442a38cee0a8a126c24d0c664d92090c555000d029606881a705b6165c27a854f2bfe1e6c3cf80a5024118d6a7386df0f660fbc43088890e6218d43afd411000d1d461ec81b48e9f490c00346898be61dd4a988688834706ec007801900d2068a39ec337042a038c19286a3079a097429c473582220b8c28342a38a92539c30387b32d160a8ca4942d787a20b5a19ac3350e761a42260c7e503bd02ae16d85932f6211f426080ab029a2a921bfc3e703fe0dfa399c2a72c3518b61238690834b06943164399834a0e62397c1a518a903c60d280f083cb06940f24723834a51ba26ac1a509a916460d2859086d706941b54259834a0962161c1a50585089e0d282268a0f06942834721834a21aa2f5c1a50bd51c760d2937c84d306941344717834a2682386c1a50f591c1e0d290de89cf06942734705834a481a37ec1a528b91bee0d28a008deb06944fe46f3834a304a376c1a51b751bae0d28b848dd306946e146e5834a34ca371c1a51b811b860d28dbe8db706944fa46d9834a373236bc1a51b951b4e0d28ce48d9b069460a46bd834a35c235cc1a51b911abe0d28d728d4f069456f46a3834a1f0a350c1a51bad1a0e0d28dc48cff069460d465b834a2c9231cc1a5182d17460d28c1c8b8b069460f456f834a2b722aec1a515cd154e0d28d788a6706946004527834a275a27bc1a513a5121e0d28d2088df06946b743dd834a2b221eac1a51ae90efe0d289d487130694671437f834a2f721aac1a519d10cf60d28cea865b06945c54317834a2dc216fc1a514c90b660d28dd485ab06946e742bb834a35ea14ac1a51aed06b60d281ac84db03bc835425d8ab2154a001c4f500064a8a128d301000d070e40581c283db1e840f6420988da001a0ebc5d3037217943878316830706945b8836114c505e62b7857b0f2105b68878453220d0596873990082c72284003411dad5648e4c6d8799055a02ac40440c982c60f549c440b5abc2001a048c47d01135424003407d86c24daa004c60b0d3d001e048808d012203246fb854d000e01f46c1811d010a0ed405a8b99001203441f481110d5e37e2004c007012203246fb854d023a02141aa871500fa360c1da80890cfe002208ec091019237dc00380b51732055c03e8d832946069c04680890a8e0d8408e81451bf21d7467a82c507de218c9d892211bde3ef457c9866823b0244003807d023a360a064c091000e01f46c180c9023b0edc67a40c9800e4e14044809100fa360c0648085011a6334a428df88193001c9c28089016a02445cc807d1b060e240468df90a8e19fc66540b5812201f46c18007019202d46fc83b9011205542c488e7052e33d2064c091016a37e4003807d1b064e146fb9787011902d60d2809100fa360c0aa80070772060c3ae85a3016a4e14a7387b30a9237dc04686df0dda0d84b488cbf02524e5c03988031112211406480850e2a1f9c39a832903ae0cb41048c2504a20af4243838716d6072c13b83dd22510326048807d1b06001c05a808d272e201441883b902aa4e146fb969100e6168c3d986ed0eba5f2c67a86ab0d06616c61281d706da0a5205ac091011a001c04480910b461d7403e8d83272e039c44d9485244237dc6f797dd02465d7c38593c126d901f605a80c900fa02440038b99270a33d4bda8df68193024404640b580fa02440448b9905b23ef203ec3d901220234003938b036a02240648091058a02d4c7e8df9308622944328aad00f902d60038089012237dc05a8478819333d4048c16d034a0474003816506a6024427b833d04ba4e1406483b307b22d4c5cd87150a9a382493281f310c21b7c17193e104da141a064d385023a001c0b283530192024419e958105c606d45a98b9b0e2a07ca0b2c16509ca2ba20b2c2d5067a299a048c09115960cf45b9800709da02249c280d107d236146c3812302c90326048828d13b50246064809109da02241f481a7270a001c50f891514361aa40b240c9823a13b4044938502f202441f480d102220e0400380c907521ae457a8cf927364e649194179800e0d5415d40c982f202442768089034e0b6c06884f70176165c0ab838106fe43940d282db05be07d431c80c9144a1e842ae437f9d8e467433d8309035d05e60d283bf012213b404483e90b2e069c0bc82db01a2011c9c2838104ba001cb99953b05060a1416084f703520934454837f0ebe17148ce43bf81220b562768191011102460b68007067a0b4408e83b5270a299c5cd854d01220d7c42f86df26c6539cb248b9d0fea2e5208ec16d04ba0cf45b18157137a001c9c282db01a2069c55d8d470c72011c0888361076628d4430888927c22734af486df024e539c0cd8d4905aa04740b2433d800e0cf41df84ed01124e1457997cf154d0efe19e825d15750cf619e816c87470efcaac433d800e0b4412e9385067a))))) (q (q (q (ReplayFast.packedGroup 6 0x2df2055c54f089216f427a807b12963d2c0c084df09a63c745d28bad01de3ccc08e80aa852f04f45de832d035a1a8ca1090f907522df20cec07b065a04f45de942716fa11345dd9385018e610c452886502870a5c5ac413d827a067437d87b30b2a0dfc2a4826f0a3a1b8c0a183df04b3133436b419d827a52140d68259002e038c33041438dee539a09ec3e1033a1ec43d980c7011a04a41f28189081606b40a187b30b4604f21f2c3e10f121ecc04687b10b4606740d683e508160f9c09ed5e5277a044409e440bafae15ca1f3c129018e050e6c68da70b0e0d840a143e5802e062c25643e1aaaa1b7c37b87090dfe0f8406383e707ca06741f5c48f011a5ed468043e78b2a0f945288e1106fe0f7c2668e1e87c31d74a0283e507c2294470885a306fe0f7c2648e1e87c30c042a285ad113a227c452924d11122194ba1808528425f2c16197e107c20f7c0df81b912d228f41b68f5e87c316ac179419d87ce031c2058ba50b0e0fac5d8819d177615143ae84f507c22df42d1832d011a16b41b088a510ca104421183ef057a0dcc319812302d65b1c1734423936a0cb2208c3eb0e162ec2205c3eb09622ec21f5d48517760cb41f083e7018e2df4046922106c22294195c86506550f9e4a585a30f660dfc2a4826f0a3a2e94a7386f707be13345d643e19aae2eeca13808516b20cb41c0884101190e661c0839590822d621bfc40b2dd908a6114882686ef193c003434da74e195a1a1c08529720cf219ad3e50679050e2a285ad11365e54073936119b504f606387b1002e09642a3813d0c660c042d6889f27c2565c23c413d818e151c00b8633018e1ec418082590b5a226c44f88a501ce4f844328143027a320c5be832b96b20edc84583ee827b0d8409e8da726c22eea0a1c143194a0d845dd4321827200141e442fb8d921aec8d2408f8e4a14e2025c06b008a0c8421b94a5296e012c3b18123299a023c00d82fa8643168c1908045297e4b1438494e286434304a5f9442863f0214046835306b60b62176cf4501f23f6a16bc45308b23dea159c46d000e0acc22984591f110ace23680071f1611548dc42a18a62459a14fc36f07ae640c132c72728425ef417693910d4619e41b783772e5e0b5c462422faf8a141a0f6c0170c01074e11783e0834b066c0bd80690875066686c86cb221d05b68b9905d23420fac8d2414188224452082c2b3041103862c294b0819b16641e440bfa1963d2c10d90f680d74a94a5f94f080a70b4439740499e963d0c54f8f4f1eaa3d4433186c70d1100260bb8009008200aeb9585b6803f0f7c2624009805600240ab817d0ada2d2c33481b702ee0c2408f829104c6499c056858b0c9203240358691161e0cd43a484168013002440e8053169619a402481b702ee048c08d8309023e0a441318517003e19cc05695e502ba01ac033856d0b4210b4a2c86910e36644c156800731f21d240b6405381ca2d2a015c81d001302fc029802b069e05dc08f810500122d2c33481b70b420a8424e8069036e0b9c18180e0817f014c0158177069e00245a586770dfa033405f985d0a2e0c0c1a440cd84c608d43058053005605dc0918b4b0092155488e953b25820332029c1ed02ee0d3c0048b4b00920e0419083950b1601a40298291061e050407b8fe11fba3f647f583e7063e1b442fc41419e82339c0ff855f0b89014e13d81a480570d3c01581a5052100ae0158321169605dc0db858b04ca19a406484d5020a15540e98405266a0caa015c34f06862d2c004819903da0a7c029856b24ce03dc7f08fe71fd23f641f3802a80a707b45a58343053e085c28b81d302ae2f7c0248555046a1a04029911d13da1a5453c8bdb17d60504924434382ae2f7c5a58177009201a4960858b068507b67a2834f00122d2c0f6834d214208141908395218e0c7c1eb8692864305dc131830306410d360bb806903d6162c19d832083db05dc08f8b4b009206dc0f680692582162c1508343aa7608d20f6c1771696145c18190c7069e3d1408f8009009206dc8508343063e0814349834d13da572c0f695790a650d36056915f1a9e038214fcb4b1e8a3d2c7a0837f053e0a4c7a9915f1e85038633b86fd01c103364f680cd1e8a3d2c1bf8f40819b0d0c10b8053163e2f8c5ed839907ce033446c4343a19642841028694865705dc08f8123031649b47de43218b9a57920d2c009169601241319267096a098c5a59267072a0c4c30387708013069411a800904c506960bb811f169606dc056858b06560692004c177023e06dc00482a10c260692004c60b0092207419084d5001244743378960864305dc08f8b4b009206dc21181a50b160a8411a82632a760c0c47d41a5903a06940bb8105169601a4190830325ce145a190c4d5003605dc18182630366098c2aa8b4b00ce01ac38d89610a720b842ac8fbc834b2d2c0348321068501260db81772cca265c16e857f0efe012418783030786071413d83090f062d2c0348067069a19dc0d288328f071dfc0248997036e0f0c02f85b68eff265c2bf85790b4659941734555a9ba15e40ae85970afe0b9ca6e815d0af20b6c0db817700920c0c1e183090aaa1dfc40e8b4b30ba01ac03387830a721bf41a1c8330686139a2aad4a10aaa023a3bfc1770092537418481b707860574181857905b620745a5806b00ce) (q (ReplayFast.packedGroup 6 0x354046835302560054063854711b2347408a83bb10ba267441780f30571005604680ab144a4e1405580d1022203c406a801514a228f41b0941b07d2295200ac0ab01a2046c09e811d05b6011c0d38147061205d400a80bb03a900560d381b501a20b6c02380a30ac2041c3d080290286390402a8e831d223a14749807918a2202c95e8031002a016c13a8e8882eb02ac0688147069e06d41d98111034e055c06a812100f6178c16284d109be34020a3d3850156034408d82db008e069c0ab80d5028e14ac090819b00f6112c0838f4909a60d8470f4147815606d49c280d10236047416d8047034e051c18f8e8b0f3605d40a1414787b606d209ec6df023a02ac06882db008e04442cb81a702ae03c408d830d060e04f49a48557028e021409b8443034a0d220a3c0d5015604ac1a98e8b0176050c51e935b14a9050e1b48028827b02ac0688307061a0b6c0238597034e055c07887b30892528c5c48359063e06d474590e521b61e841ab819d21de42e485283870552336a08ec0ab0a6e1e7cbd340f186e202aa052c0a50369035605580f101a203540ab81a7022213d416a811d07d21a82078c0f10156055c23d8111018e035427a82d501c210742ba856d002e12a208ec0ab29464e14042831f2b560b6206ac0d50dc602ac37d811d034e165c068848d0342075408d844b04b1047606a80f18dc6138c06340d58b4202ac0ab84db09a2005c23d814d034e044416a808d018e488446680e1113e1b7c20e93e109761a842b182d92976044405581570df6166406a808521ea0f6c0d140d58df602ac09593f10e3606a41958416815702ac09e80d5018e03c4350811d05b2604444d80e706860354063813d01e21a8408e82d93022226c07380ab0d46508419a8294825f110425f411d81aa03c4055833d023a226c07393e5297204bc14a411d81aa031c09e80f10d421624aea808c81e3051c078813d023a36a406a80c7015634740a193e4828f02ac078813d023a36a471a97d70119047607880d5015604f408e86a31c6a50849498084823b035409780f101aa031c055813d11b2116c04640f1811a02ac06a80c701e2509c042845b01fa0472097c29f010903c60558ab501aa031c055808d2296610c44d80e70746336a06ac0ab03c6073404283bd270a04f406a80f1011a0c7c71a8da90a9a5ffc08883bd025e1c549cb8803108a0ca4171888924461b7c28340d583c607349c2813d01e2023418f82f11c2610c409e93851c6a153405581e3039a02141de812f0b52051c65f87f30aca039c31d9845087a032c06a92411c410bc609e938503c603c471a85ab091e02aa0f1c1e3039a02149c282d9027a1a84055833d078e1c8404682f129720a5440193e1246610c608884b285e3164c38a962d100622249f0868f02424e8c21882d4839b04f422f86a1270a0b6405581cd0dae078c2c9808d0a9a134ca138121052a16d43ad85a71002493400b845d08c6048c16a41e3a70a16ac39141cda70a117c2d587230b264e1422f82d908c20d3c37d813d0d421c9c04683630266509c33f82950eb6073400c813903c6111ca5492b10a3601c4a0082f12eca1e8435a86b308ae02bc2dc41cd88fa164c37d86a105b211cc87484a90d0218240e68c990222048c89082d4839b03342cc81cd0866597a230c45f08c2509c14a446181564e1422f82d9011a04a42a6813d0d4216ac3ad85970e46118436b85a709a62004401812127c216d40a38111002e118e03f85ef084e0b52230d3850b561c8c2cb813d0d421d6c055815505b2153423e833d01a64f941e28d131002005cbff807b09520444213817700fe0b5222fd385027a03c471a808d06c204f405597b31a3903a625980e888bb14fc328435183760d420b9c16b02e50a7ea22829e88b70ef434e44598b826402070c53b01c111562d0849c889b056c2e44449851a1d4205ec0bd0ca911160718e9a88871c7c398443b8892156a21cc449087110de2248658800f11c4003442f88d2001a215c46b000d109e2138006885310ac003442388c2001a20fc45d000d104622d80068817191c00343eb8852001a1f3c42f000d0f96326800687c3190c003439988be001a1cac467000d0dfe2328006868b118c003432d8aa2001a195c445000d0a5e221800683531564003413f807204fa0cec1bb035106069a9894481e30604a13818102ba0e0404693850b5602ac042831f077a0674bda83eb107260cc23d8017022256acbec80f0833b4e1418f80ab011a5ecc68d4181815602349c281811b8e369a0c0c0ab2f0e5adc68d414381ce226c28a97e2815702ac0ce8b7c815706040a180c7011a0cb40558085270a2eec38a813d177a0c7c2cb85e91d2e0d14003886117a22ec20cec32d0286031c9c28bbb011a02ac1cc8084830304f45de832d0286031c9c28bbb011a02ac04283a90729050e196813d177a02ac042808d30862294432892916b10476c21854702560d4c3fe40ab811a04f45de8143129602ac0038727023a2ec420f8ba50b1e0cb49c28bbb06c2509cb248b7d0dbe4e3c19588fc823b0cb40a1938517760d8409e8bbd01560474a0d942716fa11343ad834500f21c043898b3116d60db40e5913682870cb409e8bbd018e610c4528865284e050c5be40ab823a1c9c0ce8bb10a2a02ac14b411d827a2ef419683a9284e) (ReplayFast.packedGroup 6 0x2b649c28ad7002e243c3408325050e19c41e684d9159e007c568858d0dce117443e888101ce23e43bd856901b22a8a00fc4f5029a59242a7812507861be46678447003d045600b85a1095211f4083c4d9159d03fe55180e907ba004c53180e115b23a7c56b851515a2488444d80e7035a03640a784d081d313b40c8801281c3005c07180e10026179c0c48ad72fba05dcc8481110a1e031456840e18b564e141f4851d1125035623d817702ae06b2069c32b0a71031646680e10dbe107425d407d810a004e56983d519b20b140628d2926aa004c03e8da2802714546cc801318120dec0628d2907aa33645698541125221849f080d52b2e044407440c5818a14546cc8ad30a820f540098c09290a36942c6837519b20b140838b7b035a5ecc1d180d3002a200440281cb249a1fa47af84eb04a21b7c183820f01fe05da083c133018a004c604948506ea1c9c4f3813707b6523ca6883472952099c394810704a2134c0e88d92820f1c0c1e88305079625841ef866d2bae04c2062cda3018a2dec1ea8cd92f6a2b4a062c01318120db46d1872713ce0f5409b83db291e2b4c394826729520d84062948f07b6055c09987270e0e1a8c77794510ae20744a4b40c582660a2c0e5866b0261004e1ea81f515a601e40838da30026168c00a974d1a521c9c66c803b2f6a2dec0ab83db291e1c1c26d8267229a5cac14d4013820e07d400986910e4e369408a810703ea004c348948f07b603148a6870c818b369408a810703ea004c34890f5291e0f6c569807919b2099c0628bcf2f161ac2062c03b0535004e6d2811515a60f5400980c500d23364a6080dd1a5104560838da307aa2dec0d6805c818b006400781071b460f5456982cb13ce1a5ca4783b300fa34a2009c1f5018a021c009811f0ec200fc021978b035a24e431e948f229a532a062c1071b462b4c35180c4820f0f54569835d020e2decbd98cd8820f041c694948f07b604dc0ab81f513ce04cc1b7825b29a2068c8a6866b29965e2c181803b0a2d041e1ea8ad319b203761ae83bb1252076493d811481b70a5c21740d5810a1d5203ec54d0e560d4c18d83ef06be217443088390dbe210c9f0807d0e6a48ca063c59d02fd02ae1a9812b2f2a33641de82d106a60fbc42e80e7308a04acbca88390c3a053c05580f30bc502ae088847b09ca4e146c7408daebe2de2042c4ed002901560d480478882001a00ac085002a02ac0ab80da802b02ac0ab808d010a168c023801502fe044402a80dd04f9005606a8015018e005c27197b6808f005406380ab008e0f6c27480850eba168c1ec8157016610342c089b30a5a5fec083816f04f2005c18895910eba1e4c7bc971b0d2210bc123842a820f02142d180ab011a055c0bf8111088a015206dc5a305ba050c0bd40d581b60216055804707b602141ec83b301aa0054063808d0a8e0d4c08388d9028a60aa083c0d50156011c1ed8085011a0d4c1ec83b3002a031c08383ef025a36a206dc0470156055c2d1875d01b604f40888143132e065c04697f700a9050e0888017011a0156055804707b6021406a8015018e151cacb93e100aa2184494413d8156011c0ab8015018e05ec0cb84e901e3110426140dba90a1d742d180ab008e0f6c04283b301aa005406387a10d6a1acc3c786df011a151c1ff8a5113620b141af40478156055c078828f291e036c2d1875d2996011c25c86150a01011e00a838f008e02ac078948f01b61d74a65915f02ae005406397b704fa11ec06ec30f0311036e02380d501b660ac06a80db058a015400b8015018e135c04685471a12168406a8015018e521c09e88d880ab005402a40db802a031c26b84e3015603c4a47828f008e02342a380d501b603747098ccb076e340206ec015018e151c2d080ab02ae035400a80c709b604cc2258d0905de388206dc0ab02ae36346ca847b01ba036c2cc413d8d021db208ec1a90a7103c60238015018e02342a380d5010a03c408e8da92fe22294432892919b5047607880d5011a02140238bc50faa369a078c0f101aa02ac046808506a604ac00a80c70a8e055c08382bd058a072c08e875d178a0dcc3bb83010b5a227c44493e1029601ccc39824d1a35047606a8085020e005404680c7319a2362083c015011a035406383b5319a0d4c27485470156055c1f784e310c2218c9f093b12b2e48842d681110b06041c7158e13065a109c28941078eba0dcc23d86f081e30354055808d010a0d4c0238015018e151c078810701ba237c01d81eb04d204548a9919f18162f9c34898cd290a2742083c085008e0054063808d0a8e035408383b5186a04561a9812b00f20b2c4ce40f1808e03c2083c01530ca031a078c0d5011a02141a9812b002a031c2a388df007609a44ce80f320c1028e003967d0855011ea1380ab3202095448482e30ed20e0400a80c7011a151c06a808502560d4c02398fd01e2028c1dd848b022a2674388885d01e614643d740a38ede03541a9812b002a031c2a38d1b0e2a028c68892210b0a52249a2889b113e267c1d788431112215c9b287cd2e8503c606a808d06a604ac00a80c7058a028c68880fd2911028e00a80c709d2138c6808017084e133a023c0ab011a0054042990104aa0dac35580470156035400a80c70c2e04440ab847b0a8e5fc44528865125201561c78d00808f))) (q (ReplayFast.packedGroup 6 0x18c024820d006601ec8a8808503a60124019807b22a20234033407b840607dc84b4063ab220292024c085018a018c02481f504f6019c977807a8093018c062808503ea01244c0862b2fce453403382792c162d2a024c063018a021402480a504f2074c03340a583ea0022024c063018a00cc04281f5017e012411a8b4b015a584496098150baa4dc4c3c404984f20c2c024821b221244348708107217d018e0428033018a034418580a500c607d418481f101b2080c85190ad0d8e041c055909e820f0e1c331868881b3442485590e1001209e485f8293070e0d9445140d18616029403181f507620c240f8827b01a2080c7f290bf21c20264149838706cd0346851909f0da2040c1c382eb106e215416583aa818b0bf404240a5a162080c8864063a14e080c87b4033810a434403190a9214207f4848830b21ae07d405590b5014a0ec47ed830905fa026484190c72b96040c0199479107e1f943e980b90232122427e90c10d3102960fa81fd212202ac85a830b21ae17b486590d30cc61dd417e90c72b961b4434483af0c6e4d7a031c08503ea0234052833100ce02ac106806325ae01d4ac880088157148c00440a5811a432c04281f52c0e584cb08820d169643541d885230616434c4c095cb21ae197c344408d810a07d419782fd2c0e0832042c0a5010a4344864821d011a3d12042d82503ea0212052c0a5116e43ac10190a4814b43440a490c8810b02141428008811b609402181f52c310216c1281f5010a08640c68043040658648524085a1d6085c0ff8f4f215601f603181ef0c5601d203dc28502ce2d2a03ac1cf0029019e39c805d873a004a00fc6c108825cac04384bf0aea0e7a009c01501b24e1400f807500ce004c03e85ab01560052009c01300ea0174033801f2f6a3302033c07d00ce0054275812100f5019e03e8067002624ec1518b8080cf004c00a806716be021406880d8810b007c03a801300ba0d84088941b0246349a033c01500ba007c03e95e7024201ec046801f00ea017403e80152bce048403d859706c216cc27284d916ea2ddc05a8c9908fa11045bc84bd097e5594074879d01be019c00b80f91c6e14e203dc597034e16d202ec01300ea007c4f78d2d00fa0d4c02e8b7f01a2029400a81111b3a33742a08e9880bb01d40098d2d002a01f42d580ab003d004e042805d1b1e27bc0628013002a01ec6d5875d0f661524be5826f056e132c6cb86b5080d0316042805d190d021600a801f00ea0d8402e80850b4603642d59315076603142478635058e3352062c08501b24c541d985a300ea007c1b080c5169e0b1c31a408580f601740628d911702138c247405d810a004c28e801500f636ac0428013002a14740628075003e0d8402e844f17010316083801480eb005403a801709ca11ba03ac0750576154c09e8317018a004c247851d08dd0316bee81770222031431986ae818b0054062812c827b01d415d801507d2036203ac07500f6005203ac01509da121c2a9813d0026048400f855306b6050c18b85a9091e11bc28e82bb01d201d405a86ae8287007c1ad8715077e0fa406880a505760444ac586ae827b005400f95e7090d04e6217804b000d034e2ce812302fd01ee069805d00f6007c272813d1b1d049609094a081a701740838c8a80ef0a740bf857d02b614e425f813901bd017603d81070b4201dc49d8b7f00ba034c00b808d193205fc2be815909d6030e2d081210952030c2148028811b007c0c1808c81a70b445bf876f0d4606b406990d9222a0a0c0bb4077820e01dc0a1801f0ede004c351812509a1050e2d084eb024216d202ec68700f6041c00f805d16ea04f6bda8cd481a7007c1b0808d8222506c0918b7880bb005c00f807b06c2041c069805d02ee0444a0d808c81a7007c03d801706c21a04083807709d60cdc255847b084e0444a0d8b7880ef041c0d684eb0b4204842d98077022205bc0b480d30286048c09e41438b4212a42ba94bb02861c9c21585110a71050ea5d832b0b31034e03b8111084e013c1f580c3027a034c2968297079611542cc413d8ede007c4f28b8913de0d3ca0d40d380f60b442d0810701a6120465c813d0b021d643b2879b022a1a0424080e5089a09dcc1a8cdd2242335a09ec481197213e408a80e5089a09dc094ce5b01de39aa08ac3df0979034e393861881871c9c00c801d02720cac29c84f90aea000c65c81010076103c041840b000d01de2d087270ede326403b81d7002e05fc14e85ef02b210a401483f701a501ee083876f003e0efc2a983170a9a04a408a8013091e11bc03a8c99028613ac090813d00ee2004357871d249a1634aa3845d0a0614cc061841d026601ec0144143829e11ea03dc32b010610aa03bc4272c9501d60888123003e04a42a984f70a4e1dbc357871d0b1a603c43f887d110201ec03b807501ce23e40a8813d803e04a419f81850d7a032c3a74115803e154c2a68107062e1dbc2d585892fba1a8c2d6889d249a0454092817b0b4204b6270846e824b053c2bf82c313d50456088980f02461aba083c31b05560f6c0da80d881ff163463f40e98dce13c438a9223298a32f44718073293e107431d843d085503861cf92bb0a71031600b80c4803f005400f84e5159903662768012803f005c07f801f21d2041a00fc11507ba03fc0748a6301c2) (q (ReplayFast.packedGroup 6 0x9d4141803b01e600c406180f50d761afc157918e81eb3eec3628fb4818707d411682b51efa3d8440b8f6e80db005426c84eb01e201bc01784e500da03cc0188f8f0d763e34ac8807d055e3dd2036c01509b213ac078806f005e139402590691cd61aec03690672b2217fc8298eb900fa0aa45e381bb0c4a0f2c0b9406f85a20b24369406d8d861aec833959120a601b4b009045055201f2036c37f20c607d411f8140809700bc00a804b0d861aec35f9065050641e2025c02f002a41ec36586c520d20a0c83e4031805e005427580f109ca03d4018806d00de435403a8ecf237e56448e4804b2376030c1d89131148607f410991590bb205b2061d1bb03ea0a1452191308097005427284ed09b218242518dfd009616bc0b592b880df005401d827f04560a0c0fa827500de1b14172406fa28645c440b919280db129400a84eb09b2139407a80c306fe43548e4806f1d9e0dfc8dd8399072a09e48988a4303ea58040369159056207e48d991a50f821d1c316406f9d9e45ec0d7806f22b20a9c03640c386fe0a0c8dd8285226217f4c70403181ea00bc00a84eb01e2139426c86bb0d7e00c4ac881430506051411980c2828b56440a24143ab2203c401d8143028b45e4157807c8287564407896010187446403ec01719f500c60788015006200ec03e807506fe01b4b0083c080db33ec0b781ec806303c4018807504660ddc12383c11a16468c3698361155500c60fa822b048a09d48b68145231d00be00a84eb09b2139401780c3006203d407781430d761afc0369021094a4032036c0f1028e00ec8058fdb1cb60dfc1ca85ff00da283467d85ef262e0104043814992d60e7a0a3c1f5028e402c1bf823f2012290c7f7414783ea08ac13b82451fee3ffc0a2c61b22c5050e07780f5002a403c01d822b046e07d41228ff91fe2408c3628817204e09dc8004031802a00bc06184e500623f4c07d9069007608dc0fa8245208241ec36285f120fa078413b864a8063005401780c30d861aec35f803120f212948334031802a1afc36184eb005e030c27280310076419473585ff00da41147e4837f20c600dc0a1903d04f6414c3328099055263c20a1c5fd31bd00c60fa803120ca0dfc11f90630283290c81e403183ea0054115823704ee0914325903f1f9e050c825402f802a03e407983910cfa00ec35d86bf03ea3f447e78277050208b431f8fc31f8a00bc01881c2818700540a086bb0d7e051407783cf1e423c7c01d8277050208b40fa80c31e26205c78a4145802a1afc35d854309ca3cbc7878f371e6a00ec13b8281045a07d40618f291e56050e154825e82833c8c0778f38827b1aec79b412d8da60ea468641198b02152c0778e3e81873c5c0778f2c816b4e1406180b503ad041e9d38323263503de57b86ed19f62e7cbda8e0081b313ac10440d18872031614b800681030fcc00a402b824a005c0158644807f1b2c00a4033ae62020486c803301f63fb400b803f21b203f47ab802b047e091c4c9909d2af2441c0d885fd007a204c43880c5071e1082062c4df09d21b82055c58b04c5020600a973109d613b427280ab018a4454362910f01a209fc84e85f7094a034413f909d0dc23d5c079903b104a00ec859950106ee090c02c8e0d21e60d8404040d19fda03e42528f56818b13ac27284ed2e6213640558dfd08821a0414082770506137484e90c502ee062c12980f9006a077c25e8f570fc64dcc25298d72512095ca4e910e8157005c2d086131fda094c0d080f92ef63d5a046c1af0946098a03dc32b073e001a031c3b3070a5cec00940498656001a01fc199002900ce01f802b0012005c01982c509be2f8201fc02b0012005c09281e5058a5f042718be08067137c379402b805603f401580ab00660c2403d803f00260bf42e693ea807f01ec019802b01560bf4ae540338056018c0198201042e4292019c02b00c6428410290c8805700fc019807b005606bc302801503ea01f446e86c900921cfc86c403f807e00ac03190ad21a607fc8764049806601240fa807b005606bc302801500fa187c1bc837f11ba1cac01f80630d92432c85090b52192435c867859b0cc617cc3ba86ef0d1a420c45e8303106e572c4d190c6807f01ec01581af002a00cc0fa803f0e8e088c03ec26b21aa1b24888403f80f600ac0d78015006607d401f8223139d00fe015807d006500ae00a82cf03ea00ac1d8808d009200fc01985ff1d124324021839521b21d1c1cd8652808713ac00a402b809201ec131804303ea00aa024c0491e8902febde801280f7018c03d80bf04f2031478880fb1e89031603d8063017e09e406290a101ee3f62062c20100f6018c05f827905d902fe2b380ab815607ec10090908157018c8a790a080f701ec01981f5015602fc062874701a2424421b837f219e00f42fe85df102621c4210859b092656447ed40d183ea00cc05f807b015603143a381f7002a1b0c364909b2cce4262062c08d286e424a05fc07b00c616ea055c07b00c616ec019807b011a018c8528747214207d40559667002a1b0c85740ab80c6428485680a58d920052046c063011a4284105908e811b07fc0fc9090810b457c25e407d8e8e050400a407b83ea02aa031c03300c600cc31281f525823ae2031c62503ea582a024c2cf002900ce0fa80330092083403d915100fa) (ReplayFast.packedGroup 6 0x543648f9f050a3d74034848909460b3c2758a431f3501a67c180150d923e7c2ff80691f4902963c48fa4811b3e0c07d8f1a80d344743c48f8301f63c6c046828500d102367c180fb1e363e8c7cb8f5d0bf602942ff9591002a0b3c16884eb09ca290c4078f9b0ede023488e40a59f0601a60528f9e80af187c7d1805700d2032400b8131290e495a064c069002a13947d180571f3e3e5c3ba8f5d0192029c7bb920911824a2425392e881933e8c02b8fa51c9a3c6c09880ef0f423cc43cc879d04ce0574b304057802a393402b8f7705060a0478d8f5d006a0f8c40980bd89ca1302055cf311eee4c3c7d04069847200ea033c15700ce067c0b8805d037a01a409a8137021214c40d992750b3101f6026801300ba06f4034813503b61662033c05d00d204d42c5404d80ba01a409a858b0702017402680690a6a02cc25f405d80ba019c009405d809a01a409a938b00b9019e033807c810b005c34f407d823e0134034901507fa06dc01d8069023e013480a83fd037204c40db85e5037e01f40428243048a0c4c1fd878905d10216034811f009a40541fe807d024606e409881b70bc2174c0df804d00d2021434f85090f12311c12080c8810b055c2d0847d17be064c1c5407d809a01a409a813f00bb0fe480a8598809b017416d804c80bb0174033c16f07f206fc033404d809a0bca02ec04d037a06d4179404d80d204d409b81090a6201340df80d70326166422a81b301790136026800100d2013409f80d70326055c2d083f900ba02f403e808501560e0c0ed801281574b9480f4085a0da466c076901680fb01a4026813f01ae064c0ab85a107f2017405e82770109017609f853107fa013c0208113000201f409e805c80fb19ec13b833907410136034852b0a6e01f40ab819f02de02ac02685310a6a0a240278417020e1152026d4bb02ae01f40cf80ab051205bc2d080690a620ff40268263030219ea055c06900fa055c0cf81a702de1684298803b015609dc95b9831020a041e3cc802e820b0e7400980e30d4614c4965814d0bb617741fe83f500820322055c15700fa067c0b780858b4201a429b85350a6214ac0ab84ab072e013c22a83a1082e19ec0dc813080fb01a40c980d7037a019a034d39f00d201f4c6b939f243e01a4020972b00fa08ec02f816f015501f603e8105010901f69cf806900be01048e9921f2e5601f40b8816f2f4e055c1bb83e5048a08fc20586a30512098c14880e307a602b433985c30ef904169cf806900be010490f972b02de089411580aa810b0214034939f008213ba042d39f00d2048cbd38111010a041408d80150082112c26c84ed1609041662389212fca2472042c1112f4e01a4039939f00825cac12582bd00be00542768105010a046c225802929760bca042c01509da0444bd3921f00d201cc15e8105273e05bc0b8807d0082017c8e98015068a048c0ab8085311216fc09886812182131c30483250d461054c8086df0026136470b8e1d0a821d6c4414085808202142254105a716640c37a8013138e0d4c1da85e2810b107c27d810b010a04c486084c70932050a042c5f507420212064c209020a0a941c2838305ae45fa034c07d0246487c0b8816f2f4e4e7c0ab80690aee032414485f504c608d43c2860b2572072c0a240c9a73e17d40f381312f4e1e143cc87650ed21a8c3378577002a00ec1bd83fb07ea093c06483cb0c120362064c37b0c5e18c40478741225901a608d811f00fa048c90f816f2f4e4e7c064810700d206e40de813080d34e7cbd3921f024601f408f811b0192041c0b7844b0076072c098858b00d2053c351814d06f6009c2ee8477049d053e9cf80ad243e05c40ab81c5060e0e8433d852f074d041e140803b020e112c0a786a306f60fea0a7c1bf002a1a143c484f32da6090c06c4107807644d40a786a3029a0dec083414f84fa0bca064c0150236047c03e8123243e05c40b797a7273e055c144844b029e054413180ad27ee0e8406482f505fe5dfc029883d057e10b4071840f0566187c0a6415181520054181964104f6004c0e580530b963dd407c8ffc829f08d414880ad061e59043c99237029b25843514085816602120a2c7650d4615dc64b8397009e1824207843904ba188406241438d4606a43cb414181f2406209ec1410f5501f608f939f243e05bc0ab817100fa046c09e8013027e112c0b2413d870204f477e8143203a12241c69189060e0c0c9008263029a44ea09ec381091204f480f8145231a0e1c8ec830706064814131913f029b17ec0a3c4a703c105167808143815a19ea09ec381028602b40a2813d0cf50516056810b087e0bfc034834b0cf5050e1c18385091204fc8019183060e042c1819195225617ec01a81c910261f9405c80930052017c07c8f7e827f06fc0de938b00260e3409f8141870a0e0c8c1413f837e06f49c580130f560e3203ed7a7273e01f408d80f5089504f677083831e0103d600a838f09da28a2079c3f5081610ecacf40c3a02203e47c8407daf4e0bca036c1210a9e10e202cc2fb23d1012e13a827f04f900c600a84eb09b21394078802f00da00ec141827504fe01f4018804b094a08b412180c30f8a03cc83e904f208241c402c85f7027e05bc81540f38d764164154904c818704f479c4031802a136427284eb01e200bc036807d04fe)))) (q (q (ReplayFast.packedGroup 6 0x18dc193943480730b6c2c986a70aba0b7c278858d0eb64e142e3845d0dce14fc43e87f701fd004600b82db0b26005400981cb002200e401e8a750ffe4e1458d403d839606e403c835d0016021cb95839f038e0a0401e4039802a0b440098b351512609c9c28c4880230054168801705b6164c00981cb0752004401f803907e20fb41dc938514b60d84599403f95020df4596403990be4d8c926885d07521d6c00b858d0f021a0419b84ad08f611d4088851f0a0a150452d401187520054168801705b6072c00893850752005401c82cd0fb229ca01cca6d0ffe2c32008c07906ba4674005827f2e564064077906e8013072c00b800900a21844008825d006a004c001803f035a14540ab843908f60c24187804d032a1c6c01c403f8502199a01cc753082214e2008c1cb002e00d40098039007e0a0413980510c22295c113861100a2295c00181b906120c3c181812308720e5c19b8cb908aa05f423f80cd035a0cac02e8195015e01c41a080070a521b741c981e909aa002c0a0863f00220e1c809403f8396005c004c039001206b40ab847b00fa065c2d2403983961b04028808700060d141cf86110372295c01c803d895a11fc1e6403983720c941e64037843e208439b4035806e00d43b48003002e12cc0ae8bdf01d6590442585a4806f1da401b40358ed200d401bc27f050209cc19b83a5060612ca01ac1cb0d8201440438003068a0dfc03d8769000612cc0ae964125961e9403a401b86160c249e1401987ae004a008c0f9001700fc0f3801500363e7c034800b01923e62005c00b1f463e5c00d8f9f0eea3d742fd803f007607d4974880f102221647d283af07020e141dc83b71eee029c91b915f049e006400883510f3207145ae401b802a00fc13b8f771eba002c7d185fb05063c6c01a81c909ca03b2005c01b1eee00fc13a80a51f3e3c6c24a803d0702006c7bb803f04e63d7401c8f3d006e20543eb88130fca20443f782751e3600d40528f9f00c602e40058095250e3cc427e915f1f423af41888fa500ae3e7201ec01b1eee00fc13a8f1b014a3e7c24a8f97014a3e7c01b881110b2006c7bb803f04e63d7401c8f3d075e1de43b988150fae204c3f287ef04ea3c6c01a85f70dbe392c72780b90016026c04b9287022e222c2a088810a0662a420e80d7014e3e8201cc03710261f94405883700363ddc01f82731eba09d478d803500c600e4306850f093e1d5c18384891f2602e4005803d07020bac367870f040e06a41f080c4807b006c7bb803f04ea3c6c1398f5d006a00dc40987e500721d5c24480b9012a3cc404980630a1e20543eb80a5007a3e7a01cc111006e20543eb881310e21f944088859101620dc00d8f77007e09cc7ae82751e3600d40528f9f00c61b7c7cb8e4b1c9e3e6c21a8ebb084a02e427e80930016026c04b80951e620c1c7c98039070200f68af82711f425c8c75e8fa50e7e3e7201cc2eb075e1b543bc97010a7900de00d8f77007e09cc7ae82751e3600d40528f9f0bee072200dc0a51f3e018c12a8663006e3d742fb803d0036209c41692890fae219c79e850f0eae122434598a90d8a3e847d28f9d0e7e5c8c01c401b813200dc0528f9f04aa027c408808d0196027439992d5015662bc7b48f99095e0e0419d801b060e24e204fc0a51f3e00dc7ae8867060e3cf2046cf311f2e00fc04f8385011a3e6204fc85904aa029401b8131016e3e7c7cb803f057a392c72798af013e02841d787730ef25ba44464099814a3e7c01b8f5d04aa3e5c01f8f93070e5c3c00998af073a033c798808d815e3d2201ec0a51f3e3e6c24880371eba3e6c01e80a51f3e17dc33187db09d6638202bc73f24e100de052803f04fe015c7cd8435006d015e04680a51f3e3e5c01f827f1e36183c33180510eae3cf494a8056811b0c1424480371f3601440528f9f1f2e00fc13f8f1b0c1e198c0824037814a3e7c7cb803f04fe3c6c04c8037251e1f844118305011a62ba052c03f050200fc05282771eed02967ae860700c600fc7cb82831e3600d404c80a51f260e1c18e81031e7a02f40ef84890d3e1d5c32e8f9b0452098205ec7e30fc24a2441189ad039102967ae860700c602f40528f5d1f3a17c401f82831e361a7c2448146817b00fc7cb82831e36026432e866d1f4202f47b481071f3a0424405882304c2486c1c092eb1f31042625384fe820f00fc0839312817b19b47d08015007e0a0c78d80991d5e02f441541078e7e3e92052c03f1eba0a0c78d809904aa181c03180390bae1a7c7d0862509123da40ef92a71d5d018e0528062820b0c3c7c992951e79018e7cf80631f3a1b1400a40639f4a1cfc3c48fa51f3e041400a8f970d763e843d080a71f32018c7bb4105802a00fc11c822300d31aec7d0403f807e01a47d08f830d86005206bcf9d1f36114c104403f9f0600fc7ce4057860a3e4a01ccf5d1eee187c06b84971f4617ec034801500ae13ac27298e11f3603b41f18039006a3cf478d850d09425c62076cf97102620543f287d703be3c6c1418f9f0eea482206bcf771f2e3e4c1c38013073a03263d08fa4814f3d747cb8f9f0bee01a400a861f1c9a029c78d803503922044409885910e20324798915f015a0e041d78fa50eea1e742758fa31d7611647cd80df0846333a064c069014e03bc78d408d870e3e4a034c08d1f06) (q (ReplayFast.packedGroup 6 0x3401b8047011e05241fb95710835011e00b84fb0052020c029803b025100de01085dd270a009c008870f0046164c00b8481004a12b422a8579306209dc2e784d9025a01bcc5f8ed1078a0edc38b400d8542003424084168047008400b802280570084013801700060d34000806d01a1008e16d80e4804300840118593002e11f425480450a36474c3a74023802e164c23e84a900420114874828700da146c2d982db01be008c0ad879907be13e4965402189d600040908046800300840008017009600fa010c0210002004401b874700561a8a010c001004200dc3a38691047a090c2d08799002e06dc131845124ea029403a40378bfe168400080370c3e005c02581b708a20f2c026823d04c6027c03a404d806e19b42ff80170002012c0db83cd0c3e0f2c3d4845108aa103c99487430dba100c17e8262806f17fc0008011006e178404281b70097090c01d40378e5a17fc2d08011083200dc2bd857f0eca0f2c3b3847b09a20214254804f005606b40ca959f0c42142c02640378bfe0c941084021802a00041b680010bfe00dc010833300961d1c09f84008097000401b802106661c9cb33802b0e1900de39385ff000200443a5804b086e5dacb3381210846021405f87070e1a1a8c64b809a80431c9c2ff8001006e0084296862300d20dd47b240378bfe000401b86230882012c329874708860174209404b86da000201bc7270002008629c836d0002004401d80531da61d1c351966700550006010803b002a13ac000403182ae184c025847a8003005c000801108160ddc35182db006e03940288030806f000400886a30242005c2d0847d01221d3ca4384a90f3a1e6421384291712114404b4001802a13642768059012600440008037007b1ae41d48e1c806f005c0108095006e024c033801509d600ec04c813106ee0f9420585a1002211f404884a9007a109c2148423171211441e680979176333c1e1408b808217ba033c01509d613642768059012600443a786b90d6e387202cc5a100ce0052010c015004201642d0806789d61d7a02cc0590042005400b806705a20b24276835480cf13ac061837f006617bc02581ac80b3008400b8e0301f609b2010c0b50bfe16840088017006e06dc1e6802104c6000c10a94bb00b2325c2f784d1270602a404b85a50096022a010c017036e02d42ff85a1012609ec010802b08a200f40574021817a02dc05a809300221a8c39f801704f600dc2d08221014a1d3401080b103420e442d08313035a04640d983db00cd02f62d08017016e12a400a84eb06fd02de0438092815316c43a286a2812f05242cc4095a072018a049c015012601d630f85a1002e00dc03a805108fa02a404a409389d6024401880e50126025c025c19700f9004607185490b3e038c05b804b066e05fc25681790aea018c098801106ae01f205cc121085d02de07180b5802e00fa009c265002500b6016801281670c6400940af87020b9a055d2ab002502a61468012814f324c00940a587020402050c3812ff500960128012813f0e0469a409d8702139a04dc3810e0902661c09878812f12d40094095a456004a049c4b3002502361c08f6a810f0e040594081ab02004a03fd427002501e63b4801280eb0574009407185f2004a035c2f70025016e778805b070e3b5a034d59f06f1018e001876a80bb187c9d34051804e177430f8477274e014425540598ada15d42544057824210aa01fc03f0955014600181308073097401c404d81e60e4a021c429041100fe0018290807b187c3cc87a3027e0f2a01cc6a3006500ae021802a806f168400b8325035500d61cf91d28057005c16d809101ca00c200dc603000d00460d68bde801b0a8429c818f0b01002603e81ac800700240ee800280170f64009400380160024a78861100a2003419691eb060a2e3c0918a57000606e41d680110036001c29a832b021e0f2200dc5b30396021cb95839f0e4e1e7426a803b00ea0a140e340118c22014452b800929e200341968b8f024601ac0e580030822621c01d81cb044606e400885390642135402c80148023072c29b973e80170024a78861100a2003419691eb0df20c145c78a570396000c0dc801102ae057c069828504f209fc33580bb026a0cac20b801b005601d43cf837f2b021c9c00984d5001603f48cb402bae7e020200dc6750c4e0e4a008c00929e21844028800d039606b4baf827f005500260288611006a002403680110612006c21c803703960c2c3488017093611ec2c88c990afa02d201bc0090b261844028806d0022006c21c875f0612000c0dc873b0e8e01ec00b83c880230024008801701c6164c222833722b61ab2008c0090086058c213861100a201b401a80130396000c0dc841d002e0b6c0088039006e18e42e2865b0a821d6c0aa9385007e1744366807f10020cfa01bc41d0372014401a80130012010c21380170006184403680110072164c00a81cb03820b3c03c8037007a013419b8397095a11ec23f830f060610143a9871907c20e4a026c0170c220144004806d0b2600d400981cb000606e413d8281064a10140268f750b4a02a41c38ccf1f020c0c1e4404d80a2000c043806101c100f600a803f009900de03c82cf06c618dc2a6803d0a4200da026c4d90db100fe3a7847d08825cac08a8951000d00f603c82cf06c6) (ReplayFast.packedGroup 5 0x400a84eb02421a6c9c281a70b2e1c9c220803b0582001403b801100ae001c16980030ee1005e00a800109d6048434d84e50d062ea458097b51a09004e00080150e4e003427684eb09ca0c5422080131c1e168c3ae94851c1a008461680192812605c35a801702724c9c99486a48033000400a86e107b600643ff8ba2804300841ed81ac804713d40514021802a00043ae85a309d60c5422080f50e4e605c00b813907ca0f7c27c8539026e06b200bc0010a4a14ac0d681571e4d004e000801509da1394275831519fe110437080f50e4e1dbc00b801300420ea4b5b8ba3026e0f6c8f78ef1023a1a8a010c4410e4e01e405f80b3003202ac01286b50d6606a41ba837700e201ac1c992b3085e0f9c0144013800233fc00986e0802f0054000876f09da139467f86e101ea005c009c3b3076e004a00fc57b0111005e00a800109ca13b467f803b00fe005400084e509da1b8416883a92d6e46a41ed8ba2800b005400084eb088204840608005003e497405140118082007a006c0150002139427684eb024a1b8407a83150066003420494851746383467f97b515f500362468015000213ac09286a30e3606a418a844101ea13b42728cff001a02240788575090a0ab2006c0150002139427684eb024a383c37080f5062a1e840b08ba32d6e2bec00997b306a63532005c0bb082e13ec33540098352020c0244001802a005c00084eb005e024401880e48003005c008800d0042000435187a10f3a002c031803b26e6090400b85a101aa0024020807d05c2062c26881a1026212a42bc8153050e097401a9571083e5962004c01700120352005c017007e0a1c0db800d00021e8401080d5008201f40d682e10c821344131806100ca15e439e40018042003400b800100163a1c81286cb2022018c9b982771fe608c47fd9003102e3f5401980310359002e01980ef09da13ac26c800d002e00440d680d5006201f43a79075007a002a010c0230042003400b80d48047000400180d88043003400b80010022008401186a303520154062834c804700040108209009e109c1f5800d002e168401185db069a0314292802700fa055c01687a3085a02340984027802e03940d682528047000410483eb00221d3c2208031000e06b401c4021802e000409180d9009e10e43048e79004d00362758021001a0004104842700550086006800109d6010a006c017001a0114045400d8042005c000800d09ea31bc354854f0f3a008c21384ab01b64e9a006c001001a008400b84ab274e18a427580b8804716c401a400d8046008401385db0b26005c001806d08720d342d985b5083e175431387a10f32))) (q (ReplayFast.packedGroup 4 0x4842d9800f0f3a02240788483090a037c4b5805f0036015a007c001002a1cac00681a709d6048434d80050b2e16cc00884410006004c00c800f003a007c09785750a7201ec1cf812700ae028c30183df014e005400084e5013a005c3758a69175220345b2401f8002003c667805f0045006600a859709d604842d9872b001a069c002869b0022004c3cc84410006006409780df015a056c0128581013a028402d4019802a0004a4c84e50aea41fc29c812702760434040809d010e005c3758ba916aa0ea414c4017800200542728155030e200c073885d002e15bc58092851551005e00a80010b521394beb86830dca359c1ad80e90de1004e00f87ae8023005427587a10f3e005a001c015001a13ac27287270026165c0d38121270a1a6c2d980050022000c3d08017811212dc0784011802a00043748ba71c2a2bfc168837d00fd000e00a8001002600340d3800309ca005c00886eb14d22d541b0836d00fe0ea41db91da802300540008013001a069c00b84e5002215bc55496b700fd004600a8001002600340d3859709d6048400b9385000a1104001872709ca004436d838900fe4f94400924d026652a433580770222048cc0786f080230054168982700fd001600a800109b2139407b4003802a00040099385001a069c26c84e501ee) (q (ReplayFast.packedGroup 2 0xddc004842f000e0114039800b0296178c2a08111018e1bc2007c01500020014001800d09ca069c9c28d510dd22e9c57f83532f66340a002c01500021cac00184ed09ca00143708d4d15f617ac16887150256153467f8e09077607cc430824905c64f8436f822e800b0054275872b001a069c00284410b2e) (ReplayFast.packedGroup 1 0x150002000c00684ed09d61394002800f062a03d43708d4d15f606b4706844105a20d4c095815703521c6c67f83bb125203744308c2d27c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40280 : (runProg 6 (evenMask 217) (s40280,get4 s40280 0) p40280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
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
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h64 h76 h78 h87 h90 h94 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z6968,(R u1 Z3 1)⟩,⟨Z995,(R Z4574 u120 120),(R (R Z7796 u64 64) u94 94),Z995⟩,⟨Z1669,Z5363,Z1669,Z1669⟩,⟨(R u113 Z2550 113),Z5820,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z165,Z3710,(R Z7174 u16 16),Z165⟩,⟨Z1134,(R Z4946 u76 76),Z1134,Z1134⟩,⟨(R u109 Z1925 109),(R Z5465 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,Z6226,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z411 1),(R Z4054 u76 76),(R Z7374 u16 16),(R u1 Z411 1)⟩,⟨(R u90 Z1337 90),(R Z5034 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2175,(R (R Z5562 u87 87) u120 120),Z2175,Z2175⟩,⟨Z2986,(R Z6626 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R Z4334 u22 22),Z7584,(R (R u78 Z723 78) u94 94)⟩,⟨Z1466,Z5266,Z1466,Z1466⟩,⟨(R (R u109 Z2328 109) u111 111),Z5720,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3182 u64 64),Z6818,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3515,Z7027,(R u65 Z28 65)⟩,⟨Z1016,Z4616,Z1016,Z1016⟩,⟨Z1754,Z5384,Z1754,Z1754⟩,⟨(R u113 Z2603 113),(R Z5848 u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,(R Z7308 u16 16),(R u1 Z213 1)⟩,⟨Z1156,(R (R Z4967 u76 76) u87 87),Z1156,Z1156⟩,⟨Z1987,(R (R Z5484 u22 22) u120 120),Z1987,Z1987⟩,⟨(R Z2782 u120 120),Z6358,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4102 u76 76),Z7406,(R u78 Z503 78)⟩,⟨Z1365,Z5196,Z1365,Z1365⟩,⟨(R u43 Z2224 43),Z5653,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z6727,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4376 u87 87),Z7647,(R Z775 u111 111)⟩,⟨(R Z1515 u94 94),Z5286,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5743 u120 120),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u127 Z3246 127),Z6845,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,Z7079,(R u65 Z63 65)⟩,⟨Z1032,Z4684,Z1032,Z1032⟩,⟨(R u107 Z1815 107),Z5409,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z5966 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z290 78),Z3813,(R Z7329 u16 16),(R u78 Z290 78)⟩,⟨(R u8 Z1207 8),(R Z4997 u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2046 u104 104) u111 111),(R Z5521 u87 87),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z2847,(R Z6446 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z585,Z4224,Z7480,Z585⟩,⟨Z1404,(R Z5214 u22 22),Z1404,Z1404⟩,⟨(R u43 Z2246 43),Z5674,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3090,(R Z6765 u16 16),Z3090,Z3090⟩⟩,⟨⟨Z883,Z4484,(R Z7681 u64 64),Z883⟩,⟨Z1583,(R (R Z5313 u22 22) u87 87),Z1583,Z1583⟩,⟨(R u49 Z2492 49),(R Z5764 u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3309,(R Z6885 u16 16),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7110,(R u65 Z116 65)⟩,⟨(R Z1067 u22 22),(R Z4925 u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1877,(R Z5445 u22 22),Z1877,Z1877⟩,⟨(R u49 Z2687 49),(R Z6066 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3854,(R Z7348 u16 16),(R Z348 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5016 u76 76),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u40 Z2063 40),(R Z5542 u87 87),(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨Z2947,(R Z6530 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u109 Z659 109),Z4293,(R Z7531 u94 94),(R u109 Z659 109)⟩,⟨Z1432,Z5248,Z1432,Z1432⟩,⟨(R u45 Z2300 45),(R Z5698 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3139 109),Z6790,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z960,Z4524,(R Z7739 u94 94),Z960⟩,⟨Z1626,(R Z5332 u87 87),Z1626,Z1626⟩,⟨(R u113 Z2517 113),Z5793,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3372,(R (R Z6923 u16 16) u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,Z6975,(R u1 Z9 1)⟩,⟨Z999,Z4592,(R Z7829 u64 64),Z999⟩,⟨(R Z1673 u94 94),Z5368,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2554 113),Z5826,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3719,(R Z7184 u16 16),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1143 u94 94),(R Z4950 u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1943,(R (R Z5469 u22 22) u120 120),Z1943,Z1943⟩,⟨(R Z2756 u22 22),(R Z6246 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4068 u76 76) u87 87),(R Z7388 u16 16),(R u65 Z434 65)⟩,⟨(R u90 Z1347 90),(R Z5042 u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2179,(R (R Z5568 u87 87) u120 120),Z2179,Z2179⟩,⟨(R u90 Z2990 90),Z6682,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4348 u22 22),(R (R Z7604 u64 64) u94 94),(R Z748 u16 16)⟩,⟨Z1472,Z5272,Z1472,Z1472⟩,⟨(R u45 Z2332 45),Z5726,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,Z6822,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R Z7033 u64 64),(R u65 Z34 65)⟩,⟨Z1020,Z4630,Z1020,Z1020⟩,⟨Z1769,Z5388,Z1769,Z1769⟩,⟨(R u113 Z2613 113),(R Z5857 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z7312 u16 16),(R u65 Z227 65)⟩,⟨Z1161,(R (R Z4971 u76 76) u87 87),Z1161,Z1161⟩,⟨(R Z1991 u104 104),(R (R Z5490 u22 22) u120 120),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R Z2786 u120 120),Z6386,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4112 u76 76),Z7415,(R u43 Z519 43)⟩,⟨Z1383,Z5200,Z1383,Z1383⟩,⟨(R u107 Z2229 107),Z5658,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),Z6733,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z813,(R Z4392 u87 87),(R Z7652 u94 94),Z813⟩,⟨Z1523,Z5290,Z1523,Z1523⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5748 u120 120),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z6849 u94 94),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R Z7086 u94 94),(R u65 Z67 65)⟩,⟨Z1036,Z4698,Z1036,Z1036⟩,⟨Z1837,Z5415,Z1837,Z1837⟩,⟨Z2668,Z5986,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u72 72),Z3818,(R Z7333 u16 16),(R Z296 u72 72)⟩,⟨(R u8 Z1211 8),(R Z5002 u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 Z2051 40),(R Z5527 u87 87),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2856 40),Z6462,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z589,Z4236,Z7493,Z589⟩,⟨Z1410,(R Z5219 u22 22),Z1410,Z1410⟩,⟨(R u43 Z2250 43),Z5678,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3097,(R Z6769 u16 16),Z3097,Z3097⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4496,(R Z7686 u64 64),(R (R Z908 u22 22) u26 26)⟩,⟨Z1599,(R Z5318 u22 22),Z1599,Z1599⟩,⟨(R u49 Z2505 49),Z5769,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7115,(R u65 Z126 65)⟩,⟨(R Z1089 u87 87),(R Z4929 u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1884 u104 104),(R (R Z5450 u22 22) u120 120),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u49 Z2700 49),Z6118,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3861,(R Z7355 u16 16),(R Z352 u87 87)⟩,⟨(R Z1278 u26 26),(R Z5021 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z5546 u87 87),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨Z2960,Z6554,Z2960,Z2960⟩⟩,⟨⟨(R u78 Z698 78),(R Z4298 u120 120),(R Z7545 u64 64),(R u78 Z698 78)⟩,⟨(R Z1437 u26 26),Z5253,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2311 45),(R Z5703 u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z6796,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z982,Z4536,Z7763,Z982⟩,⟨(R Z1646 u16 16),(R Z5337 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2522,Z5799,Z2522,Z2522⟩,⟨Z3395,(R Z6929 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z6981 u64 64),(R u65 Z20 65)⟩,⟨Z1003,Z4600,(R Z7847 u64 64),Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5373,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z5832 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3735,(R Z7295 u16 16),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1147 u94 94),(R (R Z4956 u22 22) u76 76),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u40 Z1955 40),(R Z5474 u22 22),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2768,(R Z6282 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z459,(R Z4080 u76 76),(R Z7392 u16 16),Z459⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5047 u76 76) u120 120),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2202,(R (R Z5573 u87 87) u120 120),Z2202,Z2202⟩,⟨Z2999,(R Z6715 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z752,(R (R Z4353 u22 22) u120 120),Z7624,Z752⟩,⟨Z1490,Z5277,Z1490,Z1490⟩,⟨(R u109 Z2356 109),Z5730,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3208 u94 94),(R Z6828 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R Z7056 u16 16),(R u1 Z39 1)⟩,⟨Z1024,Z4644,Z1024,Z1024⟩,⟨Z1774,Z5394,Z1774,Z1774⟩,⟨Z2626,(R Z5864 u120 120),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R Z7318 u16 16),(R u65 Z237 65)⟩,⟨Z1165,(R (R (R Z4975 u76 76) u87 87) u120 120),Z1165,Z1165⟩,⟨(R Z1995 u104 104),(R Z5496 u22 22),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2810,Z6410,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z551 107),(R Z4194 u22 22),Z7431,(R u107 Z551 107)⟩,⟨Z1391,(R Z5204 u120 120),Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z5663,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3074 u64 64),Z6738,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4406 u87 87) u120 120),Z7662,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5299 u120 120),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2480,Z5755,Z2480,Z2480⟩,⟨(R u127 Z3291 127),Z6858,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R Z7094 u64 64),(R u65 Z71 65)⟩,⟨Z1040,(R Z4710 u120 120),Z1040,Z1040⟩,⟨Z1847,(R (R Z5423 u22 22) u87 87),Z1847,Z1847⟩,⟨(R Z2675 u120 120),(R Z5994 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u8 Z305 8),Z3828,(R Z7338 u16 16),(R u8 Z305 8)⟩,⟨(R u8 Z1221 8),(R Z5006 u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 Z2055 40),(R Z5532 u87 87),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u49 Z2902 49),Z6486,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z631 45),Z4248,(R Z7503 u94 94),(R u45 Z631 45)⟩,⟨Z1418,(R Z5225 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2270 107),Z5684,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3101,(R Z6775 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u90 Z926 90),Z4508,(R (R Z7704 u64 64) u94 94),(R u90 Z926 90)⟩,⟨(R u127 Z1605 127),(R Z5322 u22 22),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2509 113),(R Z5779 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z7134,Z139⟩,⟨(R Z1094 u87 87),(R (R Z4933 u76 76) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1888 u104 104),(R Z5455 u22 22),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6134 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3868,(R Z7360 u16 16),(R u8 Z359 8)⟩,⟨(R u90 Z1284 90),(R (R Z5025 u76 76) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5552 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2973,(R Z6570 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4313 u22 22) u87 87),Z7561,(R u78 Z710 78)⟩,⟨Z1444,Z5258,Z1444,Z1444⟩,⟨(R u109 Z2316 109),Z5710,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3165,Z6804,Z3165,Z3165⟩⟩,⟨⟨Z986,Z4554,(R Z7777 u94 94),Z986⟩,⟨(R (R Z1651 u16 16) u64 64),Z5354,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z5807 u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3418,Z6943,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z6992 u94 94),(R u65 Z24 65)⟩,⟨Z1007,(R Z4608 u120 120),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5377,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z5843 u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R Z7303 u16 16),(R u1 Z200 1)⟩,⟨Z1152,(R (R Z4961 u22 22) u76 76),Z1152,Z1152⟩,⟨Z1975,(R Z5478 u22 22),Z1975,Z1975⟩,⟨Z2778,(R (R Z6291 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4092 u76 76),(R (R Z7397 u16 16) u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5052 u76 76) u120 120),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2211 43),(R Z5579 u87 87),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3028 107),Z6719,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z767,(R Z4358 u22 22),Z7635,Z767⟩,⟨Z1507,(R Z5281 u120 120),Z1507,Z1507⟩,⟨(R u109 Z2360 109),Z5738,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u127 Z3239 127),Z6840,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R Z7065 u16 16),(R u1 Z43 1)⟩,⟨Z1028,Z4668,Z1028,Z1028⟩,⟨Z1781,Z5403,Z1781,Z1781⟩,⟨Z2647,Z5903,Z2647,Z2647⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3800,(R Z7322 u16 16),(R (R Z272 u14 14) u22 22)⟩,⟨Z1172,(R Z4992 u76 76),Z1172,Z1172⟩,⟨Z2038,(R Z5501 u22 22),Z2038,Z2038⟩,⟨Z2841,Z6430,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z558 107),Z4208,Z7445,(R u107 Z558 107)⟩,⟨Z1395,(R Z5210 u22 22),Z1395,Z1395⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5668 u120 120),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3078 u64 64),Z6745,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,Z7668,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,Z5305,Z1575,Z1575⟩,⟨(R (R Z2485 u104 104) u111 111),Z5759,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,⟨(R u127 Z3297 127),(R Z6877 u64 64),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,Z7103,(R u1 Z91 1)⟩,⟨Z1057,Z4724,Z1057,Z1057⟩,⟨(R u40 Z1856 40),(R (R Z5428 u22 22) u87 87),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R Z2679 u120 120),Z6050,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z320,Z3843,(R (R Z7342 u16 16) u64 64),Z320⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5010 u76 76),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z5537 u87 87),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨(R u113 Z2934 113),Z6506,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4268,Z7509,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1422,(R (R Z5231 u87 87) u120 120),Z1422,Z1422⟩,⟨(R u107 Z2276 107),Z5693,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3105,Z6779,Z3105,Z3105⟩⟩,⟨⟨Z941,Z4516,(R Z7711 u64 64),Z941⟩,⟨(R u127 Z1614 127),(R Z5328 u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2513 113),Z5789,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R Z6918 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3665,Z7163,(R u8 Z158 8)⟩,⟨Z1127,(R (R Z4938 u76 76) u87 87),Z1127,Z1127⟩,⟨(R u45 Z1904 45),(R (R Z5460 u22 22) u120 120),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),Z6182,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z3876,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1293,(R Z5030 u76 76),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5557 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2982 90),(R Z6590 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4324 u22 22),Z7573,(R u78 Z719 78)⟩,⟨(R u90 Z1452 90),Z5262,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2324 109),Z5714,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3178,Z6810,Z3178,Z3178⟩⟩,⟨⟨Z991,Z4564,(R (R Z7790 u64 64) u94 94),Z991⟩,⟨Z1659,Z5358,Z1659,Z1659⟩,⟨(R u49 Z2530 49),(R Z5812 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,Z6956,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R Z6970 u64 64),(R u1 Z4 1)⟩,⟨Z996,(R Z4576 u120 120),Z7798,Z996⟩,⟨Z1670,Z5364,Z1670,Z1670⟩,⟨(R u113 Z2551 113),Z5823,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z177,Z3713,(R Z7176 u16 16),Z177⟩,⟨Z1137,(R Z4947 u76 76),Z1137,Z1137⟩,⟨(R u109 Z1930 109),(R Z5466 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2736,(R Z6234 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z414 1),(R Z4056 u76 76),(R Z7375 u16 16),(R u1 Z414 1)⟩,⟨(R u90 Z1341 90),(R Z5036 u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2176,(R Z5563 u87 87),Z2176,Z2176⟩,⟨(R u90 Z2987 90),Z6638,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z724,(R Z4338 u22 22),(R Z7587 u64 64),Z724⟩,⟨Z1467,Z5268,Z1467,Z1467⟩,⟨Z2329,(R Z5721 u120 120),Z2329,Z2329⟩,⟨(R Z3184 u64 64),Z6819,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z7028,(R u65 Z29 65)⟩,⟨Z1017,Z4624,Z1017,Z1017⟩,⟨Z1755,Z5385,Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z5853 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7309 u16 16),(R u65 Z221 65)⟩,⟨Z1158,(R (R Z4968 u76 76) u87 87),Z1158,Z1158⟩,⟨Z1988,(R Z5485 u22 22),Z1988,Z1988⟩,⟨(R Z2783 u120 120),Z6362,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4104 u76 76),(R Z7410 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1371,Z5197,Z1371,Z1371⟩,⟨(R u43 Z2225 43),Z5654,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),Z6728,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4378 u87 87),Z7648,(R Z776 u111 111)⟩,⟨(R Z1516 u94 94),Z5287,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5744,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 Z3252 127),Z6846,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R Z7081 u64 64),(R u65 Z64 65)⟩,⟨Z1033,Z4688,Z1033,Z1033⟩,⟨(R u107 Z1818 107),Z5410,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,Z5974,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z291 78),Z3814,(R Z7330 u16 16),(R u78 Z291 78)⟩,⟨Z1208,(R (R Z4998 u76 76) u120 120),Z1208,Z1208⟩,⟨(R (R Z2047 u104 104) u111 111),(R Z5522 u87 87),(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R u40 Z2850 40),Z6450,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z586 u16 16),Z4228,Z7483,(R Z586 u16 16)⟩,⟨Z1407,(R Z5216 u22 22),Z1407,Z1407⟩,⟨(R u43 Z2247 43),Z5675,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3093,(R Z6766 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4488,Z7682,(R (R Z904 u22 22) u26 26)⟩,⟨Z1584,(R Z5315 u22 22),Z1584,Z1584⟩,⟨(R u49 Z2495 49),Z5765,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3316 u120 120),Z6886,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z7111,(R u65 Z117 65)⟩,⟨Z1076,(R Z4926 u76 76),Z1076,Z1076⟩,⟨Z1878,(R Z5446 u22 22),Z1878,Z1878⟩,⟨(R u49 Z2688 49),Z6074,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3858,(R (R Z7352 u16 16) u64 64),(R (R Z349 u72 72) u87 87)⟩,⟨Z1254,(R (R Z5017 u76 76) u120 120),Z1254,Z1254⟩,⟨(R u40 (R u8 Z2064 8) 40),(R Z5543 u87 87),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2949,(R Z6534 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u109 Z660 109),Z4294,(R Z7534 u94 94),(R u109 Z660 109)⟩,⟨Z1433,Z5249,Z1433,Z1433⟩,⟨(R u45 Z2301 45),Z5699,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3141 109),Z6793,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z970,Z4528,(R (R Z7740 u64 64) u94 94),Z970⟩,⟨Z1627,(R Z5334 u87 87),Z1627,Z1627⟩,⟨(R u113 Z2518 113),Z5796,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3375,(R Z6924 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z6977,(R u1 Z12 1)⟩,⟨Z1000,Z4594,(R Z7832 u64 64),Z1000⟩,⟨(R Z1674 u94 94),(R Z5369 u120 120),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2555 113),(R Z5828 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3722,(R (R Z7187 u16 16) u64 64),(R Z190 u72 72)⟩,⟨Z1144,(R (R (R Z4952 u22 22) u76 76) u87 87),Z1144,Z1144⟩,⟨(R u40 Z1944 40),(R Z5470 u22 22),(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨(R Z2757 u22 22),(R Z6254 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4074 u76 76),(R Z7389 u16 16),(R u65 Z440 65)⟩,⟨(R u90 Z1348 90),(R (R Z5043 u76 76) u120 120),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2196,(R Z5569 u87 87),Z2196,Z2196⟩,⟨(R u90 Z2991 90),Z6690,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4350 u22 22),Z7607,(R Z749 u16 16)⟩,⟨Z1473,(R Z5273 u120 120),Z1473,Z1473⟩,⟨(R u45 Z2334 45),Z5727,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3205,Z6824,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,Z7050,(R u1 Z36 1)⟩,⟨Z1021,Z4632,Z1021,Z1021⟩,⟨Z1770,Z5391,Z1770,Z1770⟩,⟨(R u113 Z2614 113),(R Z5858 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3769,(R Z7315 u16 16),(R u65 Z231 65)⟩,⟨Z1162,(R (R Z4972 u76 76) u87 87),Z1162,Z1162⟩,⟨(R Z1992 u104 104),(R Z5491 u22 22),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2787,Z6394,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z522 43),(R Z4116 u76 76),(R Z7422 u64 64),(R u43 Z522 43)⟩,⟨Z1384,Z5201,Z1384,Z1384⟩,⟨(R u107 Z2230 107),(R Z5659 u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3052,Z6734,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z819 78),(R Z4396 u87 87),(R Z7653 u94 94),(R u78 Z819 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5293,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨Z2435,Z5750,Z2435,Z2435⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z6851 u94 94),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3581,Z7090,(R u65 Z68 65)⟩,⟨Z1037,Z4700,Z1037,Z1037⟩,⟨Z1840,(R (R Z5419 u22 22) u87 87),Z1840,Z1840⟩,⟨Z2669,Z5989,Z2669,Z2669⟩⟩,⟨⟨Z300,Z3823,(R (R Z7334 u16 16) u94 94),Z300⟩,⟨(R u8 Z1218 8),(R Z5003 u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u40 Z2052 40),(R (R Z5528 u87 87) u120 120),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u40 Z2859 40),Z6466,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4238 u120 120),Z7494,(R Z590 u16 16)⟩,⟨Z1411,(R Z5220 u22 22),Z1411,Z1411⟩,⟨(R u43 Z2251 43),Z5681,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3098,(R (R Z6770 u16 16) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u90 Z920 90),(R Z4498 u120 120),(R Z7687 u64 64),(R u90 Z920 90)⟩,⟨Z1601,(R Z5319 u22 22),Z1601,Z1601⟩,⟨(R u113 Z2506 113),(R Z5770 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,Z6891,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7117 u64 64),(R u65 Z127 65)⟩,⟨(R Z1090 u87 87),(R Z4930 u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1885 u104 104),(R Z5451 u22 22),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2705,Z6122,Z2705,Z2705⟩⟩,⟨⟨(R u8 Z354 8),Z3863,(R Z7357 u16 16),(R u8 Z354 8)⟩,⟨(R Z1279 u26 26),(R Z5022 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R (R Z5547 u87 87) u120 120),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R Z2968 u26 26),Z6558,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4300 u120 120),Z7547,(R u78 Z699 78)⟩,⟨(R u90 Z1440 90),(R Z5254 u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2312 45),Z5705,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3150 109),Z6798,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4537 u120 120),(R Z7765 u64 64),(R Z983 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5338 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z5800,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3412,(R Z6930 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6982,(R u65 Z21 65)⟩,⟨Z1004,Z4602,(R Z7848 u64 64),Z1004⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5374,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2575,(R Z5833 u120 120),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3737,(R Z7297 u16 16),Z194⟩,⟨Z1149,(R (R Z4957 u22 22) u76 76),Z1149,Z1149⟩,⟨(R u40 Z1956 40),(R Z5475 u22 22),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2769,(R Z6286 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z463,(R Z4084 u76 76),(R Z7393 u16 16),Z463⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5048 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2203,(R Z5575 u87 87),Z2203,Z2203⟩,⟨(R u43 Z3007 43),Z6716,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z755,(R (R Z4354 u22 22) u120 120),Z7627,Z755⟩,⟨Z1492,Z5278,Z1492,Z1492⟩,⟨(R u109 Z2357 109),Z5733,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3209 u94 94),Z6829,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R Z7058 u16 16),(R u1 Z40 1)⟩,⟨Z1025,Z4652,Z1025,Z1025⟩,⟨Z1775,Z5395,Z1775,Z1775⟩,⟨Z2628,Z5866,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R (R Z7319 u16 16) u64 64),(R u65 Z239 65)⟩,⟨Z1166,(R (R Z4976 u76 76) u87 87),Z1166,Z1166⟩,⟨Z1996,(R Z5497 u22 22),Z1996,Z1996⟩,⟨(R u127 Z2827 127),(R Z6414 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4196 u22 22),(R Z7435 u94 94),(R u107 Z554 107)⟩,⟨Z1392,Z5205,Z1392,Z1392⟩,⟨(R u107 Z2238 107),Z5664,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3075 u64 64),(R Z6739 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4408 u87 87) u120 120),Z7664,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z5301,Z1572,Z1572⟩,⟨(R (R Z2482 u104 104) u111 111),Z5756,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨(R u127 Z3293 127),(R Z6862 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z7095,Z87⟩,⟨Z1041,(R Z4712 u120 120),Z1041,Z1041⟩,⟨(R u40 Z1849 40),(R (R Z5425 u22 22) u87 87),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R Z2676 u120 120),Z6014,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u8 Z308 8),Z3829,(R Z7339 u16 16),(R u8 Z308 8)⟩,⟨(R Z1223 u22 22),(R Z5007 u76 76),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u40 (R u8 Z2056 8) 40),(R Z5533 u87 87),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨(R u49 Z2908 49),(R Z6490 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4254 u22 22),Z7504,(R u45 Z633 45)⟩,⟨Z1419,(R Z5226 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2271 107),Z5685,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3102,(R Z6776 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u90 Z927 90),Z4513,Z7705,(R u90 Z927 90)⟩,⟨(R u127 Z1608 127),(R (R Z5323 u22 22) u120 120),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2510 113),Z5780,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z7137 u94 94),Z141⟩,⟨Z1122,(R Z4934 u76 76),Z1122,Z1122⟩,⟨(R Z1889 u104 104),(R Z5456 u22 22),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2714 113),Z6142,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3873,(R (R Z7361 u16 16) u64 64),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u90 Z1286 90),(R Z5026 u76 76),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5554 u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u90 Z2976 90),(R Z6574 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4314 u22 22) u87 87),Z7568,(R u78 Z712 78)⟩,⟨Z1446,Z5259,Z1446,Z1446⟩,⟨(R u109 Z2317 109),Z5711,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3167,(R Z6805 u64 64),Z3167,Z3167⟩⟩,⟨⟨(R Z988 u87 87),Z4556,(R (R Z7781 u64 64) u94 94),(R Z988 u87 87)⟩,⟨Z1656,Z5355,Z1656,Z1656⟩,⟨(R u49 Z2527 49),Z5808,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,(R Z6945 u64 64),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z6993,(R u65 Z25 65)⟩,⟨Z1008,Z4610,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5378 u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),Z5844,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R Z7304 u16 16),(R u1 Z201 1)⟩,⟨Z1153,(R (R (R Z4962 u22 22) u76 76) u120 120),Z1153,Z1153⟩,⟨Z1976,(R Z5479 u22 22),Z1976,Z1976⟩,⟨Z2779,Z6298,Z2779,Z2779⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4096 u76 76),Z7398,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1360,(R Z5054 u76 76),Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R (R Z5581 u87 87) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z6721,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4360 u22 22),(R Z7642 u64 64),(R Z772 u111 111)⟩,⟨Z1510,Z5282,Z1510,Z1510⟩,⟨(R u109 Z2361 109),(R Z5739 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u127 Z3241 127),Z6841,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R (R Z7067 u16 16) u64 64),(R u1 Z44 1)⟩,⟨Z1029,Z4676,Z1029,Z1029⟩,⟨Z1782,(R Z5404 u120 120),Z1782,Z1782⟩,⟨Z2648,Z5915,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z281 78),Z3801,(R (R Z7323 u16 16) u94 94),(R u78 Z281 78)⟩,⟨Z1173,(R Z4993 u76 76),Z1173,Z1173⟩,⟨Z2041,(R (R Z5503 u22 22) u120 120),Z2041,Z2041⟩,⟨(R u40 Z2843 40),Z6434,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z559 u76 76),Z4210,(R (R Z7460 u64 64) u94 94),(R Z559 u76 76)⟩,⟨Z1397,(R Z5211 u22 22),Z1397,Z1397⟩,⟨(R u43 Z2243 43),Z5669,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3085,(R Z6747 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4472,Z7670,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1577,(R Z5307 u120 120),Z1577,Z1577⟩,⟨(R (R Z2486 u104 104) u111 111),Z5761,(R (R Z2486 u104 104) u111 111),(R (R Z2486 u104 104) u111 111)⟩,⟨(R u127 Z3300 127),Z6878,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7104,(R u1 Z100 1)⟩,⟨(R Z1063 u22 22),(R Z4921 u76 76),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1866,(R (R Z5429 u22 22) u87 87),Z1866,Z1866⟩,⟨(R Z2680 u120 120),Z6054,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z341,Z3845,(R Z7343 u16 16),Z341⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),(R Z5012 u76 76),(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨(R u40 Z2060 40),(R (R Z5538 u87 87) u120 120),(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u113 Z2937 113),Z6514,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4270,Z7517,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1423,(R Z5232 u87 87),Z1423,Z1423⟩,⟨(R Z2294 u76 76),(R Z5694 u120 120),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u45 Z3115 45),Z6781,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z954,Z4518,(R Z7733 u94 94),Z954⟩,⟨(R u127 Z1617 127),(R Z5329 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2514 113),Z5790,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,(R Z6920 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3670,Z7164,(R u8 Z159 8)⟩,⟨Z1128,(R Z4940 u76 76),Z1128,Z1128⟩,⟨Z1913,(R Z5461 u22 22),Z1913,Z1913⟩,⟨(R u113 Z2725 113),Z6186,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3878,(R Z7370 u16 16),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1306,(R Z5031 u76 76),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5559 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2983,(R (R Z6597 u64 64) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4325 u22 22),Z7575,(R (R u78 Z720 78) u94 94)⟩,⟨(R u90 Z1454 90),Z5263,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2325 109),Z5715,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),Z6811,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z992,Z4568,(R Z7791 u94 94),Z992⟩,⟨Z1660,(R Z5359 u120 120),Z1660,Z1660⟩,⟨(R u49 Z2531 49),Z5814,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,(R Z6958 u64 64),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,Z6972,(R u1 Z5 1)⟩,⟨Z997,Z4580,(R Z7817 u64 64),Z997⟩,⟨Z1671,Z5365,Z1671,Z1671⟩,⟨(R u113 Z2552 113),(R Z5824 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z3715,(R Z7180 u16 16),Z183⟩,⟨Z1140,(R (R Z4948 u76 76) u120 120),Z1140,Z1140⟩,⟨(R u109 Z1931 109),(R Z5467 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2745,(R Z6238 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4062 u22 22) u76 76),(R (R Z7376 u16 16) u64 64),(R u1 Z420 1)⟩,⟨(R u90 Z1342 90),(R Z5037 u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2177,(R Z5564 u87 87),Z2177,Z2177⟩,⟨(R u90 Z2988 90),Z6646,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4340 u22 22),(R Z7597 u94 94),(R Z746 u16 16)⟩,⟨Z1468,Z5269,Z1468,Z1468⟩,⟨(R u45 Z2330 45),Z5722,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3186,(R Z6820 u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R Z7030 u64 64),(R u65 Z30 65)⟩,⟨Z1018,Z4626,Z1018,Z1018⟩,⟨Z1756,(R Z5386 u120 120),Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z5854,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R Z7310 u16 16),(R u65 Z225 65)⟩,⟨Z1159,(R (R Z4969 u76 76) u87 87),Z1159,Z1159⟩,⟨Z1989,(R Z5486 u22 22),Z1989,Z1989⟩,⟨(R Z2784 u120 120),(R Z6366 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4106 u76 76) u120 120),Z7412,(R u90 Z505 90)⟩,⟨Z1381,Z5198,Z1381,Z1381⟩,⟨(R u107 Z2226 107),Z5655,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z6730 u64 64),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4384 u87 87),Z7649,(R u78 Z806 78)⟩,⟨(R Z1517 u94 94),(R Z5288 u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5745,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 Z3255 127),(R Z6847 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7083,(R u65 Z65 65)⟩,⟨Z1034,(R Z4694 u120 120),Z1034,Z1034⟩,⟨(R u107 Z1819 107),(R Z5412 u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2663,Z5978,Z2663,Z2663⟩⟩,⟨⟨Z292,Z3816,(R (R Z7331 u16 16) u64 64),Z292⟩,⟨(R u8 Z1209 8),(R Z4999 u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2048 u111 111),(R Z5523 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u40 Z2852 40),Z6454,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z587 u16 16),Z4232,Z7489,(R Z587 u16 16)⟩,⟨Z1408,(R Z5217 u22 22),Z1408,Z1408⟩,⟨(R u43 Z2248 43),(R Z5676 u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3095,(R Z6767 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4492,Z7683,(R (R Z905 u22 22) u26 26)⟩,⟨Z1586,(R Z5316 u22 22),Z1586,Z1586⟩,⟨(R u49 Z2496 49),Z5766,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7113,(R u65 Z118 65)⟩,⟨Z1077,(R Z4927 u76 76),Z1077,Z1077⟩,⟨Z1879,(R Z5448 u22 22),Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z6094,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3859,(R (R Z7353 u16 16) u94 94),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1275 u26 26),(R Z5018 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z5544 u87 87),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨Z2957,Z6542,Z2957,Z2957⟩⟩,⟨⟨(R u109 Z663 109),Z4295,(R (R Z7538 u64 64) u94 94),(R u109 Z663 109)⟩,⟨(R Z1434 u26 26),Z5250,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2308 45),Z5700,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z6794,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z971,Z4530,Z7743,Z971⟩,⟨Z1630,(R Z5335 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2519 113),Z5797,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3378,(R Z6927 u16 16),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z6978,(R u1 Z18 1)⟩,⟨Z1001,Z4596,Z7843,Z1001⟩,⟨(R Z1675 u94 94),Z5370,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2556 113),Z5829,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3724,(R (R Z7264 u64 64) u94 94),(R Z191 u76 76)⟩,⟨(R Z1145 u94 94),(R (R Z4954 u22 22) u76 76),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u40 Z1946 40),(R Z5471 u22 22),(R u40 Z1946 40),(R u40 Z1946 40)⟩,⟨(R Z2759 u22 22),(R (R Z6258 u16 16) u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4076 u76 76),(R Z7390 u16 16),(R u65 Z446 65)⟩,⟨(R u90 Z1349 90),(R Z5044 u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2199,(R Z5570 u87 87),Z2199,Z2199⟩,⟨(R u90 Z2992 90),Z6694,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z750,(R Z4351 u22 22),(R Z7611 u64 64),Z750⟩,⟨Z1477,Z5274,Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R Z5728 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u94 94),Z6825,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R Z7054 u16 16),(R u1 Z37 1)⟩,⟨Z1022,(R Z4636 u120 120),Z1022,Z1022⟩,⟨Z1772,Z5392,Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z5860,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R Z7316 u16 16),(R u65 Z232 65)⟩,⟨Z1163,(R (R Z4973 u76 76) u87 87),Z1163,Z1163⟩,⟨(R Z1993 u104 104),(R Z5494 u22 22),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2791,Z6402,Z2791,Z2791⟩⟩,⟨⟨(R u43 Z525 43),Z4190,Z7426,(R u43 Z525 43)⟩,⟨Z1385,Z5202,Z1385,Z1385⟩,⟨(R u107 Z2232 107),Z5660,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3067,Z6735,Z3067,Z3067⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z4400 u87 87),(R Z7658 u94 94),(R (R Z828 u72 72) u76 76)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5294 u120 120),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5753,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z6855 u64 64) u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,Z7091,(R u65 Z69 65)⟩,⟨Z1038,Z4702,Z1038,Z1038⟩,⟨Z1841,(R (R Z5420 u22 22) u87 87),Z1841,Z1841⟩,⟨Z2670,Z5990,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z302 8),Z3825,(R Z7335 u16 16),(R u8 Z302 8)⟩,⟨Z1219,(R Z5004 u76 76),Z1219,Z1219⟩,⟨(R u40 (R u8 Z2053 8) 40),(R Z5529 u87 87),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨(R Z2862 u64 64),Z6478,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4240 u120 120),Z7496,(R Z591 u16 16)⟩,⟨Z1412,(R Z5223 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2252 43),Z5682,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3099,(R Z6771 u16 16),Z3099,Z3099⟩⟩,⟨⟨(R u90 Z923 90),(R Z4500 u120 120),(R Z7697 u94 94),(R u90 Z923 90)⟩,⟨(R u127 Z1602 127),(R Z5320 u22 22),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2507 113),Z5771,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3322,(R Z6892 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7127 u64 64),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),(R Z4931 u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1886 u104 104),(R Z5452 u22 22),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2708 113),Z6126,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3864,(R Z7358 u16 16),(R u8 Z356 8)⟩,⟨(R u90 Z1281 90),(R Z5023 u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z5548 u87 87),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨(R Z2971 u26 26),Z6562,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z702 78),Z4304,Z7557,(R u78 Z702 78)⟩,⟨(R u90 Z1441 90),Z5255,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2314 109),Z5708,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),Z6801,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4540 u120 120),(R Z7771 u94 94),(R Z984 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5352,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z5802,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3415,(R (R Z6931 u16 16) u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z6984,(R u65 Z22 65)⟩,⟨Z1005,Z4604,(R Z7850 u64 64),Z1005⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5375,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2576 49),Z5835,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R Z7299 u16 16),(R u1 Z195 1)⟩,⟨Z1150,(R (R Z4958 u22 22) u76 76),Z1150,Z1150⟩,⟨(R u40 Z1959 40),(R Z5476 u22 22),(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2770,(R (R Z6289 u16 16) u64 64),Z2770,Z2770⟩⟩,⟨⟨Z474,(R Z4086 u76 76),(R (R Z7394 u16 16) u64 64),Z474⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5049 u76 76),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2204,(R (R Z5577 u87 87) u120 120),Z2204,Z2204⟩,⟨(R u43 Z3009 43),Z6717,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z756,(R (R Z4355 u22 22) u120 120),(R Z7632 u64 64),Z756⟩,⟨Z1503,Z5279,Z1503,Z1503⟩,⟨(R u109 Z2358 109),(R Z5734 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3210 u94 94),Z6834,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R (R Z7059 u16 16) u94 94),(R u1 Z41 1)⟩,⟨Z1026,Z4656,Z1026,Z1026⟩,⟨Z1779,(R Z5399 u120 120),Z1779,Z1779⟩,⟨Z2645,(R Z5869 u120 120),Z2645,Z2645⟩⟩,⟨⟨Z244,Z3795,(R Z7320 u16 16),Z244⟩,⟨Z1167,(R (R Z4977 u76 76) u87 87),Z1167,Z1167⟩,⟨(R u40 Z2006 40),(R (R Z5499 u22 22) u120 120),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u127 Z2830 127),Z6418,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4200 u87 87),Z7436,(R u107 Z556 107)⟩,⟨Z1393,Z5206,Z1393,Z1393⟩,⟨(R u107 Z2239 107),Z5666,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3076,Z6743,Z3076,Z3076⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4412 u87 87),Z7665,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,(R Z5303 u120 120),Z1573,Z1573⟩,⟨(R (R Z2483 u104 104) u111 111),(R Z5757 u120 120),(R (R Z2483 u104 104) u111 111),(R (R Z2483 u104 104) u111 111)⟩,⟨(R u127 Z3294 127),Z6875,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R Z7098 u94 94),Z88⟩,⟨Z1042,(R Z4714 u120 120),Z1042,Z1042⟩,⟨(R u40 Z1850 40),(R (R Z5426 u22 22) u87 87),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R Z2677 u120 120),Z6022,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u8 Z309 8),Z3830,(R Z7340 u16 16),(R u8 Z309 8)⟩,⟨Z1238,(R (R Z5008 u76 76) u120 120),Z1238,Z1238⟩,⟨(R u40 Z2057 40),(R Z5534 u87 87),(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨(R u49 Z2911 49),Z6494,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4258 u87 87),Z7507,(R u45 Z634 45)⟩,⟨Z1420,(R Z5227 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2273 107),Z5688,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3103,(R Z6777 u16 16),Z3103,Z3103⟩⟩,⟨⟨Z932,Z4514,Z7707,Z932⟩,⟨Z1610,(R Z5324 u22 22),Z1610,Z1610⟩,⟨(R u113 Z2511 113),(R Z5783 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,(R Z6900 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3642,(R (R Z7144 u64 64) u94 94),(R u8 Z146 8)⟩,⟨Z1124,(R Z4935 u76 76),Z1124,Z1124⟩,⟨Z1890,(R Z5458 u22 22),Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z6154,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3874,(R (R Z7362 u16 16) u94 94),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u90 Z1287 90),(R Z5027 u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5555 u87 87) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2978,(R Z6582 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4315 u22 22) u87 87),Z7570,(R u78 Z715 78)⟩,⟨Z1448,Z5260,Z1448,Z1448⟩,⟨(R u109 Z2322 109),Z5712,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3176,Z6806,Z3176,Z3176⟩⟩,⟨⟨Z989,Z4558,(R Z7787 u94 94),Z989⟩,⟨Z1657,Z5356,Z1657,Z1657⟩,⟨(R u49 Z2528 49),Z5809,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,Z6947,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R (R Z7008 u64 64) u94 94),(R u65 Z26 65)⟩,⟨Z1009,Z4612,Z1009,Z1009⟩,⟨Z1731,Z5379,Z1731,Z1731⟩,⟨(R u49 Z2591 49),Z5845,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,(R (R Z7306 u16 16) u64 64),(R u1 Z206 1)⟩,⟨Z1154,(R (R Z4963 u22 22) u76 76),Z1154,Z1154⟩,⟨Z1979,(R Z5482 u22 22),Z1979,Z1979⟩,⟨Z2780,Z6350,Z2780,Z2780⟩⟩,⟨⟨(R u78 Z492 78),(R Z4098 u76 76),Z7399,(R u78 Z492 78)⟩,⟨Z1361,(R Z5193 u22 22),Z1361,Z1361⟩,⟨(R u43 Z2214 43),(R (R Z5582 u87 87) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3033 107),(R Z6722 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4361 u22 22),(R Z7643 u94 94),(R Z773 u111 111)⟩,⟨(R Z1513 u94 94),Z5283,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5740,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 Z3242 127),Z6843,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,Z7070,(R u1 Z45 1)⟩,⟨Z1030,(R Z4678 u120 120),Z1030,Z1030⟩,⟨Z1784,Z5405,Z1784,Z1784⟩,⟨Z2650,Z5954,Z2650,Z2650⟩⟩,⟨⟨(R u78 Z282 78),Z3810,(R Z7324 u16 16),(R u78 Z282 78)⟩,⟨Z1201,(R Z4994 u76 76),Z1201,Z1201⟩,⟨(R (R Z2043 u104 104) u111 111),(R (R Z5504 u22 22) u120 120),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨Z2844,Z6438,Z2844,Z2844⟩⟩,⟨⟨Z573,Z4216,Z7463,Z573⟩,⟨Z1398,(R Z5212 u22 22),Z1398,Z1398⟩,⟨(R u43 Z2244 43),Z5670,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3087,Z6754,Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4478,Z7678,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,(R Z5308 u120 120),Z1578,Z1578⟩,⟨(R u49 Z2490 49),Z5762,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3302,(R Z6880 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7108,(R u1 Z101 1)⟩,⟨(R Z1064 u22 22),(R (R Z4922 u22 22) u76 76),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1867,(R Z5443 u22 22),Z1867,Z1867⟩,⟨Z2681,Z6058,Z2681,Z2681⟩⟩,⟨⟨Z344,Z3847,(R (R Z7344 u16 16) u94 94),Z344⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R Z5013 u76 76),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨(R u40 Z2061 40),(R Z5539 u87 87),(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨Z2942,Z6518,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4280,Z7523,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1430,(R Z5233 u87 87),Z1430,Z1430⟩,⟨(R u45 Z2297 45),Z5695,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z6783,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z957,Z4520,(R Z7734 u94 94),Z957⟩,⟨(R Z1619 u87 87),(R Z5330 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2515 113),Z5791,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,(R Z6921 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3707,Z7167,(R u8 Z160 8)⟩,⟨Z1131,(R Z4941 u76 76),Z1131,Z1131⟩,⟨(R u109 Z1918 109),(R Z5462 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R Z6198 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3879,(R Z7372 u16 16),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u90 Z1335 90),(R (R Z5032 u76 76) u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2155,(R Z5560 u87 87),Z2155,Z2155⟩,⟨Z2984,(R (R Z6598 u64 64) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R Z4326 u22 22),Z7576,(R (R u78 Z721 78) u94 94)⟩,⟨Z1457,(R Z5264 u120 120),Z1457,Z1457⟩,⟨(R u109 Z2326 109),Z5717,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3180 u64 64),Z6815,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z993,Z4570,(R (R Z7793 u64 64) u94 94),Z993⟩,⟨Z1661,Z5360,Z1661,Z1661⟩,⟨(R u49 Z2532 49),Z5818,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,Z6959,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z6973 u94 94),(R u1 Z8 1)⟩,⟨Z998,Z4584,(R Z7826 u64 64),Z998⟩,⟨(R Z1672 u94 94),Z5367,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2553 113),Z5825,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3716,(R Z7183 u16 16),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1142 u94 94),(R Z4949 u76 76),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1939,(R Z5468 u22 22),Z1939,Z1939⟩,⟨Z2748,(R Z6242 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4064 u22 22) u76 76),(R (R Z7382 u16 16) u64 64),(R u1 Z423 1)⟩,⟨(R u90 Z1343 90),(R (R Z5038 u76 76) u120 120),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2178,(R Z5567 u87 87),Z2178,Z2178⟩,⟨Z2989,Z6674,Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),(R Z4346 u22 22),(R Z7600 u94 94),(R Z747 u16 16)⟩,⟨Z1471,Z5271,Z1471,Z1471⟩,⟨(R u45 Z2331 45),Z5723,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3189,Z6821,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7031,(R u65 Z32 65)⟩,⟨Z1019,Z4628,Z1019,Z1019⟩,⟨Z1768,Z5387,Z1768,Z1768⟩,⟨(R u113 Z2612 113),Z5855,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R (R Z7311 u16 16) u94 94),(R u65 Z226 65)⟩,⟨Z1160,(R (R Z4970 u76 76) u87 87),Z1160,Z1160⟩,⟨(R Z1990 u104 104),(R Z5489 u22 22),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2785,Z6374,Z2785,Z2785⟩⟩,⟨⟨Z512,(R (R Z4108 u76 76) u120 120),(R Z7414 u94 94),Z512⟩,⟨Z1382,Z5199,Z1382,Z1382⟩,⟨(R u107 Z2228 107),Z5657,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z6732 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4388 u87 87),(R Z7651 u64 64),(R u78 Z807 78)⟩,⟨Z1518,Z5289,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5747 u120 120),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z6848 u94 94),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,Z7085,(R u65 Z66 65)⟩,⟨Z1035,(R Z4696 u120 120),Z1035,Z1035⟩,⟨(R u107 Z1828 107),(R Z5413 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z5982,Z2664,Z2664⟩⟩,⟨⟨(R u78 Z293 78),Z3817,(R Z7332 u16 16),(R u78 Z293 78)⟩,⟨Z1210,(R Z5000 u76 76),Z1210,Z1210⟩,⟨(R u40 Z2050 40),(R Z5525 u87 87),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2853,(R Z6458 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R Z588 u16 16),Z4234,(R Z7492 u94 94),(R Z588 u16 16)⟩,⟨Z1409,(R (R Z5218 u22 22) u120 120),Z1409,Z1409⟩,⟨(R u43 Z2249 43),Z5677,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3096,(R Z6768 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R Z906 u22 22),Z4494,(R Z7684 u64 64),(R Z906 u22 22)⟩,⟨Z1589,(R Z5317 u22 22),Z1589,Z1589⟩,⟨(R u49 Z2499 49),Z5768,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,Z7114,(R u65 Z125 65)⟩,⟨Z1078,(R Z4928 u76 76),Z1078,Z1078⟩,⟨Z1883,(R Z5449 u22 22),Z1883,Z1883⟩,⟨(R u49 Z2699 49),Z6102,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3860,(R Z7354 u16 16),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1276 u26 26),(R Z5019 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u40 Z2066 40),(R Z5545 u87 87),(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨Z2958,Z6550,Z2958,Z2958⟩⟩,⟨⟨(R u109 Z664 109),Z4296,Z7541,(R u109 Z664 109)⟩,⟨(R Z1435 u26 26),Z5252,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2310 45),(R Z5702 u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z6795,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z972,Z4534,Z7759,Z972⟩,⟨Z1636,(R (R Z5336 u87 87) u120 120),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R Z5798 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3380,(R Z6928 u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z6979,(R u65 Z19 65)⟩,⟨Z1002,Z4598,(R Z7845 u64 64),Z1002⟩,⟨(R Z1677 u94 94),Z5371,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2557 113),Z5830,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3733,(R Z7293 u16 16),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1146 u94 94),(R (R Z4955 u22 22) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1949,(R Z5473 u22 22),Z1949,Z1949⟩,⟨(R Z2760 u22 22),(R Z6262 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z455,(R Z4078 u76 76),(R (R Z7391 u16 16) u64 64),Z455⟩,⟨(R u90 Z1353 90),(R Z5045 u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,(R Z5572 u87 87),Z2201,Z2201⟩,⟨Z2993,Z6713,Z2993,Z2993⟩⟩,⟨⟨Z751,(R Z4352 u22 22),Z7623,Z751⟩,⟨Z1489,Z5275,Z1489,Z1489⟩,⟨(R u45 Z2337 45),Z5729,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u94 94),Z6826,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R Z7055 u16 16),(R u1 Z38 1)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z1773,(R Z5393 u120 120),Z1773,Z1773⟩,⟨(R u113 Z2617 113),(R Z5863 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R Z7317 u16 16),(R u65 Z233 65)⟩,⟨Z1164,(R (R Z4974 u76 76) u87 87),Z1164,Z1164⟩,⟨Z1994,(R (R Z5495 u22 22) u120 120),Z1994,Z1994⟩,⟨Z2797,Z6406,Z2797,Z2797⟩⟩,⟨⟨(R u43 Z531 43),Z4192,Z7429,(R u43 Z531 43)⟩,⟨Z1388,Z5203,Z1388,Z1388⟩,⟨(R u107 Z2233 107),Z5661,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3073 u64 64),Z6736,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z830,(R Z4404 u87 87),(R (R Z7659 u64 64) u94 94),Z830⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5298,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨Z2477,Z5754,Z2477,Z2477⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6856,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7092,(R u65 Z70 65)⟩,⟨Z1039,Z4704,Z1039,Z1039⟩,⟨(R u40 Z1843 40),(R (R Z5422 u22 22) u87 87),(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨Z2674,Z5991,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z303 8),Z3827,(R Z7336 u16 16),(R u8 Z303 8)⟩,⟨(R u8 Z1220 8),(R Z5005 u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u40 Z2054 40),(R Z5530 u87 87),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2893,Z6482,Z2893,Z2893⟩⟩,⟨⟨Z618,Z4244,Z7501,Z618⟩,⟨Z1413,(R Z5224 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2269 107),(R Z5683 u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3100,(R Z6774 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u90 Z924 90),Z4504,(R Z7700 u94 94),(R u90 Z924 90)⟩,⟨Z1604,(R Z5321 u22 22),Z1604,Z1604⟩,⟨(R u113 Z2508 113),(R Z5775 u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,Z6896,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R Z7128 u94 94),(R u65 Z130 65)⟩,⟨Z1093,(R Z4932 u76 76),Z1093,Z1093⟩,⟨Z1887,(R Z5454 u22 22),Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z6130,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3866,(R Z7359 u16 16),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u90 Z1283 90),(R Z5024 u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2102,(R Z5549 u87 87),Z2102,Z2102⟩,⟨(R Z2972 u26 26),(R Z6566 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 Z708 78),Z4308,Z7558,(R u78 Z708 78)⟩,⟨(R u90 Z1443 90),Z5256,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2315 109),Z5709,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z6803,Z3158,Z3158⟩⟩,⟨⟨(R Z985 u87 87),Z4542,(R (R Z7775 u64 64) u94 94),(R Z985 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5353,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z5803 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,Z6934,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z6991 u64 64),(R u65 Z23 65)⟩,⟨Z1006,(R Z4606 u120 120),(R Z7851 u64 64),Z1006⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5376,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2578 49),Z5838,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3741,(R Z7302 u16 16),(R u1 Z199 1)⟩,⟨Z1151,(R (R Z4960 u22 22) u76 76),Z1151,Z1151⟩,⟨Z1962,(R (R Z5477 u22 22) u120 120),Z1962,Z1962⟩,⟨Z2777,(R (R Z6290 u16 16) u64 64),Z2777,Z2777⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4088 u76 76),(R (R Z7396 u16 16) u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5051 u76 76) u120 120),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2206,(R Z5578 u87 87),Z2206,Z2206⟩,⟨(R u43 Z3019 43),Z6718,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z758,(R (R Z4356 u22 22) u120 120),Z7633,Z758⟩,⟨Z1506,Z5280,Z1506,Z1506⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5735,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 Z3238 127),(R Z6839 u94 94),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R Z7060 u16 16),(R u1 Z42 1)⟩,⟨Z1027,Z4664,Z1027,Z1027⟩,⟨Z1780,Z5400,Z1780,Z1780⟩,⟨Z2646,Z5879,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3799,(R Z7321 u16 16),Z247⟩,⟨Z1170,(R Z4991 u76 76),Z1170,Z1170⟩,⟨Z2035,(R Z5500 u22 22),Z2035,Z2035⟩,⟨(R (R Z2836 u87 87) u120 120),Z6422,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4206,(R Z7444 u94 94),(R u107 Z557 107)⟩,⟨Z1394,(R (R Z5208 u22 22) u87 87),Z1394,Z1394⟩,⟨(R u107 Z2240 107),Z5667,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3077 u64 64),Z6744,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4416 u87 87),(R Z7666 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1574,Z5304,Z1574,Z1574⟩,⟨(R Z2484 u111 111),Z5758,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨(R u127 Z3296 127),Z6876,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3601,Z7102,(R u1 Z89 1)⟩,⟨Z1056,(R Z4716 u120 120),Z1056,Z1056⟩,⟨Z1853,(R (R (R Z5427 u22 22) u87 87) u120 120),Z1853,Z1853⟩,⟨Z2678,Z6046,Z2678,Z2678⟩⟩,⟨⟨(R u8 Z310 8),Z3831,(R Z7341 u16 16),(R u8 Z310 8)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5009 u76 76),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z5536 u87 87),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨(R u113 Z2928 113),Z6502,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4266,Z7508,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1421,(R Z5230 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2274 107),(R Z5689 u120 120),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3104,(R (R Z6778 u16 16) u64 64),Z3104,Z3104⟩⟩,⟨⟨Z936,Z4515,Z7708,Z936⟩,⟨(R u127 Z1611 127),(R Z5325 u22 22),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2512 113),(R Z5784 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z6905,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3649,(R Z7151 u64 64),(R u8 Z152 8)⟩,⟨Z1125,(R (R Z4937 u22 22) u76 76),Z1125,Z1125⟩,⟨(R u45 Z1892 45),(R Z5459 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z6162,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3875,(R (R Z7365 u16 16) u94 94),(R u8 Z365 8)⟩,⟨Z1292,(R Z5029 u76 76),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5556 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2979 90),(R Z6586 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R Z4322 u22 22),Z7571,(R (R u78 Z718 78) u94 94)⟩,⟨(R u90 Z1450 90),Z5261,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2323 109),(R Z5713 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3177,Z6808,Z3177,Z3177⟩⟩,⟨⟨Z990,Z4560,(R Z7788 u94 94),Z990⟩,⟨Z1658,Z5357,Z1658,Z1658⟩,⟨(R u49 Z2529 49),(R Z5811 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,Z6954,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R Z7015 u64 64),(R u65 Z27 65)⟩,⟨Z1015,Z4614,Z1015,Z1015⟩,⟨Z1742,Z5380,Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R Z5847 u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3760,(R Z7307 u16 16),(R u1 Z211 1)⟩,⟨Z1155,(R (R Z4964 u22 22) u76 76),Z1155,Z1155⟩,⟨Z1986,(R Z5483 u22 22),Z1986,Z1986⟩,⟨(R Z2781 u120 120),Z6354,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4100 u76 76),Z7400,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1362,(R Z5194 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2218 43),(R Z5584 u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3035 107),Z6726,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4363 u22 22),Z7644,(R Z774 u111 111)⟩,⟨(R Z1514 u94 94),Z5285,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2363 109),Z5741,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u127 Z3244 127),Z6844,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,Z7077,(R u65 Z62 65)⟩,⟨Z1031,(R Z4680 u120 120),Z1031,Z1031⟩,⟨Z1807,(R Z5408 u120 120),Z1807,Z1807⟩,⟨Z2651,Z5958,Z2651,Z2651⟩⟩,⟨⟨Z283,Z3811,(R Z7327 u16 16),Z283⟩,⟨Z1206,(R Z4996 u76 76),Z1206,Z1206⟩,⟨(R (R Z2044 u104 104) u111 111),(R Z5506 u22 22),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R u40 Z2846 40),Z6442,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z579,Z4220,(R Z7467 u64 64),Z579⟩,⟨Z1399,(R Z5213 u22 22),Z1399,Z1399⟩,⟨(R u43 Z2245 43),Z5673,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3089,(R Z6764 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4480,Z7679,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1580,Z5310,Z1580,Z1580⟩,⟨(R u49 Z2491 49),Z5763,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3306,(R Z6883 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7109 u94 94),(R u65 Z115 65)⟩,⟨(R Z1065 u22 22),(R (R Z4923 u76 76) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1873,(R Z5444 u22 22),Z1873,Z1873⟩,⟨(R u49 Z2682 49),Z6062,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3848,(R Z7345 u16 16),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R Z5015 u76 76),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨(R u40 (R u8 Z2062 8) 40),(R Z5540 u87 87),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨Z2946,Z6526,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),Z4288,Z7526,(R u109 Z657 109)⟩,⟨Z1431,Z5247,Z1431,Z1431⟩,⟨(R u45 Z2298 45),Z5696,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3137 109),Z6788,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z959,Z4522,(R Z7738 u94 94),Z959⟩,⟨Z1625,(R Z5331 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2516 113),(R Z5792 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,(R Z6922 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z161,Z3708,(R Z7171 u64 64),Z161⟩,⟨Z1133,(R Z4942 u76 76),Z1133,Z1133⟩,⟨(R u109 Z1924 109),(R Z5464 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,Z6218,Z2731,Z2731⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3881,(R Z7373 u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1336 90),(R Z5033 u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2172,(R Z5561 u87 87),Z2172,Z2172⟩,⟨(R u90 Z2985 90),(R (R Z6599 u64 64) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4327 u22 22),Z7583,(R (R u78 Z722 78) u94 94)⟩,⟨(R Z1464 u76 76),Z5265,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2327 109),Z5719,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3181 u64 64),(R Z6817 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z994,Z4572,(R (R Z7795 u64 64) u94 94),Z994⟩,⟨Z1668,Z5361,Z1668,Z1668⟩,⟨(R u113 Z2549 113),(R Z5819 u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,Z6966,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40280 ok40280)
