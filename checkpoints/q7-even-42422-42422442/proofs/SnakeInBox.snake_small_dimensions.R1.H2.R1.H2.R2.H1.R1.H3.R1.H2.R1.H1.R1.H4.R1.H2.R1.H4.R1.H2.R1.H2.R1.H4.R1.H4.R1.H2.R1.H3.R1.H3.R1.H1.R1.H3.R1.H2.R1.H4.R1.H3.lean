import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s18858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552156323916) (lf 57349) (lf 57349)) (node (lf 134702859460757) (lf 8560226080294565445652) (lf 134702859460757) (lf 134702859460757)) (lf 1876131) (lf 3178761)) (node (node (lf 10403029131) (lf 950350791846445092) (lf 10403029131) (lf 10403029131)) (node (lf 112713432342661) (lf 1044926379994841126) (lf 112713432342661) (lf 112713432342661)) (lf 7315742763) (lf 3359063)) (node (node (lf 954862087049461892) (lf 1062977069569114216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12249124497688531337228) (lf 1062963868517138488) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 68727597867061) (lf 12215148598)) (node (node (lf 31338833174537) (lf 1152998479011184652) (lf 31338833174537) (lf 31338833174537)) (lf 974871) (lf 8389615675) (lf 12080021544))) (node (node (node (lf 872488965) (lf 7600977402648716738632) (lf 872488965) (lf 872488965)) (node (lf 1107989974220161174) (lf 9002776810074652622884) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7852630117) (lf 3227941)) (node (node (lf 1679501) (lf 1004407181648838694) (lf 1679501) (lf 1679501)) (node (lf 15503794375) (lf 9445777892120896274470) (lf 15503794375) (lf 15503794375)) (lf 68727060930637) (lf 3228009)) (node (node (lf 972861642219094152) (lf 9445471630853560107016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 131405532717255) (lf 8781695117560772362300) (lf 131405532717255) (lf 131405532717255)) (lf 139104664461525) (lf 16644595832)) (node (node (lf 1548453) (lf 738668407972724750) (lf 1548453) (lf 1548453)) (lf 9076798002143725928598) (lf 139105067245757) (lf 139646433361960))) (node (node (node (lf 13221666949) (lf 1044957718224109576) (lf 13221666949) (lf 13221666949)) (node (lf 1548349) (lf 1062939679261130788) (lf 1548349) (lf 1548349)) (lf 7047274535) (lf 3359031)) (node (node (lf 1712271) (lf 116010422566962) (lf 1712271) (lf 1712271)) (node (lf 110514274869385) (lf 9445669807928862441514) (lf 110514274869385) (lf 110514274869385)) (lf 62129856700463) (lf 3424633)) (node (node (lf 999903581552459926) (lf 7231970428395444469768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 62127843418185) (lf 9445804950002544263272) (lf 62127843418185) (lf 62127843418185)) (lf 16712130743) (lf 13423018056)) (node (node (lf 63225878470707) (lf 7674701296663068655630) (lf 63225878470707) (lf 63225878470707)) (lf 1558312546783019034) (lf 14093889002893577404478) (lf 136351522422836))) (node (node (node (lf 1188972292462395396) (lf 1062965519932293132) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 139650796011678) (lf 8707800041680603316260) (lf 139650796011678) (lf 139650796011678)) (lf 62129453998121) (lf 3408201)) (node (node (lf 7748434236364146507923) (lf 1062965523153518652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893214411) (lf 9002947954557074407474) (lf 13893214411) (lf 13893214411)) (lf 62129722695761) (lf 3506559)) (node (node (lf 10773348927598900822020) (lf 9445399575458545303564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 64327135043605) (lf 113643491687329514818043960) (lf 12080889908)) (node (node (lf 29140480991253) (lf 801722101290909716) (lf 29140480991253) (lf 29140480991253)) (lf 16980353229) (lf 8658083961) (lf 14227767354)))) (node (node (node (node (lf 1138821) (lf 136353267253326) (lf 1138821) (lf 1138821)) (node (lf 1098981675319459988) (lf 9003074038853966594068) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1892515) (lf 3178765)) (node (node (lf 13624270987) (lf 116009483042852) (lf 13624270987) (lf 13624270987)) (node (lf 117111747289221) (lf 7231970444888118886438) (lf 117111747289221) (lf 117111747289221)) (lf 16846266603) (lf 3391835)) (node (node (lf 10268893331) (lf 7674476113383164837896) (lf 10268893331) (lf 10268893331)) (node (lf 8117504253868195217548) (lf 1153051255569743928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 112434528969722038816768052) (lf 13423108168)) (node (node (lf 57728185999397) (lf 8707709956493916209164) (lf 57728185999397) (lf 57728185999397)) (lf 1777863) (lf 17114833147) (lf 13690830888))) (node (node (node (lf 2483134469) (lf 1135043453861691504) (lf 2483134469) (lf 2483134469)) (node (lf 31339772813353) (lf 7010564478907416199204) (lf 31339772813353) (lf 31339772813353)) (lf 6778560549) (lf 3162407)) (node (node (lf 1215997189164187654) (lf 116009885696042) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8486430125394151096454) (lf 9002812842170206535722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13429788191944845590604) (lf 3244397)) (node (node (lf 118757524668552) (lf 7674593206973476683784) (lf 118757524668552) (lf 118757524668552)) (node (lf 8191291231262545068174) (lf 9445795918614033694780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298276040563618513076) (lf 17047249022)) (node (node (lf 1941693) (lf 6936741461720796839950) (lf 1941693) (lf 1941693)) (lf 729161) (lf 141304224522429) (lf 13422362670))) (node (node (node (lf 1006706695) (lf 950340894631034892) (lf 1006706695) (lf 1006706695)) (node (lf 8389107765) (lf 7674692301558441803812) (lf 8389107765) (lf 8389107765)) (lf 16040927463) (lf 3277113)) (node (node (lf 1712265) (lf 1098994319501459506) (lf 1712265) (lf 1712265)) (node (lf 114912455598217) (lf 9445831937515448074282) (lf 114912455598217) (lf 114912455598217)) (lf 140203773452495) (lf 3219847)) (node (node (lf 303139) (lf 8781496930589865377800) (lf 303139) (lf 303139)) (lf 14027448525) (lf 17114783927) (lf 1245296)) (node (node (lf 133602945179827) (lf 6567779561946705330196) (lf 133602945179827) (lf 133602945179827)) (lf 2056413) (lf 141304358887615) (lf 12214288438))) (node (node (node (lf 1188989886728839174) (lf 950352989393338382) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 565315) (lf 9445795905419894161444) (lf 565315) (lf 565315)) (lf 108807751456828358694338600) (lf 3375437)) (node (node (lf 5704425477) (lf 1044957721847988286) (lf 5704425477) (lf 5704425477)) (node (lf 13893197963) (lf 9445831941913494585394) (lf 13893197963) (lf 13893197963)) (lf 13577380161132323242064) (lf 1597592)) (node (node (lf 56628540203047) (lf 9445471633052583362572) (lf 56628540203047) (lf 56628540203047)) (lf 134704738771093) (lf 141303956300009) (lf 13691502668)) (node (node (lf 64325524332597) (lf 855765297222058004) (lf 64325524332597) (lf 64325524332597)) (lf 1056849) (lf 8658067569) (lf 17046683706)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (node (lf 93694038668630720082395158) (lf 6936723459416915230756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1990851) (lf 3326221)) (node (node (lf 1155085) (lf 950373881590972452) (lf 1155085) (lf 1155085)) (node (lf 8412670170696942895236) (lf 8781496947082539794470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943787) (lf 3375457)) (node (node (lf 10671546515) (lf 7674512142180183867400) (lf 10671546515) (lf 10671546515)) (node (lf 8707854109071898083468) (lf 8560172059089269456956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664576213) (lf 13825065027)) (node (node (lf 58827831894059) (lf 8781587004781436207116) (lf 58827831894059) (lf 58827831894059)) (lf 2023635) (lf 17114816747) (lf 16643981352))) (node (node (node (lf 4630814725) (lf 950340894362599432) (lf 4630814725) (lf 4630814725)) (node (lf 1405154423445291048) (lf 8707664933691781955620) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 15638241445) (lf 3326247)) (node (node (lf 13892706443) (lf 950367284923760682) (lf 13892706443) (lf 13892706443)) (node (lf 44535120437257) (lf 1153014971685601322) (lf 44535120437257) (lf 44535120437257)) (lf 16980484301) (lf 3342703)) (node (node (lf 86871821664394) (lf 7674611221371986198536) (lf 86871821664394) (lf 86871821664394)) (node (lf 1712209) (lf 9445669818923978719294) (lf 1712209) (lf 1712209)) (lf 9298276040562678857908) (lf 1245224)) (node (node (lf 34637770743847) (lf 9002812826777043746830) (lf 34637770743847) (lf 34637770743847)) (lf 16711885013) (lf 9445872513900345131196) (lf 16643981358))) (node (node (node (lf 11208302727) (lf 950357387305697292) (lf 11208302727) (lf 11208302727)) (node (lf 1564735) (lf 9002857874867945439268) (lf 1564735) (lf 1564735)) (lf 16040911047) (lf 3506491)) (node (node (lf 3422740499) (lf 122608297689144) (lf 3422740499) (lf 3422740499)) (node (lf 128107132035209) (lf 1153019369732112434) (lf 128107132035209) (lf 128107132035209)) (lf 139654017630414) (lf 3441021)) (node (node (lf 1351843) (lf 8707800026287440527368) (lf 1351843) (lf 1351843)) (lf 1728595) (lf 70926621122665) (lf 109961364242504)) (node (node (lf 1089970077883973778) (lf 7674584206371291693076) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2056403) (lf 9445881521099734106334) (lf 12214730806))) (node (node (node (lf 110511187370119) (lf 950350790772703252) (lf 110511187370119) (lf 110511187370119)) (node (lf 1663171) (lf 9445498668943998795814) (lf 1663171) (lf 1663171)) (lf 136904835899593) (lf 3359055)) (node (node (lf 117110136283283) (lf 1153037515835310142) (lf 117110136283283) (lf 117110136283283)) (node (lf 42336231399437) (lf 1062952873400696888) (lf 42336231399437) (lf 42336231399437)) (lf 16577896691) (lf 1335336)) (node (node (lf 100066766635142) (lf 801717703244398604) (lf 100066766635142) (lf 100066766635142)) (lf 9003002018649834406036) (lf 9445854497302812360920) (lf 16644292728)) (node (node (lf 33538661720085) (lf 1062930883168108564) (lf 33538661720085) (lf 33538661720085)) (lf 827459) (lf 17249059068) (lf 13422690376)))) (node (node (node (node (lf 1335443) (lf 17046683760) (lf 1335443) (lf 1335443)) (node (lf 105015642841239) (lf 9445480653445977653284) (lf 105015642841239) (lf 105015642841239)) (lf 1876069) (lf 3391773)) (node (node (lf 1155211) (lf 1099000915631702052) (lf 1155211) (lf 1155211)) (node (lf 6912811079) (lf 9445588740936546369574) (lf 6912811079) (lf 6912811079)) (lf 1941613) (lf 3490145)) (node (node (lf 12282159239) (lf 6936714436824497684488) (lf 12282159239) (lf 12282159239)) (node (lf 12322920481182758551566) (lf 8707800054874742849596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 139104933028021) (lf 1335408)) (node (node (lf 1400997) (lf 9445831921022773657612) (lf 1400997) (lf 1400997)) (lf 1826967) (lf 14020102025499227619388) (lf 112157702848552))) (node (node (node (lf 10000375941) (lf 1004406080123928584) (lf 10000375941) (lf 10000375941)) (node (lf 94902964506261946789871642) (lf 846766893926121508) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16443547813) (lf 3309867)) (node (node (lf 113810124955787) (lf 1071972721200316458) (lf 113810124955787) (lf 113810124955787)) (node (lf 99135754527527676485877768) (lf 8781496949281563050026) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856929839) (lf 3506545)) (node (node (lf 4093812749) (lf 855758700152291336) (lf 4093812749) (lf 4093812749)) (node (lf 5436465225) (lf 9445804930211334963268) (lf 5436465225) (lf 5436465225)) (lf 8523800631) (lf 1245230)) (node (node (lf 61026049810447) (lf 8560136005003482988558) (lf 61026049810447) (lf 61026049810447)) (lf 16711884953) (lf 9445872510601273245884) (lf 12080070708))) (node (node (node (lf 11208417415) (lf 1004407179904008204) (lf 11208417415) (lf 11208417415)) (node (lf 69823216672815) (lf 9002866882067200196644) (lf 69823216672815) (lf 69823216672815)) (lf 1908841) (lf 3547567)) (node (node (lf 10403094675) (lf 140752454680632) (lf 10403094675) (lf 10403094675)) (node (lf 8560262142083443769480) (lf 9445579740334361378866) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 70926084202601) (lf 3359103)) (node (node (lf 1351717) (lf 666609714423037964) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 70926621024313) (lf 113260301500456)) (node (node (lf 31339638579237) (lf 747678905762365460) (lf 31339638579237) (lf 31339638579237)) (lf 2056347) (lf 2105473) (lf 9298077847537477845046))) (node (node (node (lf 1006739467) (lf 950373880517230612) (lf 1006739467) (lf 1006739467)) (node (lf 55531042086981) (lf 9002812839971183280166) (lf 55531042086981) (lf 55531042086981)) (lf 1117020816129425608) (lf 3424597)) (node (node (lf 117110136283269) (lf 1044951125986181200) (lf 117110136283269) (lf 117110136283269)) (node (lf 59928820162573) (lf 1044939574134423608) (lf 59928820162573) (lf 59928820162573)) (lf 9224480056519836713138) (lf 548910)) (node (node (lf 1035927981061849222) (lf 882782497342423052) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 974937) (lf 1153058410315186392) (lf 1117002669354844232)) (node (node (lf 134702859460787) (lf 7231970434992514236436) (lf 134702859460787) (lf 134702859460787)) (lf 1892581) (lf 3187075) (lf 113263388508236))))) (node (node (node (node (node (lf 155655) (lf 139651667968076) (lf 155655) (lf 155655)) (node (lf 134702322458773) (lf 8707800032884510294036) (lf 134702322458773) (lf 134702322458773)) (lf 1925351) (lf 3211529)) (node (node (lf 13624254603) (lf 950352990869733412) (lf 13624254603) (lf 13624254603)) (node (lf 125908377215173) (lf 1098969576328593446) (lf 125908377215173) (lf 125908377215173)) (lf 7449960523) (lf 3424599)) (node (node (lf 954862087250813060) (lf 1153051261139943532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 130306155323589) (lf 1098992666072973368) (lf 130306155323589) (lf 130306155323589)) (lf 66528305913909) (lf 13087719478)) (node (node (lf 57728185999399) (lf 7231970430594467725324) (lf 57728185999399) (lf 57728185999399)) (lf 12618104419557378146326) (lf 8523833403) (lf 12214255656))) (node (node (node (lf 2483101701) (lf 918844282663174216) (lf 2483101701) (lf 2483101701)) (node (lf 1107986125593821334) (lf 9445498667844487168036) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7315693637) (lf 3260709)) (node (node (lf 1171471) (lf 950373881725190182) (lf 1171471) (lf 1171471)) (node (lf 13490512007) (lf 9445795906519405789222) (lf 13490512007) (lf 13490512007)) (lf 13429788193594314408036) (lf 3342697)) (node (node (lf 118757524684948) (lf 747672308692598792) (lf 118757524684948) (lf 118757524684948)) (node (lf 113813078204559) (lf 9003056046445689634876) (lf 113813078204559) (lf 113813078204559)) (lf 139104664461493) (lf 16912769148)) (node (node (lf 1351821) (lf 6936714440123032567822) (lf 1351821) (lf 1351821)) (lf 729173) (lf 141304224719085) (lf 12080021550))) (node (node (node (lf 13221798021) (lf 1062965519663857672) (lf 13221798021) (lf 13221798021)) (node (lf 4094124085) (lf 1098968476816965668) (lf 4094124085) (lf 4094124085)) (lf 7449927719) (lf 3408183)) (node (node (lf 1155209) (lf 122607492333618) (lf 1155209) (lf 1155209)) (node (lf 128107132035271) (lf 9445777894319919530026) (lf 128107132035271) (lf 128107132035271)) (lf 69826438094895) (lf 3449251)) (node (node (lf 999903581552459918) (lf 7674692286165279014920) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7583965261) (lf 9445804952201567518828) (lf 7583965261) (lf 7583965261)) (lf 17114783987) (lf 13691453516)) (node (node (lf 92487031319406406334308386) (lf 9445615749340171108366) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1827037) (lf 14093889002893308969022) (lf 138550545711156))) (node (node (node (lf 1188989884648439812) (lf 1071972719187050508) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 17047216286) (lf 9002947946860493013028) (lf 17047216286) (lf 17047216286)) (lf 66527500509225) (lf 3424585)) (node (node (lf 1220629) (lf 1062972120223285308) (lf 1220629) (lf 1220629)) (node (lf 15772262603) (lf 9445777898717966041138) (lf 15772262603) (lf 15772262603)) (lf 70926084186193) (lf 1245219)) (node (node (lf 1026919682161262724) (lf 6567779557548658819084) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12544308436063486623812) (lf 113643749955258445145505848) (lf 12215107638)) (node (node (lf 64324987412517) (lf 7010564470111323176980) (lf 64324987412517) (lf 64324987412517)) (lf 1827023) (lf 8658083953) (lf 917562)))) (node (node (node (node (lf 1204357) (lf 139651802185806) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 9445831925420820168724) (lf 1499191) (lf 1499191)) (lf 1990891) (lf 3195149)) (node (node (lf 11476885643) (lf 122606552809508) (lf 11476885643) (lf 11476885643)) (node (lf 8412670172896167502018) (lf 7674692302657953431590) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906726059) (lf 3440987)) (node (node (lf 10671562903) (lf 6936615357632695353352) (lf 10671562903) (lf 10671562903)) (node (lf 8707800064226900869260) (lf 1153055653616320568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 112434676543674628493180980) (lf 13423370312)) (node (node (lf 57727112224777) (lf 9445579719443640451084) (lf 57727112224777) (lf 57727112224777)) (lf 2023641) (lf 16980599027) (lf 13825065000))) (node (node (node (lf 4630618117) (lf 1144050653250650224) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136309) (lf 7231925407792333471780) (lf 66524279136309) (lf 66524279136309)) (lf 15906709733) (lf 3211559)) (node (node (lf 1216014781350232070) (lf 950362886877184042) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1646665) (lf 9445534699940041080874) (lf 1646665) (lf 1646665)) (lf 13429788193594314358860) (lf 3309933)) (node (node (lf 483355) (lf 8560036922513145774088) (lf 483355) (lf 483355)) (node (lf 8781650092566125297806) (lf 9445804925813288452156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298276040563618382004) (lf 1294488)) (node (node (lf 1941645) (lf 9445498655749859262478) (lf 1941645) (lf 1941645)) (lf 991321) (lf 139104664527037) (lf 13825065006))) (node (node (node (lf 2617319431) (lf 950349690724188172) (lf 2617319431) (lf 2617319431)) (node (lf 1423205656064114740) (lf 8560136017098110894116) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 16577798375) (lf 3359035)) (node (node (lf 114358739894408) (lf 1099000916571226162) (lf 114358739894408) (lf 114358739894408)) (node (lf 128107668906181) (lf 846774590507515954) (lf 128107668906181) (lf 128107668906181)) (lf 139654017663206) (lf 3375485)) (node (node (lf 319523) (lf 9445579717244617195528) (lf 319523) (lf 319523)) (lf 14027448521) (lf 16577781943) (lf 16644243576)) (node (node (lf 819754100241744018) (lf 738671706507608084) (lf 819754100241744018) (lf 819754100241744018)) (lf 1810587) (lf 140204578889919) (lf 109963377180726))) (node (node (node (lf 1188989886728839172) (lf 950362884998135822) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 614467) (lf 9445804912619148918820) (lf 614467) (lf 614467)) (lf 108807751488355205487591464) (lf 3391821)) (node (node (lf 5704687637) (lf 1062972120357503038) (lf 5704687637) (lf 5704687637)) (node (lf 15772246155) (lf 882808885621522488) (lf 15772246155) (lf 15772246155)) (lf 13577380161132323209296) (lf 1294371)) (node (node (lf 88859811084653856798556166) (lf 6936723446222775697420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 134704470204565) (lf 141303956283625) (lf 13825720398)) (node (node (lf 31339638464533) (lf 882786895388934164) (lf 31339638464533) (lf 31339638464533)) (lf 193522637144144) (lf 8658034801) (lf 112163608428616)))) (node (node (node (node (lf 1335431) (lf 139652204838996) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407855654) (lf 7010510435711887654948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990819) (lf 3293455)) (node (node (lf 5167489035) (lf 1044951123033391140) (lf 5167489035) (lf 5167489035)) (node (lf 8412670172895966150788) (lf 9445579733737291612198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846250155) (lf 3408225)) (node (node (lf 12282159251) (lf 6125057697579801018376) (lf 12282159251) (lf 12282159251)) (node (lf 1695823) (lf 8707746011679214305340) (lf 1695823) (lf 1695823)) (lf 139104664576181) (lf 13826023502)) (node (node (lf 10994736874783047434250) (lf 9445669791436188024844) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1728663) (lf 2072701) (lf 16912449576))) (node (node (node (lf 10000343173) (lf 950349690455752712) (lf 10000343173) (lf 10000343173)) (node (lf 11511308765289750364200) (lf 8781451909986754379812) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 16443613413) (lf 3162411)) (node (node (lf 10671480967) (lf 950373881993625642) (lf 10671480967) (lf 10671480967)) (node (lf 57729259970569) (lf 7674692304856976687146) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413930598604) (lf 3375473)) (node (node (lf 172045) (lf 7674647250169005228040) (lf 172045) (lf 172045)) (node (lf 44535523156041) (lf 8707908142365311565886) (lf 44535523156041) (lf 44535523156041)) (lf 2023543) (lf 109961363914792)) (node (node (lf 25841409253391) (lf 846754799298215950) (lf 25841409253391) (lf 25841409253391)) (lf 14564368537) (lf 9445872513900345000124) (lf 16912449582))) (node (node (node (lf 13355786375) (lf 116007872430092) (lf 13355786375) (lf 13355786375)) (node (lf 34638576148527) (lf 9445579732637779984420) (lf 34638576148527) (lf 34638576148527)) (lf 16040911015) (lf 3522875)) (node (node (lf 3422773267) (lf 116012436029496) (lf 3422773267) (lf 3422773267)) (node (lf 8560262142083443769540) (lf 7010609522600271380530) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856946281) (lf 3473789)) (node (node (lf 1368227) (lf 9002947931467330224136) (lf 1368227) (lf 1368227)) (lf 696403) (lf 70926621122617) (lf 10603577384)) (node (node (lf 1089971177395601554) (lf 9002749779680795328532) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1728667) (lf 9445881521099733975230) (lf 136351656640566))) (node (node (node (lf 10268778629) (lf 950352989795991572) (lf 10268778629) (lf 10268778629)) (node (lf 1613893) (lf 801731996895559718) (lf 1613893) (lf 1613893)) (lf 1117020816129425608) (lf 3457359)) (node (node (lf 99516071190661) (lf 1153044112905076798) (lf 99516071190661) (lf 99516071190661)) (node (lf 59928551710733) (lf 1071960072789655608) (lf 59928551710733) (lf 59928551710733)) (lf 16443662515) (lf 1597480)) (node (node (lf 126456052375714) (lf 9002812825677532119052) (lf 126456052375714) (lf 126456052375714)) (lf 9002984002601856041108) (lf 1153058410315284712) (lf 16912728188)) (node (node (lf 64324987297813) (lf 1071938082557067284) (lf 64324987297813) (lf 64324987297813)) (lf 876647) (lf 17249059064) (lf 136352864600136)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (node (lf 105015642742935) (lf 6567806592340562624548) (lf 105015642742935) (lf 105015642742935)) (lf 7315726437) (lf 3522845)) (node (node (lf 13758472331) (lf 1153044111160246308) (lf 13758472331) (lf 13758472331)) (node (lf 4899528711) (lf 9445615762534310641702) (lf 4899528711) (lf 4899528711)) (lf 68727060930667) (lf 3514795)) (node (node (lf 84122774184073) (lf 7010501413119470108680) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912858300615) (lf 8781587031169715273788) (lf 114912858300615) (lf 114912858300615)) (lf 136905641205973) (lf 1597552)) (node (node (lf 1548459) (lf 666610813934665742) (lf 1548459) (lf 1548459)) (lf 2023623) (lf 14020102025499227553852) (lf 113257214492712))) (node (node (node (lf 11074117765) (lf 1004407179635572744) (lf 11074117765) (lf 11074117765)) (node (lf 94905178124558541550665770) (lf 855774093315080228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15369543845) (lf 3326251)) (node (node (lf 1171597) (lf 1098994318964588586) (lf 1171597) (lf 1171597)) (node (lf 99135754527527676485861384) (lf 9445579735936314867754) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129856897071) (lf 3277173)) (node (node (lf 1279055281267048460) (lf 1044909887320424456) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 62127843434569) (lf 9445777915210640457808) (lf 62127843434569) (lf 62127843434569)) (lf 16712130803) (lf 12080840756)) (node (node (lf 61026049777679) (lf 8707709957593427836942) (lf 61026049777679) (lf 61026049777679)) (lf 1007699) (lf 2089087) (lf 109963242962996))) (node (node (node (lf 13356032135) (lf 950367282910494732) (lf 13356032135) (lf 13356032135)) (node (lf 140200551833759) (lf 9445588739837034741796) (lf 140200551833759) (lf 140200551833759)) (lf 66528037642343) (lf 3227973)) (node (node (lf 12013707411) (lf 1004407183125233724) (lf 12013707411) (lf 12013707411)) (node (lf 1663051) (lf 8781505960878864318514) (lf 1663051) (lf 1663051)) (lf 62129856913489) (lf 3383707)) (node (node (lf 10773132748219717271556) (lf 6936642381429482881036) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1990867) (lf 113643749955258445950943320) (lf 10604118056)) (node (node (lf 31339638579221) (lf 9445480644649884631060) (lf 31339638579221) (lf 31339638579221)) (lf 9224371956932425629850) (lf 70927023841401) (lf 13422362682))) (node (node (node (lf 2885787659) (lf 1044951121959649300) (lf 2885787659) (lf 2885787659)) (node (lf 97926681079912863791333380) (lf 9445534697741017825318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136355080093896) (lf 3473749)) (node (node (lf 810731505810817156) (lf 1062965524495695952) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 59928551661581) (lf 1071961172301299768) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 1597486)) (node (node (lf 31338833174565) (lf 936825693676175372) (lf 31338833174565) (lf 31338833174565)) (lf 680007) (lf 1153058410180968664) (lf 136350046027888)) (node (node (lf 99517816152213) (lf 8560136008302017871892) (lf 99517816152213) (lf 99517816152213)) (lf 1925349) (lf 3252619) (lf 116561923440716))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116562057658446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675319574692) (lf 9002947938064399990804) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1990887) (lf 3227913)) (node (node (lf 10403045515) (lf 950357388916310052) (lf 10403045515) (lf 10403045515)) (node (lf 117111478853765) (lf 1153012772662345766) (lf 117111478853765) (lf 117111478853765)) (lf 7449960491) (lf 3490135)) (node (node (lf 1237015) (lf 1153051261945249900) (lf 1237015) (lf 1237015)) (node (lf 114912724033677) (lf 1062977062656868408) (lf 114912724033677) (lf 114912724033677)) (lf 68727329169461) (lf 1335354)) (node (node (lf 57727112241161) (lf 7674692288364302270476) (lf 57727112241161) (lf 57727112241161)) (lf 1777875) (lf 8255332411) (lf 475176))) (node (node (node (lf 4630585349) (lf 927851481917931592) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974220062870) (lf 801730897383931940) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7315693605) (lf 3309861)) (node (node (lf 43433863536651) (lf 1062965521677123622) (lf 43433863536651) (lf 43433863536651)) (node (lf 15503843527) (lf 801734195918815274) (lf 15503843527) (lf 15503843527)) (lf 13429734148749317144652) (lf 3178861)) (node (node (lf 972861642219094152) (lf 6936723444023752441864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 131405532684431) (lf 9445777904215524180028) (lf 131405532684431) (lf 131405532684431)) (lf 139104664330421) (lf 16913031292)) (node (node (lf 1941669) (lf 9445471634152094990350) (lf 1941669) (lf 1941669)) (lf 5973385289) (lf 141304224719069) (lf 12214255662))) (node (node (node (lf 7231862348606289805445) (lf 1071972718918615048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 68723570860085) (lf 1153011673150717988) (lf 68723570860085) (lf 68723570860085)) (lf 7986798631) (lf 3424567)) (node (node (lf 14026907785) (lf 950363986925699122) (lf 14026907785) (lf 14026907785)) (node (lf 128106595147913) (lf 9445795908718429044778) (lf 128106595147913) (lf 128106595147913)) (lf 110620845065368920025317422) (lf 3506553)) (node (node (lf 999903581552427150) (lf 8560136001704948105224) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7583965257) (lf 9445831973799331790956) (lf 7583965257) (lf 7583965257)) (lf 16577880247) (lf 13825671246)) (node (node (lf 92487031301390908245950482) (lf 9445669792535699652622) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810643) (lf 141304358985967) (lf 139650057355316))) (node (node (node (lf 9740205152082650513412) (lf 1098994316951322636) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 139650796011678) (lf 9445669804630327558180) (lf 139650796011678) (lf 139650796011678)) (lf 108807751488355205487820840) (lf 3244363)) (node (node (lf 5704425491) (lf 1153037515701092412) (lf 5704425491) (lf 5704425491)) (node (lf 13758980235) (lf 9003074055346641010738) (lf 13758980235) (lf 13758980235)) (lf 70926084153425) (lf 1335448)) (node (node (lf 1368103) (lf 7231862344203410636812) (lf 1368103) (lf 1368103)) (lf 12544182333624451366932) (lf 113643749955257345633878072) (lf 1294394)) (node (node (lf 64324987412501) (lf 9002812830075578630164) (lf 64324987412501) (lf 64324987412501)) (lf 2089183) (lf 70926889590897) (lf 16643981370)))) (node (node (node (node (lf 1335429) (lf 14227996756) (lf 1335429) (lf 1335429)) (node (lf 31339772796967) (lf 6567788577942053109796) (lf 31339772796967) (lf 31339772796967)) (lf 1925315) (lf 3244301)) (node (node (lf 13624500363) (lf 950363985986175012) (lf 13624500363) (lf 13624500363)) (node (lf 7822338331541218279556) (lf 8560136018197622521894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16846282987) (lf 3490139)) (node (node (lf 10268893319) (lf 666607515399782408) (lf 10268893319) (lf 10268893319)) (node (lf 8707854109071898132620) (lf 9445588753031174275132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104933028083) (lf 13691543628)) (node (node (lf 57728185999369) (lf 9445615748240659480588) (lf 57728185999369) (lf 57728185999369)) (lf 1777815) (lf 16980599019) (lf 14227767336))) (node (node (node (lf 2483200005) (lf 9372081032898448162936) (lf 2483200005) (lf 2483200005)) (node (lf 66524279136297) (lf 7674647265562168016932) (lf 66524279136297) (lf 66524279136297)) (lf 16443580645) (lf 3227943)) (node (node (lf 9961593105863866925062) (lf 950363986388828202) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 57729259986953) (lf 846770192461004842) (lf 57729259986953) (lf 57729259986953)) (lf 16980484331) (lf 3342701)) (node (node (lf 10671579283) (lf 9445480638052814864392) (lf 10671579283) (lf 10671579283)) (node (lf 8781650092566125265038) (lf 9445831947411052724284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9150688575524852891828) (lf 10604445808)) (node (node (lf 15906152589) (lf 801718802756026382) (lf 15906152589) (lf 15906152589)) (lf 8120901705) (lf 139104664395965) (lf 14227767342))) (node (node (node (lf 2617368583) (lf 950350790235832332) (lf 2617368583) (lf 2617368583)) (node (lf 16980091061) (lf 8707709969688055742500) (lf 16980091061) (lf 16980091061)) (lf 15638257863) (lf 3391803)) (node (node (lf 1204243) (lf 1153044112099770418) (lf 1204243) (lf 1204243)) (node (lf 128106595131529) (lf 855781789896474674) (lf 128106595131529) (lf 128106595131529)) (lf 131407344877774) (lf 3391869)) (node (node (lf 352291) (lf 7674728314962298044424) (lf 352291) (lf 352291)) (lf 14027432137) (lf 2039929) (lf 16912679036)) (node (node (lf 1089971177462849698) (lf 7010501419716539875348) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 2056415) (lf 140204578824383) (lf 113261912113206))) (node (node (node (lf 10268778631) (lf 1153044109683851278) (lf 10268778631) (lf 10268778631)) (node (lf 1614019) (lf 9445831934216913190948) (lf 1614019) (lf 1614019)) (lf 108807751488355205353373736) (lf 3440973)) (node (node (lf 99516071190675) (lf 1071979319612260414) (lf 99516071190675) (lf 99516071190675)) (node (lf 8634004080183119200394) (lf 936852081955274808) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13577380161132188991568) (lf 1335454)) (node (node (lf 88859811120682653817520134) (lf 7674593209172499939340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9003002018649834406084) (lf 136905641238745) (lf 14228373588)) (node (node (lf 64325255864357) (lf 936830091722686484) (lf 64325255864357) (lf 64325255864357)) (lf 843877) (lf 141304359002361) (lf 113263120072776)))) (node (node (node (node (lf 1597575) (lf 16643981424) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407855638) (lf 7674593222366639472676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1597603) (lf 3326223)) (node (node (lf 5167489029) (lf 1071972720797663268) (lf 5167489029) (lf 5167489029)) (node (lf 1630279) (lf 7674701309857208188966) (lf 1630279) (lf 1630279)) (lf 15772246187) (lf 3440993)) (node (node (lf 10671546503) (lf 6567779555349635563528) (lf 10671546503) (lf 10671546503)) (node (lf 61028331806735) (lf 9445615774628938547260) (lf 61028331806735) (lf 61028331806735)) (lf 139104933028069) (lf 14228414548)) (node (node (lf 10994736881380117200906) (lf 9445777877827245113356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1827015) (lf 70926889492541) (lf 17046683688))) (node (node (node (lf 11074084997) (lf 950352988990685192) (lf 11074084997) (lf 11074084997)) (node (lf 1405189058262892584) (lf 9002812838871671652388) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 15906676933) (lf 3195179)) (node (node (lf 13892706439) (lf 1044951123436044330) (lf 13892706439) (lf 13892706439)) (node (lf 57729796874249) (lf 8560136020396645777450) (lf 57729796874249) (lf 57729796874249)) (lf 1957999) (lf 3457393)) (node (node (lf 499733) (lf 9002812823478508863496) (lf 499733) (lf 499733)) (node (lf 5436465229) (lf 9445669822222513602628) (lf 5436465229) (lf 5436465229)) (lf 8523817079) (lf 112160387203112)) (node (node (lf 61026049810471) (lf 1098956382189060110) (lf 61026049810471) (lf 61026049810471)) (lf 16711885001) (lf 9445872513899808129212) (lf 17046683694))) (node (node (node (lf 11208351879) (lf 950362884863918092) (lf 11208351879) (lf 11208351879)) (node (lf 69823216705591) (lf 7674701308757696561188) (lf 69823216705591) (lf 69823216705591)) (lf 16577781927) (lf 3178813)) (node (node (lf 82814444134824463330082835) (lf 134154579509304) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7969930299079227113608) (lf 8781496953679609561138) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 70926084202605) (lf 3506557)) (node (node (lf 1400995) (lf 9445777875628221857800) (lf 1400995) (lf 1400995)) (lf 679955) (lf 66528306077753) (lf 1294376)) (node (node (lf 1482805) (lf 9445471637450629873684) (lf 1482805) (lf 1482805)) (lf 2056395) (lf 9445881518900173848766) (lf 138550679928886))) (node (node (node (lf 13490135177) (lf 950362885400789012) (lf 13490135177) (lf 13490135177)) (node (lf 46734412161093) (lf 6936777503711955402790) (lf 46734412161093) (lf 46734412161093)) (lf 136355080093924) (lf 3375445)) (node (node (lf 117108257235077) (lf 950373883738456132) (lf 117108257235077) (lf 117108257235077)) (node (lf 59928820162629) (lf 1098981670956531768) (lf 59928820162629) (lf 59928820162629)) (lf 16577880243) (lf 13087146024)) (node (node (lf 126455045701766) (lf 9445534683447366664204) (lf 126455045701766) (lf 126455045701766)) (lf 729171) (lf 1153058410315284696) (lf 17046945918)) (node (node (lf 93091568025198314593337364) (lf 1098959680723943444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 942183) (lf 17249042680) (lf 138551887888456)))) (node (node (node (node (lf 7158066364012550996100) (lf 139654620758136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855784546461073558) (lf 765702100364902436) (lf 855784546461073558) (lf 855784546461073558)) (lf 7852597349) (lf 3178789)) (node (node (lf 1155205) (lf 950352991003951142) (lf 1155205) (lf 1155205)) (node (lf 5302181895) (lf 8560226090190170095654) (lf 5302181895) (lf 5302181895)) (lf 68727060930661) (lf 3162467)) (node (node (lf 119307280490633) (lf 7674584199774221926408) (lf 119307280490633) (lf 119307280490633)) (node (lf 131405666967751) (lf 9445669817824467091516) (lf 131405666967751) (lf 131405666967751)) (lf 136905641205941) (lf 16643981347)) (node (node (lf 1400973) (lf 9445399576558056931342) (lf 1400973) (lf 1400973)) (lf 1630359) (lf 14020102025498824900668) (lf 1144027563506122792))) (node (node (node (lf 13221601413) (lf 950373879711924232) (lf 13221601413) (lf 13221601413)) (node (lf 94905178124558541550665754) (lf 936838887815708708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449944167) (lf 3162419)) (node (node (lf 14026924173) (lf 1153037514493132842) (lf 14026924173) (lf 14026924173)) (node (lf 114912455614661) (lf 7674701312056231444522) (lf 114912455614661) (lf 114912455614661)) (lf 69826572574799) (lf 3252619)) (node (node (lf 105014031999119) (lf 1062924286098341896) (lf 105014031999119) (lf 105014031999119)) (node (lf 7583965263) (lf 9445795929609149972560) (lf 7583965263) (lf 7583965263)) (lf 17114800375) (lf 12215058486)) (node (node (lf 1466419) (lf 8781496933888400261134) (lf 1466419) (lf 1466419)) (lf 1007691) (lf 14093889002893577470062) (lf 116560312827956))) (node (node (node (lf 7305658333200028598407) (lf 950373879980359692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819284126) (lf 9445615761434799013924) (lf 12819284126) (lf 12819284126)) (lf 66528037642313) (lf 3293509)) (node (node (lf 12013723795) (lf 950367286131720252) (lf 12013723795) (lf 12013723795)) (node (lf 5302231115) (lf 9445588747533616136242) (lf 5302231115) (lf 5302231115)) (lf 70926084202577) (lf 3408255)) (node (node (lf 10773348921001831055364) (lf 7231790286609372577804) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1728659) (lf 113643749955258445950943288) (lf 136350046027816)) (node (node (lf 64325255864371) (lf 765693304271880212) (lf 64325255864371) (lf 64325255864371)) (lf 14832804045) (lf 8658083965) (lf 13690830906))) (node (node (node (lf 2885804043) (lf 1062965520469164052) (lf 2885804043) (lf 2885804043)) (node (lf 97926681115943859833552900) (lf 846767993437749286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136355080077512) (lf 3490133)) (node (node (lf 954846693886673028) (lf 1071972723750453328) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12249124497688531386436) (lf 1098982770468175928) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 66528306159669) (lf 12080930868)) (node (node (lf 22542605918217) (lf 1062926485121597452) (lf 22542605918217) (lf 22542605918217)) (lf 974919) (lf 2056315) (lf 376872)) (node (node (lf 134702322573461) (lf 8707709960891962720276) (lf 134702322573461) (lf 134702322573461)) (lf 1990885) (lf 3293443) (lf 13691125836))))) (node (node (node (node (node (lf 1106053) (lf 13825343566) (lf 1106053) (lf 1106053)) (node (lf 1098977826827436180) (lf 9445777882225291624468) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1892547) (lf 3293449)) (node (node (lf 11476787339) (lf 1004400584444756004) (lf 11476787339) (lf 11476787339)) (node (lf 125908377247941) (lf 7010609516003201613862) (lf 125908377247941) (lf 125908377247941)) (lf 16040960235) (lf 3359067)) (node (node (lf 3691175943) (lf 6936606350433440595976) (lf 3691175943) (lf 3691175943)) (node (lf 130305886822541) (lf 1153049056546455608) (lf 130305886822541) (lf 130305886822541)) (lf 112434676557187077582389300) (lf 1597498)) (node (node (lf 31338833158153) (lf 8560136003903971360780) (lf 31338833158153) (lf 31338833158153)) (lf 1827033) (lf 8255266875) (lf 13422362664))) (node (node (node (lf 1409392645) (lf 927853680941187148) (lf 1409392645) (lf 1409392645)) (node (lf 9076653868811560468630) (lf 6936777502612443775012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564517) (lf 3326245)) (node (node (lf 43433863536647) (lf 950357389318963242) (lf 43433863536647) (lf 43433863536647)) (node (lf 13893165191) (lf 6936777505910978658346) (lf 13893165191) (lf 13893165191)) (lf 13429788193594314408012) (lf 3195245)) (node (node (lf 118757524684936) (lf 7010510420318724866056) (lf 118757524684936) (lf 118757524684936)) (node (lf 8781650092566125297862) (lf 8781713131959281877052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298276040563618513108) (lf 17046986878)) (node (node (lf 1548429) (lf 6936723447322287325198) (lf 1548429) (lf 1548429)) (lf 8120901717) (lf 141304224719037) (lf 475182))) (node (node (node (lf 1105927) (lf 1098994316682887176) (lf 1105927) (lf 1105927)) (node (lf 8389107771) (lf 7231970443788607258660) (lf 8389107771) (lf 8389107771)) (lf 6912794663) (lf 3211577)) (node (node (lf 1712269) (lf 1004407182454145074) (lf 1712269) (lf 1712269)) (node (lf 128107132035269) (lf 9445804915917683802154) (lf 128107132035269) (lf 128107132035269)) (lf 140203773485263) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 8707709954294892953608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912858317001) (lf 17114783975) (lf 14228324436)) (node (node (lf 100617462112403) (lf 9445795893325266255886) (lf 100617462112403) (lf 100617462112403)) (lf 1810635) (lf 141304358985919) (lf 9298077846437966217268))) (node (node (node (lf 9740205152082650513412) (lf 1153044109549633548) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 139650796011678) (lf 9445777891021384646692) (lf 139650796011678) (lf 139650796011678)) (lf 108807456308923179341512744) (lf 3293515)) (node (node (lf 3556941829) (lf 1153044112770859068) (lf 3556941829) (lf 3556941829)) (node (lf 15772278987) (lf 9003083062545895768114) (lf 15772278987) (lf 15772278987)) (lf 111225898279995991999184976) (lf 1245251)) (node (node (lf 30239724216359) (lf 9002749775282748817420) (lf 30239724216359) (lf 30239724216359)) (lf 12544308436063486623764) (lf 136905775554793) (lf 13423067208)) (node (node (lf 33538930286629) (lf 9445534687845413175316) (lf 33538930286629) (lf 33538930286629)) (lf 1826975) (lf 8658067577) (lf 16912449594)))) (node (node (node (node (lf 1138823) (lf 136353669906516) (lf 1138823) (lf 1138823)) (node (lf 34638441930791) (lf 747687701855387684) (lf 34638441930791) (lf 34638441930791)) (lf 1925283) (lf 3293453)) (node (node (lf 7453250302387237781643) (lf 1004407181514620964) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8412634141899923931268) (lf 8707709970787567370278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943819) (lf 3318163)) (node (node (lf 12282175639) (lf 6936642379230459625480) (lf 12282175639) (lf 12282175639)) (node (lf 8707854107422429315212) (lf 7674728343549600366652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641320629) (lf 13691805772)) (node (node (lf 32438747488267) (lf 8560226075896518934540) (lf 32438747488267) (lf 32438747488267)) (lf 1728711) (lf 17114816755) (lf 917544))) (node (node (node (lf 4630683653) (lf 950336496316022792) (lf 4630683653) (lf 4630683653)) (node (lf 66524279119913) (lf 8560090981101837107236) (lf 66524279119913) (lf 66524279119913)) (lf 15638241477) (lf 3309863)) (node (node (lf 10671480971) (lf 1004407181917274154) (lf 10671480971) (lf 10671480971)) (node (lf 57729796874309) (lf 1098971775351849002) (lf 57729796874309) (lf 57729796874309)) (lf 16980484325) (lf 3285391)) (node (node (lf 10671579275) (lf 6936741458422261956616) (lf 10671579275) (lf 10671579275)) (node (lf 8781650092016033906830) (lf 8707800055974254477374) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298262528114529304756) (lf 98966247473192)) (node (node (lf 1062952877562298508) (lf 6936777490517815869454) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 14564368585) (lf 9445872513900345131228) (lf 917550))) (node (node (node (lf 10134560903) (lf 950352989259120652) (lf 10134560903) (lf 10134560903)) (node (lf 16912982196) (lf 8781496945983028166692) (lf 16912982196) (lf 16912982196)) (lf 15638257831) (lf 3440955)) (node (node (lf 3422724115) (lf 116011227922488) (lf 3422724115) (lf 3422724115)) (node (lf 128107668971721) (lf 1098976173398360114) (lf 128107668971721) (lf 128107668971721)) (lf 139654017663182) (lf 3416479)) (node (node (lf 417827) (lf 8560226073697495678984) (lf 417827) (lf 417827)) (lf 114912791199944) (lf 66528440393785) (lf 17046896766)) (node (node (lf 8929043885775664726162) (lf 7231862348601457147924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728715) (lf 140204310388927) (lf 116560447045686))) (node (node (node (lf 13490004103) (lf 950349691261059092) (lf 13490004103) (lf 13490004103)) (node (lf 1630403) (lf 6936741474914936373286) (lf 1630403) (lf 1630403)) (lf 136904835915977) (lf 3457357)) (node (node (lf 117108257235091) (lf 1099000917376532542) (lf 117108257235091) (lf 117108257235091)) (node (lf 1679437) (lf 1044938474622779448) (lf 1679437) (lf 1679437)) (lf 7852679219) (lf 1597598)) (node (node (lf 127005875298439) (lf 9445480640251838119948) (lf 127005875298439) (lf 127005875298439)) (lf 8117540287063797563540) (lf 141303956185305) (lf 1294448)) (node (node (lf 64325255864341) (lf 1044916484390191124) (lf 64325255864341) (lf 64325255864341)) (lf 876645) (lf 141304291885304) (lf 116561655005256)))) (node (node (node (node (lf 1204363) (lf 16912449648) (lf 1204363) (lf 1204363)) (node (lf 105015642841255) (lf 8560036937906308562980) (lf 105015642841255) (lf 105015642841255)) (lf 8929278100447367282850) (lf 3358995)) (node (node (lf 1207006482449645572) (lf 1098994318561935396) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 5302198343) (lf 9002866883166711824422) (lf 5302198343) (lf 5302198343)) (lf 9224444023324234301610) (lf 3473761)) (node (node (lf 12282224791) (lf 738665109437841416) (lf 12282224791) (lf 12282224791)) (node (lf 12322920481182758551622) (lf 8560226102284798001212) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 139104933028053) (lf 14228676692)) (node (node (lf 128654337392778) (lf 9445795892225754628108) (lf 128654337392778) (lf 128654337392778)) (lf 2023647) (lf 68727329366077) (lf 109958679560232))) (node (node (node (lf 13221568645) (lf 950362884595482632) (lf 13221568645) (lf 13221568645)) (node (lf 33539064487979) (lf 9445534696641506197540) (lf 33539064487979) (lf 33539064487979)) (lf 16443547845) (lf 3244331)) (node (node (lf 13892837519) (lf 1062965521945559082) (lf 13892837519) (lf 13892837519)) (node (lf 99135754527527676485877828) (lf 8707709972986590625834) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856929871) (lf 3482023)) (node (node (lf 499725) (lf 846751500763332616) (lf 499725) (lf 499725)) (node (lf 62127843434573) (lf 9445795923012080205892) (lf 62127843434573) (lf 62127843434573)) (lf 8121147447) (lf 136349643374632)) (node (node (lf 34637770743823) (lf 7674692289463813898254) (lf 34637770743823) (lf 34637770743823)) (lf 14564270233) (lf 9335178535360133824700) (lf 100067638165556))) (node (node (node (lf 13355835527) (lf 950363984375562252) (lf 13355835527) (lf 13355835527)) (node (lf 69823216705583) (lf 8781505953182282924068) (lf 69823216705583) (lf 69823216705583)) (lf 15503777959) (lf 3350935)) (node (node (lf 10134659219) (lf 134155384815672) (lf 10134659219) (lf 10134659219)) (node (lf 8560262138234951729288) (lf 9002857882564526833714) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856946257) (lf 3539325)) (node (node (lf 1466531) (lf 6051198665889813790732) (lf 1466531) (lf 1466531)) (lf 1745107) (lf 66528305946681) (lf 109961766567976)) (node (node (lf 33538930286643) (lf 6567788569145960087572) (lf 33538930286643) (lf 33538930286643)) (lf 1663131) (lf 9408965512754617893054) (lf 139650191573046))) (node (node (node (lf 900803497552822404) (lf 1004407180440879124) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 55530505183301) (lf 7010564480006927826982) (lf 55530505183301) (lf 55530505183301)) (lf 128108541542600) (lf 3391829)) (node (node (lf 117110136316053) (lf 1062965523690389572) (lf 117110136316053) (lf 117110136316053)) (node (lf 44535388872717) (lf 1153024867290284088) (lf 44535388872717) (lf 44535388872717)) (lf 16846315699) (lf 1335342)) (node (node (lf 1035927981061849222) (lf 846753699786588172) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 729159) (lf 1121531563521933528) (lf 109961766895688)) (node (node (lf 103915996995733) (lf 1153002877057695764) (lf 103915996995733) (lf 103915996995733)) (lf 106994141370981130044981282) (lf 3162371) (lf 139651399532616)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (node (lf 1107989974220161190) (lf 6936741473815424745508) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7047258149) (lf 3195173)) (node (node (lf 13758472325) (lf 855775194236043302) (lf 13758472325) (lf 13758472325)) (node (lf 13893181639) (lf 9445669805729839185958) (lf 13893181639) (lf 13893181639)) (lf 62129722662989) (lf 3309923)) (node (node (lf 84122707067016) (lf 8560027915313891016712) (lf 84122707067016) (lf 84122707067016)) (node (lf 131405666967695) (lf 8707908141265799938108) (lf 131405666967695) (lf 131405666967695)) (lf 136905641074869) (lf 16644333688)) (node (node (lf 1941675) (lf 6567779558648170446862) (lf 1941675) (lf 1941675)) (lf 2023575) (lf 141304224768189) (lf 116555749425192))) (node (node (node (lf 11074183301) (lf 1044951121154342920) (lf 11074183301) (lf 11074183301)) (node (lf 94905178124558541550600218) (lf 1044925280483213348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047274567) (lf 3506485)) (node (node (lf 1171593) (lf 97862105366578) (lf 1171593) (lf 1171593)) (node (lf 128106595147973) (lf 9445615764733333897258) (lf 128106595147973) (lf 128106595147973)) (lf 69826572574767) (lf 3408249)) (node (node (lf 999886538786652302) (lf 1152996279987929096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5436448841) (lf 9445795942803289505896) (lf 5436448841) (lf 5436448841)) (lf 16712130791) (lf 1245242)) (node (node (lf 32439284441139) (lf 9445579720543152078862) (lf 32439284441139) (lf 32439284441139)) (lf 1007643) (lf 14093889002893577470014) (lf 12080513076))) (node (node (node (lf 1122313) (lf 1044951121422778380) (lf 1122313) (lf 1122313)) (node (lf 17047216310) (lf 8560226089090658467876) (lf 17047216310) (lf 17047216310)) (lf 66528037642281) (lf 3342661)) (node (node (lf 12013756563) (lf 950373883201585212) (lf 12013756563) (lf 12013756563)) (node (lf 99740291179273090748661770) (lf 8560172053591711318066) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 70926084186217) (lf 3473791)) (node (node (lf 88255274414891845003001860) (lf 8559955859918876213260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 64327403610181) (lf 113643749955258445950812216) (lf 1294382)) (node (node (lf 33538661834789) (lf 9445498659048394145812) (lf 33538661834789) (lf 33538661834789)) (lf 16980353237) (lf 70927023808625) (lf 13825065018))) (node (node (node (lf 5033517067) (lf 1071972719723921428) (lf 5033517067) (lf 5033517067)) (node (lf 117111747322053) (lf 855775192826708006) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 3539285)) (node (node (lf 954862087250813074) (lf 1153037517043269712) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12248998395249496195084) (lf 1153025966801928248) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 68727597867093) (lf 13087703092)) (node (node (lf 57727112241189) (lf 1098955282677432332) (lf 57727112241189) (lf 57727112241189)) (lf 581655) (lf 8523849851) (lf 139646432821288)) (node (node (lf 134702859460773) (lf 9445579723841686962196) (lf 134702859460773) (lf 134702859460773)) (lf 1876163) (lf 3350935) (lf 136353133035596))))))
set_option maxRecDepth 524288 in
private def p18858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x312633e86d4988f10c423b4bc38b3203ac5e146618cc20ada2b0cc030ac102be0578c45816600725fcc3ab0bce2fe2621c22d0a6e157a5fccc170b311b3635f855a8cef14d42ed857f074e13fc2af86bf0d9e19dc3668bf8988303dc6054c3f868a13aa2c6c58d0b16105a331c6c30cc530f620b8bb30a7615c230dc6590c3530ee085807502411b6636d86d90b7d30e628c85749777160c12a85390b7d19365dd864c986f15042bc4c358b0609545fb4c338a3215ca5efc3e7053e0d2c5ef4c31845a14dc2b14c2f9802049a5fac3b317e92e7e1f3825b173d30b604f801c86cb0d4c1b24beb87622faa615c579089a0e82614c5ed0bfb14f42ba4005800a1a3c2fe4bf58a4a2fd21b8c35707be0dc2613c18d124130961ce81208cfb1a6c33e46718db619c25f5c35717d5308e1a983a701d6140c1b34bd986ae2f625d2c35717491ad635b86b498430e341cf8574952f29dc54b81e314250db61f085ae85070a0c1b64c1f87ca17b429e85d297d7145c5f54c1d951e0be44b54bf586ae0f7c5fa4c1b82160f9c09f8127024602bc0768c0098330d5c5fa4c178abe087e10f86cc982b300c2af40f181f203c400e4c1387be16da608c2e107b5087e36786be843b08741cf821e981f16042808c0d848a1662605c10f18130ecc0914c0786a613fc1b34c0580ea2d7a601c46b0d7d3006039806d00392ffe1db81228c8708f43218bfd8d9e1932320c6db0c811a0636d868107050dc61d983708ce71adc3394bfb874e2fe61a984ff0b3204d41b34bf7837e04a25fac0f706e12fce1d4834507d52fc605b8b5697df113c23b4bed8a8215d25f5c3df06e12fa6076801c97cf0f642d946458d8619125f2c53f0a76105a5f1c5910b1e105a5f0c35b0b1e13e25efc0b706512f761ab83dd06e12f6e1ab837097b309fc1b64bd786920b841844bd586ae0db234cc69b0d312f4e06d81ca8a3b112421584768a1f143c28e841697a30ee409145c1897e17025e7c3b917692f3609780af027d2f2e3488bc98db61b625e3c29f05b12f1636786cc97871b445df83668cf319e42cc86c30da12f0615d86618cee1b3c3304bbf8d8619e25dec6cd17771b3c36e4bb98216048a5dbc4490ba12ed608781229767143428a84168c331b3c30c46c58d321a6c3624bb1821e15241104baf8afe16625d6c53d1757147c5d4c3b10ae92e9e097814082bb00c40ae4ba587ba09fc1b74ba380ca18a631486c70c01115e22b845507412e8624884ca973f15242e9440f883a1544232417782a6115c0bb41d18816103c06f81d0973b10ac23a4b9b885a11d25cac1d517292e6622984ca972f0ed41d046478772049211ac61f0d92191c11a4b958b26093a5c3c157170d2e4e21b8528846b155411a4b918aa6141a5c7c485037201f40c94231841608c20e9c15703a52e362278952971713cc5bd4b898892132a5c3c0db03fa2d525c2c07d0366064a5c1c157042e05ca5c0c04102012dfe188861c8cbb1a3c32e492982fe24a25bec48109510a8e151801c96f7036c5bcc15703a12dde1d783a096c710b423b417780b605da2bdc04116c515ce2b9838b0af51a8635e86a08c171b2430545f78c6e17ec3bc43078bee00120e1c14b041a070a149c26d060e0a4a31ec6c70c792dd62e4825e8b730f5418645b18b620f242dc4b7384da0a4a5b8c05b07412dbe2e484ca96d7112423b4b69889211d235dc6af0d751ab6240814d00f60bec356495380aa05d23bdc17102e6003c20181968d5b1dec0c945ff8bfe1ab24a8c6c70c5125360a880430876058a499c42104d200ac17d827d0a0a12a2316c4490ad611d22fdc5fb0c5924c61378057064a1144154491189e614a231ac5a70ad614a2315c62b0d9218d232ac3110ca92426136804308760a3a352c5c90be518ce136804308760a42188c6c70c650c2e18883c7061517e60a881a10346250c4848b6b0d4a253421d85f902c521661db82d88bf306944a881a11286068c4848199126201ec2fc8b688d571aac307c68f0c1d17e60ea8481029a07ec101893312a608dc2cb81950c6617e432a824a8d4b068c4848199126201ec0d28951090205340d0894308460bec42c8b6f126608dc0ca86330bf21a9425481390b2e2444101895296df07ec5b44b6d8c1a196e35e865a90b3068c484802b034a254417d842304d206844a1819912622dac03d8481029a05440b183fd0872254c2cb84a90d4a1aa42fc85fb0c66196c0ca827d046e0d84499885912212dae01f8b6982722442310c6bd0c412d5627981d090b3036c0e8477b894a18cc36386a48ef3053402681b302d51dde21a85ae8ebb08b439e4757809611040b5448b810e122c0cb447d88fa1d5c3bc845f0eed11f623e875d08ba1d6a23ec46108c61dea23dc47d07f211ea165c3e316a90afe16582bf0741215e42b885907412d9e5a6814716cb04bc00e4b6384da0dac21b8292891b123c24683da96c30edc0924b5f876e049a236c69308d71b3c33b43ed88da0fb42354b5d85ba0bfa5adc2e9065d2d661f283a10b960f6a5abc3e3053e0b841a3832896ab0a7c19644d18922065a267c4d10806133a5a9c3b9024d04a609582430479047e094838d023d2d4624084a2969f10f424284c4969b04440968146969710b42394083895a12bc20b40818102020c1ed4b4981b6073a5a3c14902b9) (ReplayFast.packedGroup 6 0x16f41bc837d07d6323c18b4a818dbe1b843398699062e0ddc1f54a17876601cc07a812092770ea41a28102838713bc0e1492b806e10bc166828e923f24ac51f8a170302247a495c93b02f6061c495493b927605f45404cf98d6a1a5a67bc3df07c22dca67ac435086e16c215bc33f056d33ce019807684130824678c0db03a52576016803100522572617c4bb08e91dde1ef85210eee2f5233ec67d0ac527966728ba7185d278600b8100939327844f28a3503de27224f2c1ed03d627924f0cacf13c207cc5124cef80720402676c041003933ae1a183ea99d300fc021836e99cf0fec2664ba597aa2e945ed44f5839a13dc27a85d298d32f6c5ea80db174b010407d431f853e0c7c16c4b6585d200725aec3af1749050e01c803d06dd02be67280ae822b16342da40af815e33940a28143022a2d92336c5810b3115463448626856f09d414b8c6916ba19b433586630d260adc2a883ea816b0a9c05a832899cb04b408881408cbf197c13440e1825a03822afc55f043e167261ac3e1096216d20facc2301d6090c0df81f48c9b30d43268bba99c70cd418cc2dd0631318e08a8c6299bf337c5034ce1896a17422b0c3a70ac20d9a66fc135164933762c084a10b3510fe21f800485db0bb41ed46d98bce1b62342c6850da918fe1b381f58c7e07d266dc6210c191b6628086d898db01045b9466185ba198426f8c6c99b3170c5e5cbcb07d50b0e16782c30741335e226844b07413356601836699a7163425dc42d0975334629c810382060faa667c0b7027d099e1f383e504cd333613a836499971a641f54cc98abe19f636283ea8c7f19f431f46d9982e303a081c6d90d2103fe081800b01fd331e27f855e8d0f0e9463644bb885616c2241c48309761a1a2dfc58304ae16fa662c03716e5330e2248be28b83095c2e04cc1890e105a606c5811819197e32f8626997f13242638416997b2f6c5ea85af01ea32ee21a828e997303ac3304cb785520e82634cb5d18d20d8a65acc030ab51b5e21b828a8ca708f432986d6996708ac2af4cb1853e0c9a657c10f024d32b65e6868e99570b743414ca98a7613e2653c03d0519329621b829099470a5c35e4c6787460cfc13a8c66994302d400e4c9f852210d41864c9d88c630c264dc53d0af132662f68589192f14f42e84c9580be047a612c3891849314629c8c50992710ec5b94c91873e049a647c6730d2d3236085812699170cd435e4c8984b605025e0c27517820d92643cc1506cd321601e828e99070f541874c818a92096c2eb4c7f8b1a0f6a2a2c57708b20ae20e4c545039213e263ec3bd0b7931ee36e8bc50d8d31e62bf85350b7931de00b80fa98eb0a7c1944c738b1a16ca638c2e5061131be01b828c88db11b41b14c6d84ea0d94635c2fd18d319bc33d46db8a061b6a633c36508d61a4c1f5466184ea19841b24c6581b204fa631c1110039318629a8c518afe16fa5c2c13f16cf0f5c197477b886e0a3a298c2e1064d14ae29883fd0a551d5e2f384ff0db70fac236836681c304440704005800a1a1a367c5490ba51b26217828e8d8f160412385988d8716242e946c18b12174235ec2dd062d1ade2bb827308b20ada358c041051d1abe17083288d4f12fc12c85c28d4700cc01b836e8233046434fc05307411a761438bd48d3710cc21a857107360b4a334c2fd062e19c4334468f8766314232cc3e716cd0576214815c84f705543bd41c582962e120c9c1850ead053e0a781c482d7052c0b5414d829a064a0cac14d032909a6134827a84fb09a413e4161829205821b3c35306cd0d8e1a9836282bf05240af415b8292056a329c6590ca51a1634d86848ccb1a6c33246058d7a181230fc6c90c3d1a3636486a68cdf1adc33743838d860e0a345c6c30d81199e36786668cd71b3c33546838db61a0a06ac6db01a9192e36d864a8caf195c35846898cae1a8a32fc6570cbd0b7e34782de8c271a3c30946078d1e181a324c6af0c910fde36383f6860f1b1c18343f78d3a0fda343c69f07ed0f0634583c08d0b1a341e046838d0e0f02333c68907810e0e34183828ccb1a141c142df8cce0b7a30bc66505bd035630b80d482db052c0b64635885a18d25ecc3af07ba2f6261dc10b02810a0e1ef8282976f0f945db4c37877230da5e9c3b718752e9e1f38ba6971f055c5e94b5b829a2e3a4a9c15312a5122e0aa848a96ab055c5aa491d87c62d6a268c15509a1058e0a88162851709b4145429184da0a4227cc35b09f103861ae80e082f3054c0bc417582a605d20b9c15302e505c60a9817086df0d5c1b7437386ae0dca176c27105d90a36136828c851f09b4147432987c60ca2154c26f0551065e0aa819686570f8c195432787c60c9a196c3e306590cbe1f1832e8baf0f942eb45d187ca17422fcc5f91239073e0ab81ce8397055c0e541cd82ae07325a4c1571691307e0878b52828b0f9c0a2413f87ce04fa0a0c3e70281174e1f285d28bab0f942ea4be18b12307a2a1c54317c12e360a98b8c969b0f9c5a64c5f88b215ca0a3c3e7028d317615083a098b70a7c1a582d898b32f3400e414387ce050a141c3570a420a0a5dbc547176d315e1cf812298ab0f8c14f83a098a713ec2bb4c518246049c0778c00979b0f9c5e64c4f858a0e82626c27309320c2a5e1c5051785312e03a810b16bd2f0e1a982491785)) (q (ReplayFast.packedGroup 6 0x118c117856299ab0eac2818cd5161d34de1a18d369ae3117c6184d6f821203b4090454398d2150a6b6c34506861faa6b5c339100d10d621a8b7296971cc4117873a8573017c15c4473976e11cc5a585ae9ad30e241944c918716324261fc10f04c12f6e22e8c3e8ef70dbc3bd8bda9acf19c46454d6587c2028425882849ac70edc07a8044844f055c0a982269ac333e42754c138a4a304a5fdc6dd08d62f145fd4d5f8f761e0464e87b69abb140465946af86921aba6adc45d08c61e3a674c22f1ab5331e1a6827f0611328e34c8bf2993f0e9c6634c9d875a3272626c02302bd1a8e64f83088b3b31342ce428585c20d241864143883e0582022c2850d46050c674804486670ccc6514d5b88c615726acc33b09d501be13f83af054601bc16a4cc9875633225c9c36f17262f6a587c22f161d355e22f845d0f0d35563e5822d0f0d354e3e8822d0f1d31762a58c5c9aa310d41454d4f84ba174a2afc5370abd353614f834b00d1352e2918513082d2c3e22f855c930b2c3c17d8984854709bc151460b8c16180a6a4c5490ba111ce21584729747052c0258ba29a8f13fc2cc42cb86960b2a6a2c2dd0ce21a0c1bdc37b0d7900ee01d8d3e981b194c6064c9388ae05e257dc40704de10341388afa990f0e9c64340438086324a1e0c383078133d667a828a985f2edc6174d43807e058a603c2d108f508261048204960b05c40b9805908ad023604681968da70e2c1c6822289db13b436946c9858e1b22520c3a7180d24f65828a41031624f210ec21d044a044c5bc4d41886e00f45b94ca18a921752540c2dd066a130c2e1ca810b8502c60588ca0977f2efc1e04d3f8872058a293c4330a4d34f61f1829f16ed34ee1d5850308d934e612b81029a6f0cd44034c6d886a31b269ac29f091132ce29b8cb288db0cfc13a846d07d534ce35181208633130418c4ce18a663382698c5370a6a1f5a697cd2f0a0213fc3de4d2f8f86140c4084d1984de0d641d0408187ca0d5c1ef85890101026604c809d003934461c283930245315e1c58c5694c3055c0a982228acb0e441ad8b790445127e0878d19024d01ae03a8d1114c101a616c82d5085e2dca000c069000201aa13bc341093e09dc17e455d8aba0de42b24c89821a01c40904bc1869631d236dc3ab0db5208e1d28bc08d3710ac34d46a79042208a316c42d0c59070e0ee81c286ab14e435340d586aa035216fc26b05bd185e135861695d70f945754b9d88922e725b2c117191105760a4815c85070ebc141432d865a0cac1538b64982f2fcc1a2869709db1ad42764b7786ae2dda60ac4ff182a0d8a18bc339052e0c5a160c535182e2eba029c05305820aa2334c2dd0cd134ae0858127179a3002575c35904de0ee429e83a08b7b160c2de497795e225dc17d8aea9a5314642d84d198716088a688c40707fe11d2665cccb0da919e61d184ff0bce19e41b34d0d869a23aa294c26d08220ffc1d9836f17aa03dc2944d0782360e825a7c9c913ea07644e94afb89960cba56dc3d90b692986136826f076e0b5a52bc61b027523b61f2835904de22be2a488ae91d709b41378075076e0b52474c7210bc21ca243bc5e3082e17ac43b48db87720d641378541115f043c1d048778e421ca437483e506b214f413783b90742042c377486d822e089242bc519077230a2420cafb14ae076456d448981620ba419443bf94c212cc24485d084770e8c1f5423984760efc11c475787561d5a149c03d086a0a4a415c5dd1055064e24b84168297052c0c9483b889e05ca15bc3ad056d1ab630580968cab189430380608b2b181c3124387889e05e2132c76d04ea1d9a125c4230d5908de240814c832b341c1cb83e507320f9c0ca82631a322d3c46881a1046e223c1328224832b343c1258d07072e0e640ca82251a56234444782658312061c4748d231075092e68383e507ce09940ca8d2b046f2344447817b0312061c42041958b2a06640d181a51a5622bc1cb8387072a0e6442b807b11d6120446d81d510da231c11b824b0caa0652436c397070e0e541cc885711b607ec09c887690cf114c0b9405580aa05c22cac59507ca164c2f888ed10da239c05d813710cd23b62c985e91a1916562ca8d0f1a56164c1f285f11a5223ca2cacd0f1a560f8c1f28595115e06e426788ec8b2b236c0cf88eb0b2a34444794d2d88fe1292695cd19169f0f9c5a782570ec92d3e1f283e70ee9228618a8b4e908321044504d2987ca17743da4d2780a205d2420c17302e2113c02888409a4b01440b84d2380a2348622781749a3f01240304d1d87521fba283c42709de141a68dc2550ec934661f3875e9a13012c6844d1780a234562298174836f06dc03e814c9a27012c0b64d11879a0f941e185f10be614642db4d0f87ca0f9c1314d0d87ca2064685c5dd102d3426221816a8c631a243184d0787ce1d524a9c45312a50e06014815a84270ee42bc421184260e041084cf3876a0ee403b4b0180462d1a413c05b00aa0ca2412c029168d208e41288230672209a410c343067a0d144104825866a0cfc4124a61890e12ca501ca0314c207ac580404f809e046c6794d0587620f7c28b8bd498c3176c6304c7f87c231fa681c2cd085e00dc1484d0187520ce41f54cff81b2021400e4cfd87520faa67dc74117b21d0a2e0c5830b8116f619e84bd1502) (ReplayFast.packedGroup 6 0x10342088415080e0ffc1ba8cab0d961c6c43b8cdc9be70cd4668c58107721bbc6f7810b0e0636fc12a8cd095d7042c5754df184b62f826f1c51f0766378a5a7c0eb0cf1290e4e48b4f03b607845214def8a820f9c08b8d18879b0f441e683a095b70f2c56d4ded901613043da4deb87ae050263dcc7b1051334e66985b49bd30f7c5ea4c7b8bce207a32bc6570c7513162a085490be511fe23f84c480030ad40004215837e08a410a4c098bb6318427f8c7a95c703dc6044aa188be0cf433e4a8195c62c1c1068aa092bf04dc09a895e84b309645404de7827e0f5c5ef45138a2e16ca239c58908e5072628981c89bcb0c742674de381ee0dca364c0410d91374607b8dd08d0b1a1466e4ced8216097c0a0455f874e13fc2af4cb784b63282541cb71196d29ce5418a0f03c629ca0fac4050a962de411041098a0608ac0fa407180ea3014038811f021233b2237c53d076a11bc2bc4de19b7624926d2c20b02ce08a40df8de114e5330e29e8da51986174a6f0c3e510ce2c141e88c968c87190c10847798bd61f422a3c17310ce151c3604479880a11e20a7c1dd029d02a60d9804d0ef202a4309862e8c2b0c1436443ed89c2155415a818d07d905ae2208183009a06cc0b544c589ae110c18a80ad098a195c30a4ddf87662f521fac0cf07e937761f285f29bb713ec6344c9b8bda326a199c3330cc137665b283d91901375e63183a09bab15041dc8c3716c615d2670c53519c107262c581c899c3340426186910ce22f2463ecc7d062d0e0e6458ce10705374e1da85fc866719d43388332808b03e40224dd18a3e2f726e7c3df07b537361dc8c1a904711644114dcb82162c8c0914cc799ae11da62ac3b518a901be6e483d707960d345ae8cc704fe03646c9809b00de03c26e4c3d707960d34140809f0611371e1da82d8840710e41014dc587420b1409343f392a20c443bc83f30389285655a8a8d036626e2318c631142a06144a7463182b2062c4a7416b82d618c423244b3885612ca6e1cb2b157606d45494c878a06321a6e0c10901da2f426b9cd730bce17ac40b4dbf95d61ca2411cc571922038c02f882295cb07645724d2f86b62de2626c10b027d22be1f288ae8d3f043434f45059a5e206c40785050f81109e2138c4c9b7b043c085825c9893112c66b82bf05220ec423d4b9788ee11d42a08b96948302ec09f46c789fe1b1c6248a4098cb2bdc529817b15252c8e08581271a5602fc63245539b7a15642a98b229b7b2cb42aa8b249b77061c0c08a109b73112424388769b6f2a2c0bd8a48985f16246174a279b6e07740f68a269b6f28e40f18aca9b6b109441246c58bc614d43624db3821e08826d8cbcf183e00cc0804daf977a33726d6c34517e611746b0446388c60ce433e48f191e22c1454c423d8b02091c095823c9b572e7c1ec8b64981b016c0ba46d98a6e1b62329c5810ca61662122c581037e09146064071821a01c45af4da9885615ca6d3c33507d632ac348440f89be103a2fbc5f70389369629e85d485d70bac24b83d9011d064e1ac835b079e0f440c94da3885e0a426d0c2f5056209a2416c82d0bd634ca6cfc5e7199134b621281610c3a0c4424081c4995b135c696414f89de053a016c42703e600b40af4025804a32b40324d9d80fa2d6c05686130c71366e20f815e87eb08341fa4d9982f6057a0a3c3d9028d33462ee8cd09ac71a445e485c098e30434059813e84ff01d41db83dd04fe2d741a68d6305aa03bc151809b18e1365e6cb81eb03c22b426cbc9f703b2279a6a1c94b05662c52150c2a105ad34ce2f0881894af295c33f4d1383962e3c06e8120826303640984cad8b2a057233ec3ab0cf9021e043819687eb254431e8d1307ea053a362c3ab08ba2fcc362855a983310c40b14af586ba0d5c0804acf821632b2528c3b301ea34ca4e7c4f30399080e1018d4292cb01240f3c02100c9077e1d98c18808b0ebc02241d783ae28d456b81e7159d075e0eb8a5103b22bd20ebc1d703be290a4aec3b90ae9255e03c8096805f25744e78957005e25924e7c0270056273a0f2c9cb03ca290a65bc457196d34a61268d289b2b0f7c2c485ae9417282c58581eb14d9364e06c80fa8a5f0d5c1ad852e9b2315242eb44938a92065c24985d08837008420d82fb056609a26c7c1cb039a004420281789837306c0968d2a8db30eac36c4d8d9026178c4064d8b8f6636262f487ae9b0f1f442f487d4999b1c045f1c10f0a822982237c47108de2f8a34ec51b07621a7218cc33706311a6e1da869a997b0e8c1b34c8987460d8a330c3a5199912561db8c88811b1254046433b8676198249dc3df1979120e2f1893a84d709ac2414cb9874a32e22dec5e30b79361628b8bd89b07340c01b8291086e15da6c0cbf30e8135fe2308c169afb15fc2cd4d7b89f62eba0e7c35d06b6073a6bcc74d1aef17a43a44d73903617a440a4d0b8f8a178c3df482d903a178c40a482b9056207c2f488189057178c68542a5854a0ca2414c8290bd220aa414c8290bc620b252fcd7314be1fc26b9c3451ae52f761d88bdc9ad70e8c6b54d758e7608ac39e4d35869634d26b5c4fb06cd32c625885b6982332cc39d4c0387c63042144c28906dd0d1e170834719612a762818c231806157252fc3451ad5253e4a78a5f02fa2a7265accb506cd35ce19e87ec8ac7))) (q (q (ReplayFast.packedGroup 6 0x12d4001889d07a2034445a883b19021d4c3ac84c10eb503460b28835030e008c06780670292107c21e80d31b36034430e4165819e12d4001889d07a2349c692844f116a06240a78c810ea9053e3ce877f09821e82068c43d096a0f441ad835d072203442eb81650f561be43af84b707ee096c3d281d3029e1e9a0b2c4b507220f442eb835b06ba12e426087110ed60fdc12d87cd03a61f7c0a7c1c1114d034e03388350046366c3138689083e00040ac835708ca119c2aa82ab056a0acc45d88b31162329436b803d052103463da880b09822062067c4b5079e0e3c01c80cf0f5612f43d740cf819e22d426184bf03121e6a067c003113a113c6938835030e1df4261878a80730cbc060832680030004067803906ae0d7407e8393070a030c09340cf80020f4c1c98d1114821caa000c067109e00a40698835030e033c45a8d9b0c4a181c45a8835148621a400080c11165033e0698835030e213c01480d100ce000c44e8b8d10d2012403c8a4302921804301861f02be109c1f888bb060e07e410088a7019e21ca069c003113a01440b28003113a0344028815307a60f3c1ac835d01a60804019801d029e2e34047414f91760e441c288b50aee15543c840d381a6213a068c0d11a22000c44e814f106a0144033872f02cb062469088b4829f03440338393070a017c0c381250e5d03461ab80ff07260e141ae81010066049a033c35b03aa07ac0ec887316f6229a018c5ab0a5d000e0b2800303aa15940e7400382f60d5c1c086250c0e000c2148425083e22c445b88b50526340c427883500522cda001c003109e0e0403388b100621894303817b018620d402580c700ca0ac4459400382f6083c1c0861d12a218f43128067116200c414686230d7604dc32e88ab000622ec06880d3826621ca068c03304022bd2001c8ab04a205941a88391072604cc439840f0446229c106814f09de070c068800301a605b4221844704fa111445c835f0cca194411f858117222dd445e427d84fa0bc428585090b02153c2ab83c0881f0d6c1ae81f716f10a361c08067116200c4312860702f6103a033c6270d121894303817b02b218544278029115a019c146840f966e20d2146c35b06ae340c45a8441051a22cc1fd82ab08ce11a427284e10a9a155445e88b71176168c29343fb879e0d5c1e28b34851b0d5c164828d05230c0c0d740678c4a181c30a884f115a189c344820f02f60d5c0338c79106a340c1648c6f116a32941488303088222ec1fc83fb116e15542078465117a134c5b788b898f300a40bd8b3780960182033c615109e00a40bd8067115b00dc020883510e6012c32a40679166189c34486250c0e0f3c1ab83c500ce22d422088ad05562cd6351828c915b119c27081a9116d019e1ab8d031b4620d415580668c2b189c34486250c0e05ec1ab803d0c2a22cc45688b51a06368c41a82ab0046019e02580668c2b00f41ab8615060a22d46a0828d088222ec155855508d122b61ab8293116e00f422084e108ce11941558555194a22ea1c0c3811b32008c01488350186213a1c0c17b06ae10a421288b1116e0a4c1c0884e839f07540ec81cf114d083e456820f07220e4c0b2822507a60e4c0a087628cab05f401181eb0caa3662572c1ed15c9265e17d88f48a5f10cc297499387f20fec26548f785f223da4c6c54d0bc231ea4bdc97b131a2cd417c8b3692fb0f8c1c7832307b525ee4bd8b3d05ee265a4bdc2f505f6264a4bcc97b12f225f260ac25d1a92098a607c10f044525e617a89788c5712140da8d090c56053223fc04d037601e423f4bcb997e32625b8c3ab1796176a119c2330416074a580c1b91b392bee2f58cd486770a5c19d415d80620572521c0211a3d28fe2118da08a0f078c2834a278bce303a36cc22b0db1283e2128b7c8acb0d742b245db8bb631e24e4cafb00d51a761ee869c92770e9c65a43a5874e305219dc3a50675158e1d9893a875b0eb42b1456587261592475c4eb19f208ea133c26702f223a602c8b708cbf042c50b80ae82bb10a432f815c8e270ee42fa470f8df6336c6da46fb80520be404b41d183a21232366ca3f030a283a144c3dd05111af62128b008d0b1dcc3b684ff0ee119061d18bc286f3040400e810d0d1d0cd619a837906fa0fac64786bc88db01d416b44158a7212f463e406b80d61c1a19cccdd06721b541ba869919d5103629a83ab0b06178469c43ff89fe0ffa203c3b7115d0ce62c082dd0d0904161ac826f076622ba035c1050e26101c206833900d5103639087290a6a160c47483ab0206095c37d4407820a1c841d586f30e261c6c2f5833d0dde0fac34a868b1ae21c0c2068407099a3762035c70b00d61ba21ffc599178a1b320a3c25b173e045c0a34383874611b20f2ca43139207740f181e4820b041437441d783ae07a45134105820a1c4a10ac24719b90416136840d0822105420383ff19561c94682871706a60e8c6f7870b11d63434198870f0e360b7443b86f30b7a08ec6df87290d221a54082810f17c2162442b85ed0c8219c41c1870304a21bfc1be82149bdf09b465587251a0a10342088415080e0ffc6fa8bc91be61bbc1dc8def02161c0c5dd8dbe9beb0ce438b840d0822105420383ff0d2208ec6f9c8770e3533461ec85ae995732ac3878d0d0e160ea419c8cd0995704ac1238df30b02) (ReplayFast.packedGroup 6 0x25c30686090c0a0c441af814d108a2254025817d00c9053624281b502990d7e0998870819f02fc06083a106be20f447a80bb079e0f1418482d5019e1fac15988f9017e03045c688a301760f3c1e28309107a049c46981810e690d6603d817d0c55033e05f80c107420d7c47a835905aa0d5c1e680cf07020bec05f80c1107a0d6c1ab8385056609d460b88f90bb2363421587151b7217421c2c7670e1202fc060883d016e1ea43f684c111fa034400181a508a618c43c34381901a09d43f8435f874202ec06083cf078a0c2405f82d506a20cfc05d80c1079e0f1418483450ff90d6605d80c1079e0f1418480bf05aa2174417885b05620d463f583430fe10c1e1f283e3099d00e62588038860b0f8418642f180422e8a148c5c90be10a362a0825e84cf0ec41d04235886211d2118c7af0bd61ec20e9c3b505a9056e2f4815a839f2e9407f41c3845206fc0cbc25302ce190a0b2ccdb012d057e52281db146d056e1a18ccb19b9015e0b282670b1e162412781d3032e056c02b820b039a171c12381bf15a6094c1ec8c3b0ebd015e02b815b0b8e074c0e183d918761d8a0adc19700ae074c0b2815f199a056c3b18ccd02b61c0c1dc853d0b1e16442c4857d07a20f241f2810b1b0e19043e7828d1856105a0afc19700ae074c1dc853d0b12093c0b28267048e163c2c883d107ca082c0df81cd0522042c11a81cf0b9a2b541188a7502be1eba148c16504ce091c1058589049e065c0df858f039a2b64108c5e90edd056e1f288db02b505660ac8924832f015c0e983b90b12093c0b28267048e16441ec83d107ca1d840858b65187631c45e6813f0f6e171c2e681970f02324c3d18dc302ce0fa414841d384220f640e9421184ce1cec2c7820b039a162412781650422171c0df824705272b4c12987388423163c10581cd02ca099c1238589049e1cec0df8d7715b1015e02b873b0526015c2c783d904220732149c0570b12093c0b28267048e0f640e981bf159608ac3a5422181d61d1a0e9c72b16ca1cf2043c00918ed015e14983c90b12163c0e980f501de0ecc2948221049e059413380570ee214042f38a270da21a2c3aa8b0f0edd015e123859107b20f541e883c907ca042c5b28c3b027e171c2e685cb16b208c4043805705e21c7c62c42f18bce1b646e187a4852708842c4824f02ca099c123858f07b215f4282852b05e22d9461d81cd0b8e2b5c59685e705250bc63b88b4f0ed908862c487c105e214142958589049e0594133824707b21d8461d85e704410bc637e86ff0b1e16241ec83c903a603bc07a8761021631c462c42938f8206fc3e9426784ce1f8a148c0c115150a361d8828c84cf099c3dc428d8522146c2b8426782ca09240b285e904ce16241ec83d107ca093c3b2873f16ca31c40858c3b07721f243c28c930b8e2a4c0b387a684cf05941ec857d0fca1ee428085e504921664368868b0eca0eac6ae8b650f9108d60df85e915b108ce624847684232d943954165851a0a4c08583d902ca08cc2c487e70486093c14682930216099c2c785910afa0f441f28cb7039a1f540df8ad5046a09442e581290f66057c3278a750c8a08c410883b90456206a149c5890ee50a46217842d17a90a362c4874c84fb07ac51442678b9a08d62c483d90e9a30ec3b942338b121f0a118c45704cd08862e38b2c841f059c53e415982b22a320fdcc01024107a618e82a883a70ecc5c941cf87b230ea01fc03f1831070e2c783b9021e2ec40e0cb7b024505b60d981b9152105962e3814082bf06ec0da89af010e2a9a0adc3d107ca043c1dc8c3708de335c6ea4159831628420a7c35d1a5d0526437817d10e1033e067899711f504e61e78357078a010c31982c7061903f65bf8236804f00a4013886e81a70d5c1c78385086a354401b82d8819f0bdc47b4067824e00f2000c0011106069445b81a111560f441e280d3117616dc2cb87930002220c0d088ab034a034c4548067106a068c4278151079e0e441c983850302063444e88b5171a113c218819317de11d42ba883b02ea001c0b180fd044207ec06740fd8b922f0426740d38002220c0d1884f034222ac10180cf827221ca033c0bf0002220c0678203117622a401a815107a60f441e7835906ae0d741e281a30342069404788ab0b6e22dc00e81e90b2e0144033889d116e213c454800111060f3c1c88393078a22c418782fb0f8e07ec11188a7041a1f62067c001110621cc0d181a1109e04e44554067808618cc164830c807b0d5c1ae80fc807300dc21a40038892000a000c001115100964c6882880070d6c1ac842b198100060338003113a054c1ad8359007222e42298d17106a008c0c38001090e105c20c842b0866057c45a823511750006001889d007222e468b8835030e008c033815b0c4619240008231107500060008003113a00e445c8d17106a008c0c388ab00ce056c06986230d76192445b80cf06b60d7445a8025116200f445d85550b2e141c11988a681a722ac09b884e807b0d5c1c28d41007a0c145e38ca4804b000c44e80391172345c41a802300ce061c0ad86250cba22dc159841b147e213c45980bd10d2012401240d1890e1332067c003113a00e445c8d17106a061c229800102b2133424383d3072606bc520875480730e3c1e784b50072033c0b28835030e053c0b28835030e)) (q (ReplayFast.packedGroup 6 0x8922becb17149205fc545403d82160f9c1dc8d2b007a04b466745658a8236ca2abc4570445153e086806d024d14be1f08bd688af0e8422b8c0c807b042c1dc854108862f3c6d88c4b06ba036c01e452b8aea2d8c2bc4529817e3232293c10b027e0f2c2d9851b835216ba0fcc10f04b607e4285c54904b621b2236c54904b611b2284c44919ce2da2236c5d508da175a25bc405096d141e1e9813e8a0b2a3426f8a8e85170a2c11142df81920c2a135c2df04d513a605b8c21027d12e61da8570896f102c266449789620db2242c0b70d5d11e623084ea862f130418b443d868613a21bdc43d10190cde16e8337097e04ac2e0858306f510f621e880e80bb02cc02e446d8b1217d221ec43d1026177c14e83ab19d61a445e487ad0b821f8221ec46d0e8e10f43b6810b053a0eac67586950d161a44338858908f212143e7447984b632040a284b5014602dc6718804842b0cdc10a84c108f111b6408846d053a0eac6758693178a08543f044799a8a1b2a236c80f101a179440844698bea36aa233c2e7092d111e22f83f486f71b7436f86670ce60dea12cc53904b10eee1e383d50b650a763f087fb0e8e1db41dd829c8703096c0858549044e111c1c0814488870f9c5f188db1b990eee1dd87170e2a110c223c25b015e2d9403983d9183e17d45cf44439022111c221880d102617c428287ad097e17045b886dd101e2f142a08d7b12b90eee1dd810b04b612c45b2814507ae02840608304877720346c6881307761a445e485c10f590eee5f9846d0fdd0a763f0876d0e8e1fec406846908cd041e1dd8587000a041c14e868088cf1f3c233812b08f2111c40885810f5a12e440783ab096e14161a2833d0fde2fc440244b98e2e1c546e687bd03861e3223cc4b11aca201419e8479101e0eac25bc3eb0d2a1a2c242cd710f1911e62c485ed10ae151c1b687ad0f7a1e344e781bf02ce29ea233c7170e2a042c23388130b06193429c87bd09061fbc0508bcd17a601d41a680f301da3114065446d896202846b2834d060a201416d85bc88d31f3c2ec8d8d088610f42c484b1077234a41b687bd0f5a273c2ec8da50f19119e12a881285730ae408f4447848e2042222c32f00d5026e04d8c2c888720442f4880c887b20342f5880e80cf01d4033443582fe248a214c705048e1c8a213c7b9048e1f0a20dc94b14a6062c592441985f225e20f0c9e914760784566440f96961d2a1fbc7e90bc21f921fac5370cf900c60188ad1146e07b457443f187fa11e2018c031148a078c585408f878e0f2c047432784de09c4193806a879f0f7c2c585110b650f361ab8dce8033003400c8100823b047457a8d06878300440038100872703ac52b8c22871f0d7c098438597ca15d21a0c34104ea0c021c0c0b700d50dce2438b8881fb01ec07e8db482bf365c0af89d486bf00244f0435183ba2212184ca0b061207b40f789d4861327dc0f98a4484fb2bf44f481f31475076e0ed827d13c5076e0ec81db13990b661dc8bec8517113c693810f183e2d7c23d42698a92045c11281f99bb2254c0a240b9817224720f8c3e11961059629e80570ba505261ee83b117a9050e1a684b10615034e4c781331401033e5dd82471b5d027e147837280cf0edc62d406386961332030c3d70796027c1a480b7061200dc065403d9506088a018c1d903ba29b2016c72b07360e2c23640278ebe1d8c1298764803f0ee461c4003884600ac134400187420f3c1ab83c5018202ec067801f0002212c02181a506190006013802d017602fc41780c1001a0104424800300022184018882f10ba0b6442f84e1056a1d42018c425171a2134025865510a5000600080d2800702ec05f882f078a0034060885d079e0c34140800110be0ad40c587328003122c0008023171a000c4268863009605f40da80610c523422016c0bb017e20bc01180c1079e0f141fd806305560b641868b8d109a012c0be80650c02180c30f803d109200b44328031026a2152018c03110a607540fc83f510a1009e05f8126803f033c1d080bf003e009c0208066804f030405f80bb079e0f1418681a502420f1405d80c1079e0c34245800100f60bbc05f802702922e340a1813310de21ec0b28161883e062c5a34143804e01ec4198831107e025c3068621028607540f881f3106e00c44234149817e05841e280bb01820f3c186848b000202fc145814907f60b6422480d1016e1caa0a4c48b00020bbc006800306be012c099802700f621e40a4887b056a025c30581e6803f033c1d080c1017602fc031800d0082007c1ab8043017e03041c0800106a2034c5c6800305170a2c099883110fe0d64438435181820d421c0c0c109160d46099887d05f221e200fc3a1019e02ec06080bf00c6010400f8133026e066c43a428b826621ba0b0c1331061018e1ab806907f5007e06080bf0002007c05d838100f60d5c02180631066210c01480970c1a184431085ff02c1018e05f83570086000406080bb0702007c03d8021012e183430886210c0a17fc1c28351171a10bc440828b00960aac031435191220b641a88892870b030405f835702c223ec1c288a5171a0b644808351856a0d421c2c04b02fa01945a382ab08320a2a0b0c425141e2e540b0438180020d5c02181af003f01ec1ab8043086a354463680d3001a007c1558b8d0006) (q (ReplayFast.packedGroup 6 0xb3c415853d092215e40cc81631b1610dc250c34d01821cbc0dd4437807635cc17b82cf087620ac0a8826d0a7a12442bc8cc302c602741e48437192d12461d883b50c6510de21d882b1ae614f41f2813916d60afc16680cb027a1dba1e4c3c90b710b3e0b1803b1ae620ac41482f7013a0c2c167834d0192030464b81990e5e175421b85051b1510de6c587f1142a1fb41598924859f0f246414163807620ac6b9853d10520bdc04e81630192030421b82cf0f42154421881991b1606ec5b583b50bfa1cd4101811f12ee06043a684a1151d0b3e17b803b1ae620ac29e8163086e03040648829013a1ff4167819903761eba21bc437008624241d78578859f15442188b6b059e17f410187b682c700ec6b9882905ee027424887a10f7a253402185911b16361c0b381628923027417b803b1ae61ff43de894d008616443cd8163983a2a2a01dc2f7013a16c421c82030922146428b803b129a058c01a8752900b04fc3954753823e1d0c3a982210e751ede08f87488ba3178c3da449185ee027441688310b1216d41ef83e100860c1406480c10462066428287fd0aa21e3a1eac11f0e550c163e387bd0ff90bde18282f701920f5217bc2f7060a20ac422853d105202740d7830b092215f42178b6b059a1eda248c5d1011a0f2418642f7860a20a404e82f687ab20144144305813a06bc0aa85b115b6211418288330b12326424886f30f1e2ecc5db87c701821d546268730860b0bdc1f085b507aa0c14064880485ef201417b80c910261ff2422c831108720d441fc159019215f241ec0bf100915f61f4857c9017030440547ed830a1fb204ec19d013a2a4c55d80bb137e06cc061894b107a068c529483d82fa1df204ec0c3018e068c04e80a10f6e20cc41485890b622b6c2da83df107a1f1c3c7483d905220cc06180c7106212ec2b68c9916d601a41ce8a4116be1caa3dbc3e90f6d20d63c785eb0f2120a6414878e90671e3c2f18794906320b46178d7290170fa4405482f80b22e5a414c5e90f251dfe2298175001e134217bc77f100a032449582f7102114164148504904f209c58f84d5164120a650a84df156e06cc4dd482789b2137c59348139022138c5268a8f02f62bc2408cdb715d9123e22484cf0996264c2478c7516d51ede3db894290172a2c55981b5163520164028de114f92016402817d1b7628e2402c91902f624da3e3c7c71632137c58b47c789c6139458f44dd89ba2c6c26a8b1889bb13742718b268eff1f1c3bf8aef02f6292a3dbca4902fa2a2a17bc7b716261edc17b47fb962e29240c589428fdb242c0d9892e8eff1dfc3e347eb8fd6292c48c818d14711fae3f58187031225123f5caef031624da3e6cb21156a06e44dc477f830605fc51c45518baa15443bf8a8e8f7b1edc58c87bd13110bde17b89888aa3175439a8185163e0bec4c344658882107c2328551104905660ac87cd02fe061448c47d9925e25240dc890a8f9b292c4a2817d1519099e1ab82668bab2c444a0818515110e2e1e883e5194217541c58b048f8f2a34508818914f91ef617b8b128f6f261417c82f5130506ee0dd8a9114de06e44d347ab96362acc0dc81b5136e2e3454541bb837605b40da89bc83772ae40dd89a88f4b1ff43d0c5e910011e7622084648f371e3c6c581670fa11e0628c8d3e8eff0bec4b5475b88622da23acc3e71bad00ee4a683e10b6216d401d8c82822b0f8408a43d187220f442e8475393fa256c17d89f88ea330bc4164735920e251c17d89408bef12042fb473385c20d2441346ff8186252a344c18315ed18865c689bf0c422d6a21bc2c712110ac667c8cea82bb294c4a5815d162a1bfc4a580230d7a189431386070d120ac42178437164a2cb41f68af68563252c64282ab00ca012405d89be82bb294c4a582b105ea1bfc0ae472f8892311a388c18115ed1bee03d80790df62aea387c3591525188631b86210d7a1bfe0c38af68df7122c4df46f9833e2aea36fc76909421dca1ffc5350afe0ffa132c2650ed11aee3aa822d0ec51abe3b780cf0ed11a063f087e509fe1f9a339c0db19dd19963f882750ff907d668781f480e301c416a44c3898612fc25e87aa8987201c26187ae8cbb16045e146558ec619343ba465184561782327c4a10e850cb614183af18ba0cb2324c59502c1191e03580b71391173e1f3826f04e201ac68c80b7065e173c0a241df87ba077a172c00905c906462c38191047d19164a9822485cb0b9435145e181d6321a196c58d0bc10c9e193832c84d3096c13441438142050a321c0790e1d187e26d861e8c7b07dc5c7416180460582001c2fb000518c61db8dc48c570fe4624462991e623c220ac5e3082901c613680708c4710ac6dc40a980f21bea03ec07d0151187e0dc88a08c2b017c318460b93f604cc4c3460196ba08045ec428982162b8a07cc0f90511179607081fb82162f340fd444584de09c422245e1849a020c60945df95e62ab40dc89b2813f16cc1dc81cd139e344c5c783fd00ea2f7404f45cd95fa28ec0f18acc8b670ee428f80f71ba2378c08f8c570b6516f628f85bc8b9713046ac45bd984216f22e3c29f03a516f628f80f71bc63744323892b0ae516ce49585768b572f8c46d868e86530ca4035443d894210f22ccc4b11a51165e1d88517185116462a08baa8b1f126456d458b88ae) (ReplayFast.packedGroup 6 0x345c0a98589095e020c2e9835b170600d401c87eb106900e65f28bb3035d003601c800d105200240d2883e8073003441480090086121c22484b30a3a0694068883d16ad003600481ab001206940068751108500360048043096a12640d284b10072030405f800d02b21bc40dd80510f1e208458b89430f0e1e243c582ad056619a2028c6f1001212bc0cc8043090e132405b813907721caa006c0bf018200240cc84af0962162402184870892147413884cd076a01440068d4d19ee144a028c26d0086002428e83b5089206642438bb30bf900e600481a5032a014401c857d0de100e602881950012066425784b1034a067c0218487027a1144264827b007215f40ce4039876a09bc1698517007109ee02181990012121c257813d099212c40d2819f02b206ec0cec78f104209ec3be413d82c6133461e8bb3059d01460ca8163001212bc0d28043090e112428e84cd17820f1c028813d0de1065600481a50086032403181590de200240cc81a50192010c0318159066212bc258848709320654264834f033a0ed415084fb0a2e09cc3c687890f16322416e8c6a832b00240d280c90086018c0ac84af0962153424384cd02720d2c1c683b90762065443b841100a20f2c4024063890e1124031851c859f0eec6b4427b88fe2a2a138c48708921474266832503a509be29e84b8846b03740e5421b97660e120cac7990f3e1e5c6a88275032906ee24383b50d36371c2288138835f163427c8082833b01ac1a78be5097104e609c85710a1a0bdc5d94199833200240d2883f106506660048373008506564c18a89148e119458841938e4e1774391416384de09c419440438012067c021415d859a00dc23b83fb009e18aa09cc53b05ee2f9203cc1a5001101a62198da88087010c405803a80a32ecc6394043837600ee3d782311b1632642e840098086066401d80430efe0024595803b00862ca4028877d0f1e134c25f8b250f2a348441d800f0925010e034804300122ca401d80791656016e47288e700b62c9468b894b0346262c09989ff04062bdc2b9818d0aa61e4203cc8e711ca134c02d8b2480a300245298051007501a60048abb1652294c021803b035e01a45958d170142031c0ae8b1c80d3134c26b8b25163a0314310894a80b710c402cc0351075014657b81870312252c6918b2480870144004803b00f2114c68b817502e6016c02c8af71296239c472878f008601a203cc00915760024595803b15ee1e3c3d781b9137e02fc5c6894b00d3063459240518012294c0d78af700121e3c0c386fe806b113c690805b105d002601d80350efe01a4413878f007600d40ce819900f21fac0288d2701920fe422a813907ca0e2c1e884930d82086c22b800919e635ca09cc82b105a16c428b8163198a0c12034c03b006a054c2278b8d1a46348441d8445000e003c02d8059092620c441585410b6212ec66985b90a2e15b45f783c3078a0b0c03441158a82099a03cc03b04f600d601d843b035e01e409c80351a2e254c4338947094200ec229817500b200540038867163e238447181530b620b3c21c8d3f1a9620b42c6811515e2131c2a485050ab2063422b83050e6e0edc1a7413980f22384471803b087606bc2278235188e0ed40c988671a4215044744079807610ec0d7803508a6254c433817500b601640ca830700f204e4250cd73105630dc2a84139887606bc01d803508a6254c433817500b601640ca830700f2005400381530b620b3c21c8d3f105a163408a81c9197e051c28285b5060a0f141a7809d880e1caa03ccc4700860aac09c886b10aa2374001807900420bec04e4195807610ec0d7803508a605d402c805b10ce345c4838839106e010c25082030266243a021c431172d00d601d843b035e00d40c988270f1e010c6b9882b0a7a15e41dc87488087209c3d781af0b62080c305818d0bbe03040b18043060900d601d843b035e065441387af094e014401a8d2708aa187c6b98cf30af1187e16786c11059129e3ec80c1094d065621d81af0076064e0a9844f0862064c690883b000e016c02c8c19032a2e5a2eac5490a8d16e61f08cd2887710ec01d85d51a2e031c3e385b90f1d175621d80c3104e1e3c06385b983460fa61f487fa8957195c30f443b8076113c693803b171a12ac41885b9087512ae255803b171a20c42dcc867018e123c60f8551828e1caa255c0c70f5e0fa43d544a787d2250a1f7c4a707de12aa282ccf70b6913763b78c4d0e9112862d885731ae512462c48c3488ff26dc0d98ab28877031c26e43c9806a34fa04ecb6d012d00ee04e803b1526262c1e48b290876294c0cc8abb0efa01ec0d989bf017e03044a58b1d00422cdc17c86ad0c0510ee0148db50c4a181c59b894b017e03244df8643163910de0608b1c8793027401d898b15262ca41e48711129610dc05f80c9137e2c74099847f13fe2cac10180c9017e15cc3978dd3091d0f2604e803b13162a4c5948711129610dc1e48c070eb611ec0cc8b1d16560b3455d8dc309ae092c58a4437807631921e4c68916490bde43b86f4859f1e042d84043929a14940214163879230d209ec3e9102100ee04e82f7007620ac6b9853d02c60b3c0cc84910af210dc6c584a108760544136853d092215e4661813907ca13745b582bf059a36f4065813d0e5510de17b803b1ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x8c3e4802304821cfc3f282890295008e01780250046090439e87d70fa60eac625828901a20ffc1bd4023805e008c40a88190e92354c33b803a804716040178025048202ec12a85391776120c36e8bc519ba00d462587f31aaa0a240114035805e09043a5804b006902ee120881d0f2a1d3c29b822d017600ee144837a805f00ec017810f0a9203c45e781f7051600bc01d83b9021e15242bb820117a100be0c28773030a1bb437780f1007608446e085b30a7a0ee41f281d504ba009c0ce8577040207fc08f8bd11a22349434f8c0100ea360c1ce8099005e066c0d480c9017e0c2c24486a7152a2cbc52a8abd1a5a27020cec75508b220ec013825d04821dbc3af819f0eda05240d083a30ed606740d58d35180106ae013825d0dd61d943b7875f033e1d9c0ad889f01f106961d18d1c833f1d8c0b3875e833b29fc5098187124d03c60c280f10ee1061601d81f9030906563828dcc830b00ec0c28aeb021614f41dc8bd1040215dc6e68c4b0802102423b4185807603c4120871d10361f4c40a8d730fca1ec41298289101e0d4c1d1815b0f22312c3f9846101f100ee39582691af21cac01d873e82eb0d1419e81850e8100ee3a4874d0e7a00ec0ba853d048206543a383a302b61d0c0cb83b503321a4c5e28c530cd906661f5833d0309065e1d1815b06a61cc4371874108c21ce412980f8832b147c1d8857680771cfc095873d0dc61d3422c817504821d2401d874706a60e8c0ad87430e72094c07c8741029206165f8874482930cf426088ea81f304ac2c0834517e6305c34886930d2e127424d864b018e2f1435a823d047e19b42e584eb09de063c135403b8e921d3422c853d0482147c0bb874500760aac3008cfb00a233741a184ec80770ec428f83570e921b9437484590e820ea41a28bf3182e1a5402886630d3a03e40a48b6b052a00ea0bbc177067233ea0bbc33d07522fcc14b815b0d2a1d0c331814882eb03c43a5414987621adc0a441638256160410a40f18a9a03c46b987730e9a312c3fa81f90faa14dc40b834508ba19f4116879281e303c42f383e504821cac3b2858102c61d8c0878c41180a1db43b38d470daa1a645f9876e82c7179c3b28241041614dc0b1876d0d7602ea0b1c20b04ba179c3af854d0eca094c395835707662c143aa81670bea2a62078c0f10e7e153412081f905121f240a5c6810fc21e1429b85e7075608b4621855f074a367c35f833105ea11ac5e287dd0142052a078c16301e209a439e40f18bce090429b80f10e8e02ec116873081e3153439c83570a6e082c09585810bce0f9412087310eba065c0b38bf9037a13ec0ba80f1071a2c140c240f18e721cc40b3820b0eba15341ab85370dca1ba42f383e5179a03c4059813f07ae06144338b0502ee0ebc197874108c61d120c2c5f5150905d60d0820682c716042f3824102c60a240fc87cf0cf2351c07186d517a61a643e58bf30fa1058e085812b0b02179c2a682410a6e058c1288289179a0dec27f86790176194c071822d037a047c37986f101c230020b1c537021616042f3854d048233940a28ba715c602dc035837b0cf202ec071822d023e1bc4600416186a6199a0acc4fb03be1a120a5c3a709fe16741b1413d816e12141ce8144827314dc32840d18fa21f2c22e87d2818f16040958682817713fc64f821f0cd901a62a080690ae902e66308c510fa502b62c1823e80f335d43a54069848213ec5d786cb1792170439c40658e7e2eec39e406384ae1d7a02dc4c31bd90146327874c8087010c3ba404b8e8618043a040439a361d8a01dc0b90eb100e60e38556806b1d3c3a687470afe31845de8d4680471fbc3fb87f30fea13fc1d382c0802b1ec43da87b30f5a0e9c1ff4009801a00d45958023164a002400a81a508361e3c26d8436806b00340118b25002a252c0048953152602ec0c281a51316294c0108649166d008e0068009002a122c55d894b171a2a4c01a800d002a2e34549894b0012121c22484cd034a02dc529817d0ea90056006894b002a2c7401c8b25056a26fc0248009034a294c20d81610b2a008a01cc00d00722cac4a5800d001206ac0254039802a1124004851d173a121c2158163001a26fc47388e5033e2aec2478059099a14f45498bc116ae0efc0d986f70071005600689bf0012010c00a8b2b033e2aec0dc800d0012069420d877c802b00340218b2500120054549803b10ce016c6d5841b0ea9010e006894b00862cac063804b93160024215800d11ce23940cf81a5157601643878a528087018c0044015801a26fc00480c713161bec00a800d12960614025800902960bc431782ab1a86184c18180ad06260d3a01acb2b0176262c1ac81a514a5008e006800903ce01944c58023035a294a00ac1b30df1003600a80bf006a01e40068015171a1fac414403580f2003400a8b8d12a600d406083e9106500ee2438b9880732ecc1dd4015802a00340048043007600d40cf81a5007235cc4148c97088a054c2ef846f00d206245f787cc80870054222800d001220b4415883300d200ec0cf81a5095a177c02187cd031200e601c8a4e8087054c2278477076a086a01cc9a30372287a01ac5d50d8100560068453001203440ba8733001200340d28d17090e005441484b30fd50056004800d034a114c0ba8015090e132c4338549060e) (ReplayFast.packedGroup 6 0x5c3a581390e8e1b643a683df037e04ac29b83ab0dce1b8c0228079006a029c19e86910d261d0433e8cc90cd60ebc20e845b09f613f46f48c69174a33ec13988bf019a0b746d382ff01260254083401780ca056c0a5873d0e72005c2cb874d0e7e0924095858103861cc200bc06502c602dc0ad814b008a08843a380ff07461ce439e873f037e19743a685ed193226744f381cb1b1e005c4ed84d102ce05a403e89de82c71d24022815b00ca058c2cb874d0e7e052c39e81bf0256067412483b10e8a14f419c874307ba05d40bb81bf04a217241228ddb15b105de2cb819d0e7e1cf467281cb052505d60df812b0492015c2eb8251048a1ce427d84c118d22b520b1c15b029601940228747074603fc3a382210e7a1cfc0df865d0e9a17b464c89e7096e07320adc065008a015c640825b022e15240a281170c8901be12d81170a92089c5b2814500de24c20a5c0450e7504be0ce800d022b109c12482430fcd03a61a585c681cb1ee42e087a280cb06f43a780450e76019439e864d0e7d0196072873f022e1ce43a481bd0e9e01942e085410dc21a6401a8bf307461d043a38d851a7a1d0c19b874481cb045c3a781bd008a1cec1f3874d0afe19043a3873f01ca045403240e5808a1cec3a682490be21d243a78739097e06f439f819d0b822cac37084cf06421a645ef8d80814f0d1422e867c814b1f94123881a81471de43e940518ffa178c4014045808a03e402281bd002a00342ec873f048e1d340a587471a5212b42578519038e1d242cc8743193204d4028840509d21332028cc990dd21b942ec8bcb0c461d14137833b0e8101163a480510e7a01143a583ab006a1a543458d710e61014639f80450e960eac028812f0e9200d434886710dd2096c08b8549044e16245cf85d70392028c27d85230b46169465f8745014a14943a340a5808a1d2c1d580350d2a1a2c349846b0d2219c439c86e70dc6175c25a812b06a60d9c1b180e901ca09cc0ad874304f20c6419a8da719160294053855b0b0a161c21f415b814237ac18740a384b615242c485d7096a045c00a81f10e86051405180b719c61d12097c04500c902be393870d0e3e1bdc38c8343081901963a5874f0e921ce41d58d630069014602284690e72011439f874b07561d3c29a85bf0dc21a6401a8748808b04bc02886e50dd21d24032803517e60e8c3a0874707be0114057814b04bd01963a48519002a1a4434b8bc90d6a01943a785890bda32640f88d29096a1d0c24c834318be139a097c0510e7e37c408b854114c2045c1f386e90e921d3c39c85c10dc21a6401a8bf307461d040978746818f13043ef40518e92074439e873f0e9a091c00a873904a6075439c81d10e9a1cfc2c0824702ea01443a1859b02b6058c365837507521d14063874105b62f7a0bac73f01420bbc29e85810256091c0ba87470a3e0f7467d8bf30d262f142cd8499050a05dc3a2417582ea1ce439e8247002a0f9c398819702ce0ed41a68a8b11be2c120eac5f104be2c320e8c73f0e7209a43a4874f0be217042c886e10e8e1a641d1803597e600d20e3c3cb17cd06f63a485e30e9d06ee25a85eb17b506e600a81d0835f005410441ad802a18d20d5c0150409067600a824e83330de407d4195821e16aa01ecbe300790476019811c830b14fc6154161829e0742097c35703920cb205ac5e9087900362ec800c80c30b841a480b5180604bc0968061003905661cf8dbd0ba5052e2f68bac8267043c53041038bc61dd207cc7490bd61d2a078c33114be02dc17080cb00e61a8a05cc0b9068a1f6a068c7190bd61c7a067c7ff0bd61ff205dc3bd062d02e619e83430fbe2fc43ee404b8b06012a056c71b0e323732025c34517e6120c34a853306fa198c2a2403b8e161c246e6403599d600ea00ac24d002900be12f810b13c9008e57f862902f6296a00ac01500461dca00ac02f0046207c011881700461f9c017882b00461d3401a881b005e09041448c4b0fea0d1422e840d002900d63a687230e4a3732011c0b9009600d401180ad102a31043d787e304ae302440640b980961d22034cbcd0c8e3002025c023009602b439f8023009601a4056c02f179e08042f882d880d3008c0258035005e17c42ee8069076a1d0439c8d6317e5012e011803500961cfc620810f0fca1a043628c050fb5012e0258035004609040568c410bba0dec36384ff1812038c3628257176a0edc3d440ad9882043c2ee871d101e0d4c1d1815b180a1fcc3d8879108c2095c07c404b806a09043a583ab0e56056c3a18175081a1ce201ac02f103200bc3f4804b005e00d43ba404b805e17bc3a785e9048220741d5815b100602843ba8c4b051211ec6ab837b132a04cc36340238046012c3b2873f00ff1c1c0ca404b804600bc2f8882b0096010c3ba872b0ec61dbc2c082410a722eec24186dd178a2ebc27d8c21180a1d9a025c02f105617c4011804b0e321c6c6e68748809700d402587010e06373439e404b8256160412085391776095406786dd0dc2120c5fe8699015a01fc1d1829d0b7a012a03fcbc51afa120423586190906040c19e803b0b7a042c14e8bd102c2038c03f861702760d9432d800280771d0c0cc8740806b1c9c3948dcd0e9d008e01a80230ec900d6017802300860094120872b0eea02e436e8bc5175e1d8c0ac86ae8047)) (q (ReplayFast.packedGroup 6 0x2fd41ef85171a16090c006882d0bb20b6467683d90a35007e034801f002e176401d8057173e012c2a685eb06f6028c08487be809700ec00b85d9003e015c5cf812f000a042c025880f0f8220543f987d30f6203ac0df806b04a601443ff833b0cc209d440486750cf602dc325866f027e2fdc1e5812d077a11cc0e582fd0a4e137c36b8ade80a3094c07588150bb2359424b880909f632f433a864b0ce202ec5fb404b80ae029201dc017105a007c097801b0009007e00b801f007617ac2a68015001a17640028d3318960dec24887f1019e199419f8135026e198415b867b100e19bc05b83010b1e137201dc01f0a9a35cc00b401f802e0054006800500fa312c0258015000a007c42b880f0ffe1fcc0028815001a17640858135026e0cec33088090cf602dc337813f0b1e0d0200fc5d9105a36340288c33003e02b401d83431045012e00a85d90b3212444164017800a312c02d800502162f3400b87bf04861c6c38c804b0256019434787f10a9a00141bd8d3b072603ac3fe80910db60f84078405b80b601a6625800480b7005c025805b00d101ae002833114be35b41a280b705c20cac242870b0e120e2406a4069800a042c5e683ab0a9a0f9c23d813b00d20dec1ab83b31772153c5c78c9300d60fac34a868b02a21a3c38086f1193a1c22035c13d068a2a043e540698276153423d806904762fcc09e8d55160d01a6349869508d61a2c6118d5e80b70014025801700ca1534085847b0276020c071806906f60ecc077805b00d6096c2a488ed044e197a035c3b30c8e02bc695405b87660d5c6b2806b00b611b403788ae80b717cc267805b168101a60348bf30f762bec3c34083800a15340418c0b06f502ce1ec8060810704ec2a6847b00d208ec5f9813d0f7603ac50340698a9a1a443498697179211ac35a8c230f7603943e281bb08d901962a6819d020e17d423d813b1649005e0028c4b000a042c5e6804b017a038c2a680f706f61b1c07680f3002a11ec09d814500ca01a400b87d10e321c6c6a98537003a158433e8c7109f603140e34017800a012c00a80bd01c6153407b837b02761b1c23d814500ca03b4079801709f632f449d846b0a6e1a4c5f987ca802f005409d80690b120eac0f88d6d07d61a54345815102162f3407c8c1b180200741c48017016631c4433817307ae0cbc202834f035e068c06540698a9a17cc6768d31038e13ec49d4065800a042c5e680ed01e60054025854d03f2072432385f3164a04dc4ca80a1015e01a400e806518e205bc0418ada828b17d43fa8b2518ce04dc40080a1132902f60a5801500961534002810b03f205242fa8bf5017a03161988a5f016e051409f85c907ae0caa05ec04b0a9a0dec2fa8589027611ec00283ab02160fac34a868b0cc6055427d81f102b604d44af8a01018a02f41a78c25028a04fc2e48b6682b727ec3058361194e2c420aac55b0aba0df415c8d5482a31c0c61886f2827b0cc452f8d6d016e0b8419586a50279052e025854d0be6052600a854d08f6337c09dcd571ab61fc2094c3570a2e341415f8576820f090c21340f982ae05440d540938ad2313a025c093009603e440a87b104d21f4c08387c10486094c390871f000a042c5e6812b18961a3c3f981a5101e2fcc07586910d26319c32586710c3211ac3ff8bf702760d941de809104e60c5c2978808820f03e4049800517ea203c40a87b10e421c7c0858c4b18361fcc1c4879108c203340a484b5101202dc5c240f98126012c2c480050bda029206ac10b179a1144498813f025a30040fd8cef078207a406540cd97e60d142308d60814b14f41dc8c4b0af22edc295404b81260014025815108261c9c38f8be3199a193437e8519035d012e025881d102a00143d885c10dc21a645f98c4b0fe5012e04980050096006a017c0b71bcd006e04a83b9021632340918073005e006c1368d05020102560858bcd07ce065446d803c80970ee42d984430a3202b46e687171896323438187290e160e8c02f82550095024e002819d00fa01e4002810b0be20e042fa8713008a067404981550de2333437b825302ce2a1c53785c902da14a44d34093800a042c2f887130b9e372c002407d814a10a4123824307721f0c3928c1a80f3002403a809300f2100420487190e121bc423b807c812720543f9879108f601f62308b2480f30ee403a806d11ca042c1f3812315ee06142958dd502f214ec5498cf115b208343818b2280cb047c0798647002d001e00380110331017609b8990808b0f9c02a8507160900d609a813712c1005e60d838902162f3408f805d17d10016022806500ae005c2ec8b9f0e7a1b9c371814b025e1cfc0958243037e01f4110874700f20e8c08487450e9635940b280350e921ce43a18d6d04a21d0433086750cf619fc325866f0c3608e409481910276063c1de8585012a1a1c13b84df19720dfc14c829b01aa001203ec04500ca005c097859701f101e639e873f037e090c09785d900ae08843a383a302121d2c64b84b5006a1d0419980790e8500d639e80351ba501e639e873f037e176424b803589f618fc1148730802f052c0ad873d002e1d2c09c87470a6e0eac37486e5008a01e4032873f0db21d341ef807d016e1d2401a80a70d2a1d0434583af05060b2c6088cbf09f6150a03ec73f0e8a1d240a5815b0e7a) (ReplayFast.packedGroup 6 0x15ec173802d0192006452f8069166102360868015003e06742d085a70b5a145c0aa89cf077206a4083856704ba009c0ab815b02360e3c60280b90d3e023205cc88f118e0764468408d82360ee403c811d030a0f6c15480b9011a0c84233410d802a007c0ce85a10b4e05544e783b91922049c109810d070e049c0ac825d004e044c51d893915fe29fc0be88328227041c08981d915ba29dc0bd88328227044c52d891b030220ca0adc1db03c1055e46288cf03b222320aac19d0a1a145c2d38c370a8200545e78b7b078234846074153822e08d20a8c2171b1d052e4b181dd12cd052630e882481e30f9c078406380c61d920a2c057173d04fe0a7809e827b04f44e88a6303de28f209ec13d140a07b44f6413d83d607cc581413b800a1da209ccd37067a1fe2099c76b067a1dba098c76302721dc2097caab03c62b22096c14f07722d545bc895d010a0ff4017412581de007208cc07507720d2c00d4113911a223c5828a12820f00140834109876215dc1b582d6820f00543b0410586ee359c35940fb8d5612a207cc42316f9033e067813e8187100c17180c281e700143b9401980321dba078c11718b903961c4839d0736155a025c04b143628840ee8a1c81ab0604684406580ca2b3a04dc065013503460328be48163019405840cf80ca318a063c065164502660328098818b019469540c380ca31fa05ec0650a1d02ee0328c00817301945d940b780ca105a00ec065003900f601e80b70312062c49f40b7984e2912059c0c305bd02be2e48992815b03ec07f80411bd1029e114822f0fa5028e39882290e79018e0318774813f024c44488d503c62302049c09306a2225a049c1d903da2322045c8d9113607644664089821e1caa042c3b90aed020e041897f03c625c2041c1d903da25ca040cba912ba03fa025c04b155e0764554404b83da078c5524045809602040c08044810324fc0be8a4480ff28b453181dd147901f629e828c80f30014376406d87f2339a009c0050ec1003e009806d023e001e032800f000d01c615880b480d70944367802680cb0014377405383061e72028c0510a9204ca028c06107be0d5c1d988af0a92043c0328d3d00e2096c0288053026201e41b7405386ae0ecc457806507be0414030806b00a2022c03885c9010a02040498ddf057a15240878d3d00a6032a028c06b00e217242a4810f00ca34f41d9810500c2162402883df06ae22bc1f283cd011a01f415180810112024c6ef8053195d01f603083df021e0ecc077836f00a60492038c54900ca043c69e85891b2201845fa83df07ca13340b08bb080cb01ac2f683b3020a16240288bf507be0d5c45783e5021e01c4153807f0106172418e832107b62ec403280df00f901961f283570b120f7c1ed8bf501de04c40408b5516f6377c1fe86b107be0c34143806481070f7c082806100d601c41ab83b3115e01441538083181603bc00e808107ca162417483db0116024c6ef8327013e0ff41a486b0813f0d5c1d9810f0a92302c1f28bf516f6155a049c5210a22168c1758416810701441ab83b3115e0a9c2c483df020a25f467f8d650ef501fe236825b1262196203ecb5506e101c61ab83b3115e018415483e50a920464657406b8b120f7c2a486c1020a0d5c1d988af00c21ddc03583e500e206e4087855680f3014c08f406b899a0a7c035407187be16d41e78cc080df00143b7406b87661ddc20b8511092e158a034c4d509b22cca030cc0b17ea043c1ab83b301de0182032c3df0b4612c41478dde80c310145bd854b03ea155a02dc615129e24a42fc405187be043c528403986ba044c01c404b950a24b40c38a18808b05ec490403d94ce2c1c0c38954805f024c66340258bd6029a00fc2030792047a00dc29f1a6a01c200bc72d000b006400b87e30036005c3f283ab0bd602e41f586950d16001462581f90fb61f2464e87848033006400b87e88037006400b800500360d5c1dc810b07ce1c1438387e9179a285c32f819500fe14f4022809f0eb21f242cb812f0f721e143d385e50fce0674124816701de2a4c00e85c9054e1f8c0638a908037006c0028019002e1fa42f685890149006e00280170772042c38387e7033a00f403f80450f921ee43c287a7049208a41074019800a005c2dd8019003e1c1400d401f803216ec0c9801e8033005c38285bb000a00640858bcd0e0a1c1c347401b87ee01fc00d40198032009400b87e50fc21ee429a85e1045e1e12012c0050772006400b810b0e0e1f843dc809501d633b43e483cb07a60f6409681fb0202009401780610fb6319c3ee40258fbe00943ed8dc90fba09643d340259a021a443388bc9082a1f8a00cc019002a007c00b800502161c1c3f08c4b0fb6012c05b813f07960f4c1ec80610fba0e0c27d85f3038d007e323801f159e001200fc01f004a005c32387e900d2014400b800502161a043f087db016e0e0c09f87dd07960f4c0594051802e012e3d387e50fb633843ef403b867e33f200fc005002e153441585f1003206743f387b9049201e200cc0050772191c60d4017802e007c068801f02a6055c00b8005199a00ec09786fd037e012c2cb871500321bdc07589d702ce1bc2025c01f002e1c9c2f187188077005400680f90a3210a200fc03b003e00141d9810b179a173c347403b800a007c00b882b105a))) (q (q (ReplayFast.packedGroup 6 0x18c0118754804301dc0ce802f03520044083801500622e3c06d8b7b09ee16bc1ef80ff0202043c019802080ef014c00280d4808703d4092402f833a00b40d48011005e365402180050ed9010e02981070a0600440168593061203ac4e9804300b300143b240438352041c28180eb141210944fa822f074e090409583931b6a189c2ff85eb07de128c2c3807c805f00b40088107105a0c22016c015085a00b401784f3139e2d5429680dd181620b400880151736103c23d844d089623645bb402f8022041c016882d02bd00b62168011020e005401689111ae6057a016c011085a16845db847480432d7c08f83f116f50046016801109e606b2008c02d005e00540108011039a101423a402f8342049c01080110be6377423a847b00b2142c226809c805b010c08381a10b4e027c2d48021002217cc016807708ea11ec053844d080d00b6083802d03ca1cac00a847b011200bc08840778086169c08381a1005a027c008807700b2020a03bc0210086041c0d085a703ca00b400880770216022600a847508f600bc08e40778086169c0d0810704ba009c2e64043804217d2017c3b7075e03fa010c56f0ad606840838015033a16a42f68089005e0e6406b8111039e043c08981cb00ee010c055802103b22962017c1a10ad6049c044819d0ad215bc0088107002a042401680ad023a00bc5af8476821304c40d0856b024e02240ce85ed0b3e16a40d48011002a0424083826300c6223c46881ed11dd04265bd840508ee102c2b4856f005e04a415f82c306be0e3c3398108826306842b58127011200442b78569033a00541f380ad023a18c423b4127820e005409f411d820e00542028cd716f6027a056c0ad01fe002c1ae8d05025208ca044c011034215ac2b78569033a17b400c8107002a07940a78089023a0f9c66b847718aa0afc161813d028604e208ec1a10ad602245e8872a8113041c0f280150111044e0858c3e8223044408581ce821b0d0c3b441098616074c1ca829f05d9022611a81530111040e10c82348107043c2628222805b020c01640df845e1d52063c131020d00b601688c2818700143aa4095936a078c4d6407784c2010c2e64011802a02542168011085e030c2fa85a91bbe10c41fe85d900f2041c22c847b014e0edc03b80c700d102562168011085e030c2fa85a91bbe00542f9809507f2131402b8d91021e08946938d1508f60f045b040c3812a0044217842d08620ff41fc80150ade06742f680df021e030c2b240df833a37a40838015039a07941e08179020e079403c80c700c6037c54b40958022040c04a810f180a11ea04ac19d0022040c04a85ed04c5025612d80950be5040e008819d04ba040c2f6825e8207312c23d40df833e1d52008c42d08620ff400a801100ee040c07f4077820e00540e681e48023042400a872b07ce10b421883fd07f2041c262811704b606742f981a7020616a42cf856f08e203fc0f28b79029e004400580df07420f6c03b82a906360c8c0654109802a1cac08180ff085a10c41fe8107002a07940e68b79098a08745c68b4c820710bc0ce82831a0a11ea072c6850ed21d9c1c1876c815707b40ee80aa81ab17ac3b7407d86a60bec179807c81a3001408140c396f62f42053c0a70f2208ac3c140af8306063448940ab944a221c0104093821e18c2046c5ed0921019603c8064810b328c35c407f872a0392038c5e900e1001e03c800680fb2efc1b240698ee21db454e876080a700143b8404f821e15041dc858a80931504042402183ae00840d38068804302340eb81a91462013c51780211466134c0374021811a28d40278a2f0aaa075c0d48a31021a012c2408421004201244cf80c100fe0be425286a90d420fb402989151a2e2832024c1a9146205ac5068d17122a063452186030d1a030a010c08d009e28bc086804b00f6075c0d48a3103ca138426f807f146e008417782fb018228ac4cf807d0c6e18e43028613012603241a7891506260124055409385560b2448a818d12c901f602080c1133e12040e281b7141a28a468b85c9015e1a946f2828f16e601f4084402183ae02340d4810d0096013c5178a3109c201fc0108481146a108408e8092804300840648914812701ec04b404f83ae06a4086804b011a28c451a81e501260344037814d009e28cc0938156809f01ec240842109aa044c51b86370c7617ec32d85ff095224cc2c98a2b0bea10bc163856f17de28340da80d5122a013c017415780f6055c515802b012d055e21782c716d5053604681d7035228c4068810d009601ec04881e5024e025c010802b122a28ac0a5c42f02b9049e04681d7035228c4068810d0096120451a8421023b184408dc5ff017212a2068c1e505de0bec068411396b605344cf8b8d141904360cd81d681a30be451586c900fd02360eb81ed03b2023403780d103362aa2068c06903ae06a457281d903da034449a80bf13620324570864309ae05ec5738d1714f1034603d81a915ca061c35e86250c0e183c01481d903da025c17c8ae10182290c4d840c396a202e62c9819c811b069c0eb4083810607b40ec88ca810722640ee888680d3020c0a5402d91ae078c445401f811a043400a801f033a14542d085a70b5a145c0aa89cf077206a403c81070426326c1c8839718ae03441308043071e123406183db1082) (ReplayFast.packedGroup 6 0x14d41d680c2806f00340098057006e00f603a8008806f0bbc01383a900761a54345800b00a2158c2cb876309f632cc029400b80161db2017c00700de0454004834301920042016c345004d00a626080cc804f00143b340198a7a172426384c90059002e15582ef04ea00a40134007800a035402985d9000e0064024858900161cac5cf805a8017001c00c853d0bb2002c4ae402d817a2572001c0030119002600180088057000c2484029800633d2013c0031629008e00185b68043000c2d8401f80062c6a00bc00311bd00560018a8a8023000c58e400f85c20a92006c0030019002e001800d0a3200143b282430ec1001e002876f0bd21dca001c1a10006006400f80070352000c008801500ae002c01088351ae6365407f83c102b2005c0078549005a1b0c0118222801f001c0078106803f000c00c8007000a1cac00f8021033a041c0f280030022005441a80230d86152427a4023800e005401781510192008a007c0a7004d002e00880150a7a0202003c00300ce35cc2d08019000e00440838835001e002c053800500d609740154023804600a2005c00f00ce000c00c850b0a9235cc2d080110e5605641118b870015003e03380031ae6004400c80150a8e15240a2802d001e1caa015ca3b14fe05fc57c4029923e00a421a89168053062c3664017802201846268141018200ba001c00500c606840038003002200f43aa4003834e068400180111302041c00a896903da07ac0ec899912c22e2c4ba40038022000c00b80290352032405f8b3d138e00ac5a183151602011c0268d21154500ae0d48011000606840488903120a00a4083844900562e6c2b6801f0ace14ac5848045014500ae0088a69020e2d140f68b088053005c00181a1002206a40648a69167e02fc59e841f138e00a45a18d17154605fc1f98148805312ac5ad40178336004400181a91589000e0d0819b002202fc0648003144626ac56084250c860be405486110bfe32b45638d1714e205ec5584003800600dc0d08011019202fc01482ef05f224ac5328b3b11fe27140158a9f1a4a349c1fc854b051e2dcc1d7807501e215e400b402b82fe00fa014c48100f6068400880bf0052182430883110bfe00ac05c8a0e805726945ad81c514d6345c50c4029800600dc0d080910022032405f8107012e00a4073889b13aa052c0218a67003e01d4002847c800706840cd80910932032405f8011016625ec025802b0006255c04b807b1355000e211819b0022041c00a860d0c22196c2ff8003055601945118ac1055e32b45618ac716d6123c2168769005e04bc0a384f480cb18442ff80b901f1012e00881a103362afc52e89c3090200a44ab860906222d6c0e28b391a2e2a6a013c107002a097401385cd171e09f2022c1a900220b3416882c5061625ec1d081170ed100c6002876101be1dc2005c5a10022174c032800b044500b668a86c0801700545aa800b020606a40088263033a0f5439580c9003e0144602802d194a02cc0d3876912f600c406a8814806306a408383431406137c069402f80ce005403e80570022041c0d4819b034200bc01881e5009635cc6ca80ff078201140b88d151a9101166de8107013e01f41f28045014e15243698556808b041c0088031046229cc0d98045017e127c02dc00504b9011604a89a0805f068401081a70352005403e80570022041c0a88103033a36541b685af078e011441a805b081e03fc110802f13b1016e02d8bff027a1a9c08f80bf1ad2048a02dc07901b60d7c05d8b8100b6247c03b84e50ff9011600a815100f2004408383090c7a036c07f835f028a02ec022875480fb001413140778046016c20c893c80cf0014031c01f0e5500fe22085f6803f007c00a803f00c6042c1dc84f3038101960088d4e80c7018c00a801100ae029400f4063877201e4031801f19da031406c80e080c7055401f401f803e00fa030c3cb19a100fe00882d90772005408385fd12ba15cc29d8c57007e2d24018801981a20062024c04917c2205c3f1819d048e0032024cbe10bd203ca011c91f031202ba008c19d000a00442d380230e5601242f685d900c1008e39580230be5018600281070caa1d92011c5ed0045010e00a80790e56364c04380ce802f1dc400b845f0ea900be02182ef005d010e0cd89dd034e25640d489f10342272c2128481008606cc4cd80611b6a046c313406182fa02fc4864043833627740d3895900f606844e581a913e2109424080fd046e05fc31d89ef0bfe00442548d8913ed00be0d389590342272c0cd89dd035227c401789e9036203f40be817f121a27bc00880c9125627dc4f689eb09c6092a017c19b13ba069c4ac81a1139600a40d489f1084a00bc2c98043000a1d7a021c07b090206cc4cd80c113da0be407d8096805f06a44f8819b13ba069c4ac802f036a06cc4f9899b018227b417c87a5052227da017c1a712b206844e5819b13ba06a44f88d8b01fa27dc0bf801113dd008e01180650bea008c2f9805100221764083877100de1d8c1158537004a1d9c033876b15421d52011c0050ede014c002810706f603ac57d8754800f041c0088077005e00845c3800500461cac045842d002a01e400380430eda14b4063835b09e2024c1f84023833a00842d0801100ee00bc00a835f06d20014395842d17362da45db8061182a)) (q (ReplayFast.packedGroup 5 0x2006c3e30032013a004c10f04ce0d5c5e78c1f01de04b403f4003800a002c002806f0dda0cf4260800700021cac00180f3001a0024013400d821e01d41db827f183e04841bd805301c61d5a001c0050e560c4c00f84b700da006c037833d000e00042c4802b000612c402880a1001a1a94029852d1762030c28481fd002a117c069401f803601bc19e80050982001c3b28021003e008c64c80271b5a014a00fc00500de001c0798247003e0054061401b800a01bc19e84c10626133c00d80270016008e1a680a100ba007a00dc06f067a13040038009810a11e4061400180de001439580230016000429b854d000e030c35d80251542009c3b5801500ea0d1c1db829f10b20b542178b688003002c00d80070046014c0618167002a1cac05080030002032c6928009026e00ba00ac349069a1dac01480268013032c00a8075005900063768055018200bc09b8015068a04cc0138001017e0022017c6ed000e25b44b7834502660004013401b80461dd4005800706aa1b8434c872b17e6009c03a83b70dda0bbc13f834d053a08ec00d8132804700143b14021800a002a009c0b1065500361f0802280030d1c2638b57017e0a7c1f285f50a7a0ed418f800108921714074862d08e202dc1408ca901ba02c2005c00d0016030a006c00d0186004c39583b700ea35bc376806f000e0024086813500421db407b8495013200d2010c72b00ea08ec010869300a611ac5a98d6b18410036006802f01850036003872b0b6604ec013833f001900be395805300622fd407985e7005d00c6013813b067e1cac003800d801a01ba010c075076e32bc3b183a304761a543458d7100dd004e009803700a500363b6823b0d2a198c1d1802704ca319c07180c308c2325415d400b8e5604ec00585d9004201bc018810d001a004c3b18027183e2f3c23083a90076017c071869518ce198c3b682bb04e63412018c13b0e56002c010806f021a00c2009c0210e5617b4009403180de17643958053006217cc22f83f500d201443b140378e5601d41db85d9195e1d8c35d806f021a111a017c0530e5604ec01380e500761a543458c9d0ec631043b0850119d10086079813b00de17d436f80c30e561bb42ec8d7f004e04643b5875f098201c408280b4802704ec03a8c1f0bb2001437687750ec604643b582590ebd00362f680050eea04ec0378343000a346c29c813b00de176400682dd097a170a006c0050ed614e403785d9000a01e408c80270752336425f875e8017004c005824300b1002e01782ef0026003400280370eea00f4013800b007e014c682851717d6010465d8020807f003401d86950d16) (q (ReplayFast.packedGroup 3 0x44002800d0ec21bb4003872b0002014c2808a2700161b4413f868b018633a4013400180220014006872b0002000c3b583e30a820022008c00f000a00343b0876d0746001c079865d0ec9003e0108005000635943b5400d800a1cac00280030ed60f8c37680070002043c00785490eca002c0378c0506920b846b2802701e60d141238011002e1c4c2fa800d007232bc0398012801f001400a876d0eea003c1c483b900a60014001876b000e002c1a48531096a3594079857f17f6176a007c0150002043c00286ed00061dac0058caf176a30142a782e1069200cc076801d002602c404d800f05ca2e8404740159882) (ReplayFast.packedGroup 0 0x50ebe00143b2800f01e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18858 : (runProg 6 (evenMask 217) (s18858,get4 s18858 0) p18858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h72 h78 h86 h87 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u84 := (R u88 (R u86 (R u72 Z1239 72) 86) 88)
  have u96 := (R u88 (R u86 (R u72 Z1241 72) 86) 88)
  have u120 := (R u88 (R u86 (R u72 Z1243 72) 86) 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5766 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1352,Z7278,Z1352,Z1352⟩,(R u113 Z2510 113),Z3351⟩,⟨⟨(R u65 Z225 65),Z6294,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1770,(R Z7526 u92 92),Z1770,Z1770⟩,(R u49 Z2688 49),Z3716⟩,⟨⟨(R Z510 u78 78),Z6674,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1969 u46 46),(R Z7755 u92 92),(R Z1969 u46 46),(R Z1969 u46 46)⟩,Z2959,(R (R Z4474 u32 32) u96 96)⟩,⟨⟨Z997,(R Z7000 u92 92),Z997,Z997⟩,(R u43 Z2224 43),(R u45 Z3115 45),(R (R (R Z5342 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1409 u92 92),Z7421,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2527 49),Z3491⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z6372,(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨(R u107 Z1818 107),Z7560,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2748,Z3795⟩,⟨⟨(R Z613 u80 80),Z6792,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z2034,Z7788,Z2034,Z2034⟩,Z2989,(R (R Z4580 u32 32) u96 96)⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),(R Z7072 u92 92),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,(R u107 Z2241 107),Z3191,(R (R Z5414 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6012,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1519,(R Z7449 u92 92),Z1519,Z1519⟩,(R u49 Z2579 49),Z3572⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z6494 u92 92),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1867,Z7622,Z1867,Z1867⟩,Z2797,Z3860⟩,⟨⟨(R Z773 u80 80),Z6849,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2061,Z7847,Z2061,Z2061⟩,(R u107 Z3035 107),(R (R (R Z5012 u12 12) u32 32) u96 96)⟩,⟨⟨Z1267,Z7146,Z1267,Z1267⟩,(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z3235 u47 47),(R (R Z5614 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z6086,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R Z1621 u93 93) u96 96),Z7475,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,Z2647,Z3653⟩,⟨⟨Z455,Z6586,Z455,Z455⟩,⟨(R u109 Z1918 109),Z7721,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2852,Z3885⟩,⟨⟨(R Z908 u22 22),Z6916,(R Z908 u22 22),(R Z908 u22 22)⟩,Z2175,Z3076,(R (R (R Z5237 u15 15) u32 32) u96 96)⟩,⟨⟨Z1315,(R Z7238 u92 92),Z1315,Z1315⟩,(R u109 Z2363 109),(R u48 Z3270 48),(R (R (R Z5711 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5771 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1359 u92 92),Z7288,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2514 113),Z3372⟩,⟨⟨(R u65 Z233 65),(R Z6310 u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1775,Z7532,Z1775,Z1775⟩,(R u113 Z2712 113),Z3735⟩,⟨⟨(R u107 Z542 107),Z6725,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1991,(R Z7765 u92 92),Z1991,Z1991⟩,Z2970,(R (R Z4554 u32 32) u96 96)⟩,⟨⟨Z1004,Z7005,Z1004,Z1004⟩,(R u107 Z2228 107),(R u109 Z3134 109),(R (R (R Z5374 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5869 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1415,Z7436,Z1415,Z1415⟩,(R u49 Z2532 49),Z3498⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z6410 u92 92),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1833,Z7586,Z1833,Z1833⟩,(R Z2759 u22 22),Z3813⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z6800,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z2044,Z7793,Z2044,Z2044⟩,Z2994,(R (R Z4588 u32 32) u96 96)⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),Z7098,(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,(R u48 (R u43 Z2247 43) 48),Z3200,(R (R (R Z5542 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6034,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u14 Z1538 14),Z7455,(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u113 Z2602 113),Z3585⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z6526,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1876,Z7632,Z1876,Z1876⟩,Z2830,Z3868⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6853,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u72 Z2079 72),(R u107 Z3044 107),(R (R (R (R Z5017 u12 12) u32 32) u96 96) u120 120)⟩,⟨⟨Z1284,Z7191,Z1284,Z1284⟩,(R u109 Z2316 109),Z3246,(R (R (R Z5653 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z6118,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7485,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2652,Z3671⟩,⟨⟨(R u14 Z477 14),Z6612,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u109 Z1931 109),Z7732,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2864 u24 24),(R (R (R Z4084 u12 12) u32 32) u96 96)⟩,⟨⟨Z954,Z6945,Z954,Z954⟩,Z2197,Z3083,(R (R (R Z5269 u15 15) u32 32) u96 96)⟩,⟨⟨Z1320,(R Z7249 u92 92),Z1320,Z1320⟩,(R u48 (R u16 Z2455 16) 48),(R u48 Z3278 48),(R (R (R Z5716 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5777 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1381,Z7402,Z1381,Z1381⟩,(R u113 Z2518 113),Z3380⟩,⟨⟨Z247,Z6326,Z247,Z247⟩,⟨Z1781,Z7536,Z1781,Z1781⟩,(R u113 Z2720 113),Z3758⟩,⟨⟨(R u107 Z551 107),Z6758,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1995,Z7777,Z1995,Z1995⟩,Z2978,(R (R Z4563 u32 32) u96 96)⟩,⟨⟨Z1057,Z7024,Z1057,Z1057⟩,(R u107 Z2233 107),(R u109 Z3145 109),(R (R (R Z5379 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5962,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1434 u12 12) u32 32),Z7440,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,(R u113 Z2552 113),Z3506⟩,⟨⟨(R u72 Z330 72),Z6422,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1850,(R Z7596 u92 92),Z1850,Z1850⟩,(R u86 Z2780 86),Z3825⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6812,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z2049,Z7807,Z2049,Z2049⟩,Z2998,(R (R (R (R Z4942 u12 12) u32 32) u84 84) u96 96)⟩,⟨⟨Z1159,Z7126,Z1159,Z1159⟩,(R u107 Z2271 107),Z3206,(R (R (R Z5548 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6058,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1572,Z7459,Z1572,Z1572⟩,(R u113 Z2613 113),Z3595⟩,⟨⟨(R u1 Z420 1),(R Z6540 u92 92),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1882,(R Z7696 u92 92),Z1882,Z1882⟩,(R (R Z2838 u87 87) u120 120),Z3876⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6870,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2102,Z3063,(R (R Z5025 u12 12) u120 120)⟩,⟨⟨(R Z1305 u93 93),Z7196,(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u109 Z2323 109),Z3258,(R (R (R Z5668 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z176,Z6178,Z176,Z176⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7500,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2668,Z3680⟩,⟨⟨Z495,Z6626,Z495,Z495⟩,⟨Z1950,(R Z7737 u92 92),Z1950,Z1950⟩,(R u113 Z2921 113),(R (R (R Z4274 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z6982 u92 92),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,Z2204,Z3099,(R (R (R Z5274 u15 15) u32 32) u96 96)⟩,⟨⟨Z1324,(R Z7253 u92 92),Z1324,Z1324⟩,(R u49 Z2493 49),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z5757 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5785 u32 32) u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1398,Z7410,Z1398,Z1398⟩,Z2522,Z3452⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z6344,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨(R u43 Z1792 43),Z7545,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2734,Z3762⟩,⟨⟨(R u107 Z558 107),Z6784,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z2020 u47 47),Z7783,(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2985,(R (R (R Z4574 u32 32) u96 96) u120 120)⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),Z7036,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,(R u107 Z2237 107),(R Z3181 u46 46),(R (R Z5393 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5996,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1487,(R Z7444 u92 92),Z1487,Z1487⟩,(R u113 Z2557 113),Z3524⟩,⟨⟨Z341,Z6438,Z341,Z341⟩,⟨Z1862,Z7602,Z1862,Z1862⟩,Z2791,Z3831⟩,⟨⟨(R u14 Z688 14),(R Z6840 u92 92),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u48 Z2054 48),Z7831,(R u48 Z2054 48),(R u48 Z2054 48)⟩,(R u43 Z3018 43),(R (R (R (R Z4969 u12 12) u32 32) u87 87) u96 96)⟩,⟨⟨Z1164,Z7140,Z1164,Z1164⟩,(R u107 Z2278 107),Z3210,(R (R (R Z5598 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6072,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1590,Z7466,Z1590,Z1590⟩,Z2628,Z3620⟩,⟨⟨(R u65 Z437 65),(R Z6568 u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1888,Z7704,Z1888,Z1888⟩,Z2845,Z3880⟩,⟨⟨Z883,(R Z6907 u92 92),Z883,Z883⟩,(R u109 (R u107 Z2139 107) 109),Z3070,(R (R Z5201 u15 15) u84 84)⟩,⟨⟨Z1309,(R Z7205 u92 92),Z1309,Z1309⟩,(R u109 Z2327 109),Z3264,Z5685⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6210,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1748,Z7520,Z1748,Z1748⟩,(R Z2678 u84 84),Z3710⟩,⟨⟨Z505,Z6654,Z505,Z505⟩,⟨Z1959,(R Z7743 u92 92),Z1959,Z1959⟩,Z2942,(R (R (R Z4383 u32 32) u87 87) u96 96)⟩,⟨⟨(R Z988 u87 87),(R Z6994 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u43 Z2213 43),(R Z3103 u92 92),(R Z5282 u15 15)⟩,⟨⟨Z1340,Z7258,Z1340,Z1340⟩,(R u113 Z2506 113),Z3318,(R (R Z5761 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5767 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1353,Z7279,Z1353,Z1353⟩,(R u113 Z2511 113),Z3352⟩,⟨⟨(R u65 Z227 65),Z6298,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1771,(R Z7529 u92 92),Z1771,Z1771⟩,(R u49 Z2693 49),Z3719⟩,⟨⟨(R Z511 u78 78),Z6698,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1981,(R Z7757 u92 92),Z1981,Z1981⟩,Z2962,(R (R Z4476 u32 32) u96 96)⟩,⟨⟨Z998,Z7002,Z998,Z998⟩,(R (R u43 Z2225 43) u47 47),(R u45 Z3121 45),(R (R (R Z5353 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5792 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1410 u92 92),Z7422,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2528 49),Z3493⟩,⟨⟨Z300,Z6378,Z300,Z300⟩,⟨(R u107 Z1819 107),Z7563,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2756 u22 22),Z3800⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z6796 u92 92),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z2035,Z7789,Z2035,Z2035⟩,Z2990,(R (R Z4582 u32 32) u96 96)⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),Z7073,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,(R u48 (R u43 Z2243 43) 48),Z3195,(R (R (R Z5511 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u14 Z1525 14),(R Z7451 u92 92),(R u14 Z1525 14),(R u14 Z1525 14)⟩,(R u49 Z2588 49),Z3574⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z6496 u92 92),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1869,Z7626,Z1869,Z1869⟩,Z2807,Z3861⟩,⟨⟨(R Z774 u80 80),Z6850,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u48 Z2063 48),Z7850,(R u48 Z2063 48),(R u48 Z2063 48)⟩,(R u107 Z3037 107),(R (R (R Z5013 u12 12) u32 32) u96 96)⟩,⟨⟨Z1276,Z7157,Z1276,Z1276⟩,(R u109 Z2313 109),(R Z3236 u47 47),(R (R Z5615 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6090,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z7477,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,Z2648,Z3654⟩,⟨⟨Z459,Z6588,Z459,Z459⟩,⟨(R u109 Z1924 109),Z7726,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2854,(R (R (R Z4081 u12 12) u32 32) u96 96)⟩,⟨⟨(R Z933 u84 84),Z6935,(R Z933 u84 84),(R Z933 u84 84)⟩,(R Z2176 u46 46),Z3077,(R (R (R Z5248 u15 15) u32 32) u96 96)⟩,⟨⟨Z1316,Z7240,Z1316,Z1316⟩,(R u109 (R u107 Z2419 107) 109),(R u48 Z3272 48),(R (R (R (R Z5713 u32 32) u93 93) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5773 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1360,Z7292,Z1360,Z1360⟩,(R u113 Z2515 113),Z3373⟩,⟨⟨(R u65 Z237 65),(R Z6312 u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1778,Z7533,Z1778,Z1778⟩,(R u113 Z2714 113),Z3737⟩,⟨⟨(R u107 Z545 107),Z6739,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1992,(R Z7768 u92 92),Z1992,Z1992⟩,Z2971,(R (R Z4556 u32 32) u96 96)⟩,⟨⟨Z1005,Z7008,Z1005,Z1005⟩,(R u107 Z2229 107),(R u109 Z3137 109),(R (R (R Z5375 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5870 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1417,Z7437,Z1417,Z1417⟩,(R u113 Z2549 113),Z3500⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z6414,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1837,Z7587,Z1837,Z1837⟩,(R Z2760 u22 22),Z3816⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6801,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z2046,Z7795,Z2046,Z2046⟩,Z2995,(R (R (R (R Z4927 u12 12) u15 15) u32 32) u96 96)⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),Z7106,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,(R u48 (R u43 Z2248 43) 48),Z3202,(R (R (R Z5544 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6042,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1541 u22 22) u32 32),Z7456,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,(R u113 Z2603 113),Z3589⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z6528,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1877,(R Z7688 u92 92),Z1877,Z1877⟩,(R (R Z2835 u87 87) u120 120),Z3873⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6855,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u72 Z2082 72),(R u107 Z3045 107),(R (R (R Z5018 u12 12) u32 32) u96 96)⟩,⟨⟨(R Z1301 u93 93),(R Z7192 u92 92),(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u109 Z2317 109),Z3250,(R (R Z5663 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z6134,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7487,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2653,Z3672⟩,⟨⟨(R u14 Z478 14),Z6616,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u109 Z1936 109),(R Z7734 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2865 u24 24),(R (R (R Z4213 u15 15) u32 32) u96 96)⟩,⟨⟨Z959,Z6950,Z959,Z959⟩,Z2201,Z3089,(R (R (R Z5270 u15 15) u32 32) u96 96)⟩,⟨⟨Z1321,(R Z7250 u92 92),Z1321,Z1321⟩,(R u48 (R (R Z2456 u46 46) u47 47) 48),(R u48 Z3281 48),(R (R Z5753 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5778 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1382,Z7403,Z1382,Z1382⟩,(R u113 Z2519 113),Z3388⟩,⟨⟨(R u14 Z256 14),Z6330,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1782,Z7538,Z1782,Z1782⟩,(R u113 Z2725 113),Z3759⟩,⟨⟨(R u107 Z554 107),Z6779,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1996,Z7778,Z1996,Z1996⟩,Z2979,(R (R Z4564 u32 32) u96 96)⟩,⟨⟨(R Z1065 u22 22),Z7026,(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u107 Z2234 107),Z3158,(R (R (R Z5380 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5970,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1435 u32 32),Z7441,(R Z1435 u32 32),(R Z1435 u32 32)⟩,(R u113 Z2553 113),Z3517⟩,⟨⟨(R u72 Z331 72),Z6426,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1853,Z7599,Z1853,Z1853⟩,(R Z2781 u120 120),Z3826⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z6833,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z2050,Z7808,Z2050,Z2050⟩,Z2999,(R (R Z4943 u12 12) u84 84)⟩,⟨⟨Z1160,(R Z7128 u92 92),Z1160,Z1160⟩,(R u107 Z2272 107),Z3207,(R (R (R Z5549 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6062 u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1583,Z7460,Z1583,Z1583⟩,(R u113 Z2614 113),Z3596⟩,⟨⟨(R u1 Z423 1),(R Z6546 u92 92),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1884,Z7697,Z1884,Z1884⟩,Z2841,Z3877⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6872,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 (R u43 Z2103 43) 45),Z3065,(R (R (R Z5194 u15 15) u84 84) u87 87)⟩,⟨⟨(R Z1306 u93 93),Z7200,(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u109 Z2324 109),Z3260,(R (R Z5669 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z6182,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1731,(R Z7512 u92 92),Z1731,Z1731⟩,(R Z2675 u120 120),Z3684⟩,⟨⟨Z499,Z6628,Z499,Z499⟩,⟨Z1953,(R Z7738 u92 92),Z1953,Z1953⟩,(R u113 Z2928 113),(R (R (R Z4276 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6990,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,Z2205,(R Z3100 u92 92),(R (R (R Z5275 u15 15) u32 32) u96 96)⟩,⟨⟨Z1327,(R Z7254 u92 92),Z1327,Z1327⟩,(R u49 Z2495 49),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z5758 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5786 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1403,Z7412,Z1403,Z1403⟩,(R u49 Z2523 49),Z3458⟩,⟨⟨(R u72 Z277 72),Z6348,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u43 Z1793 43),Z7551,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2736,Z3763⟩,⟨⟨Z593,Z6785,Z593,Z593⟩,⟨Z2023,Z7784,Z2023,Z2023⟩,Z2986,(R (R (R Z4576 u32 32) u96 96) u120 120)⟩,⟨⟨(R u88 (R u86 Z1123 86) 88),(R Z7043 u92 92),(R u88 (R u86 Z1123 86) 88),(R u88 (R u86 Z1123 86) 88)⟩,(R u107 Z2238 107),(R Z3182 u46 46),(R (R Z5399 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6000,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1488,(R Z7445 u92 92),Z1488,Z1488⟩,(R u113 Z2558 113),Z3525⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6442,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1863,Z7604,Z1863,Z1863⟩,Z2794,Z3847⟩,⟨⟨(R (R u14 Z696 14) u46 46),(R Z6843 u92 92),(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨Z2055,Z7836,Z2055,Z2055⟩,(R u107 Z3028 107),(R (R (R Z4981 u12 12) u32 32) u96 96)⟩,⟨⟨Z1167,Z7141,Z1167,Z1167⟩,(R u45 Z2307 45),Z3211,(R (R Z5608 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1617,Z7467,Z1617,Z1617⟩,Z2633,Z3635⟩,⟨⟨(R u65 Z440 65),Z6572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1890,Z7709,Z1890,Z1890⟩,Z2846,Z3881⟩,⟨⟨(R Z904 u22 22),Z6908,(R Z904 u22 22),(R Z904 u22 22)⟩,(R u109 (R u107 Z2140 107) 109),Z3073,(R (R (R Z5204 u15 15) u84 84) u120 120)⟩,⟨⟨Z1310,Z7214,Z1310,Z1310⟩,(R u109 Z2328 109),Z3265,(R (R (R Z5708 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6214,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1754,Z7521,Z1754,Z1754⟩,(R (R Z2679 u84 84) u120 120),Z3712⟩,⟨⟨(R Z506 u78 78),Z6658,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1962,(R Z7745 u92 92),Z1962,Z1962⟩,Z2946,(R (R (R Z4384 u32 32) u87 87) u96 96)⟩,⟨⟨Z991,(R Z6995 u92 92),Z991,Z991⟩,(R u43 Z2216 43),(R Z3104 u92 92),(R (R Z5307 u15 15) u120 120)⟩,⟨⟨Z1341,Z7260,Z1341,Z1341⟩,(R u113 Z2507 113),Z3322,(R (R Z5762 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5768 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1355 u92 92),Z7281,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2512 113),Z3353⟩,⟨⟨(R u65 Z231 65),Z6306,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1772,(R Z7530 u92 92),Z1772,Z1772⟩,(R u49 Z2694 49),Z3722⟩,⟨⟨Z512,Z6700,Z512,Z512⟩,⟨Z1982,(R Z7759 u92 92),Z1982,Z1982⟩,Z2965,(R (R (R Z4514 u32 32) u93 93) u96 96)⟩,⟨⟨Z999,Z7003,Z999,Z999⟩,(R u107 Z2226 107),(R u45 Z3124 45),(R (R (R (R Z5363 u32 32) u84 84) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5798 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1411 u92 92),(R Z7434 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2529 49),Z3495⟩,⟨⟨Z316,Z6386,Z316,Z316⟩,⟨(R u107 Z1827 107),(R Z7578 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2757 u22 22),Z3810⟩,⟨⟨(R Z615 u92 92),Z6797,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z2041,Z7790,Z2041,Z2041⟩,Z2991,(R (R Z4584 u32 32) u96 96)⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),Z7081,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,(R u43 Z2244 43),Z3196,(R (R (R Z5522 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨Z87,Z6018,Z87,Z87⟩,⟨Z1526,(R Z7452 u92 92),Z1526,Z1526⟩,(R u49 Z2590 49),Z3575⟩,⟨⟨(R u72 Z392 72),Z6502,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1873,Z7629,Z1873,Z1873⟩,Z2810,Z3863⟩,⟨⟨(R Z775 u80 80),Z6851,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u48 Z2066 48),Z7851,(R u48 Z2066 48),(R u48 Z2066 48)⟩,(R u107 Z3041 107),(R (R (R Z5014 u12 12) u32 32) u96 96)⟩,⟨⟨Z1278,Z7162,Z1278,Z1278⟩,(R u109 Z2314 109),Z3239,(R (R Z5616 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6094,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1623 u87 87) u96 96),Z7478,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,Z2650,Z3665⟩,⟨⟨(R u14 Z466 14),Z6598,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u109 Z1925 109),Z7728,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2857,(R (R (R Z4082 u12 12) u32 32) u96 96)⟩,⟨⟨Z936,Z6939,Z936,Z936⟩,(R Z2177 u46 46),Z3078,(R (R (R (R Z5258 u15 15) u32 32) u93 93) u96 96)⟩,⟨⟨Z1317,Z7246,Z1317,Z1317⟩,(R u109 (R u107 Z2420 107) 109),Z3275,(R (R (R Z5714 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5775 u32 32) u96 96) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1362,Z7400,Z1362,Z1362⟩,(R u113 Z2516 113),Z3375⟩,⟨⟨(R u65 Z239 65),Z6318,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1779,Z7534,Z1779,Z1779⟩,(R u113 Z2718 113),Z3739⟩,⟨⟨(R u107 Z547 107),(R Z6754 u92 92),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1993,Z7775,Z1993,Z1993⟩,Z2973,(R (R Z4558 u32 32) u96 96)⟩,⟨⟨Z1009,Z7021,Z1009,Z1009⟩,(R u107 Z2230 107),(R u109 Z3139 109),(R (R (R Z5376 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5872,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1422,Z7438,Z1422,Z1422⟩,(R u113 Z2550 113),Z3501⟩,⟨⟨(R Z323 u8 8),Z6418,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1847,(R Z7588 u92 92),Z1847,Z1847⟩,(R u86 Z2769 86),Z3817⟩,⟨⟨(R u109 Z657 109),Z6805,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2047,Z7796,Z2047,Z2047⟩,Z2996,(R (R (R Z4933 u12 12) u15 15) u120 120)⟩,⟨⟨(R u86 Z1140 86),(R Z7118 u92 92),(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u43 Z2250 43),Z3203,(R (R (R Z5545 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6046,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1563 86),Z7457,(R u86 Z1563 86),(R u86 Z1563 86)⟩,(R u113 Z2604 113),Z3591⟩,⟨⟨Z406,Z6532,Z406,Z406⟩,⟨Z1879,(R Z7689 u92 92),Z1879,Z1879⟩,(R (R Z2836 u87 87) u120 120),Z3874⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6863,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u72 Z2088 72),Z3052,(R (R (R Z5019 u12 12) u32 32) u96 96)⟩,⟨⟨(R Z1302 u93 93),Z7194,(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u109 Z2320 109),Z3252,(R (R Z5665 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z6168,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7488,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2654,Z3674⟩,⟨⟨Z488,Z6620,Z488,Z488⟩,⟨Z1939,(R Z7735 u92 92),Z1939,Z1939⟩,(R Z2866 u24 24),(R (R (R Z4214 u15 15) u32 32) u96 96)⟩,⟨⟨Z960,Z6953,Z960,Z960⟩,Z2202,Z3092,(R (R (R Z5271 u15 15) u32 32) u96 96)⟩,⟨⟨Z1322,(R Z7251 u92 92),Z1322,Z1322⟩,(R u49 Z2490 49),Z3291,(R (R Z5754 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5783 u32 32) u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1383,Z7405,Z1383,Z1383⟩,(R u113 Z2520 113),Z3390⟩,⟨⟨(R u14 Z265 14),Z6338,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1784,Z7540,Z1784,Z1784⟩,(R u113 Z2726 113),Z3760⟩,⟨⟨(R u107 Z556 107),Z6782,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2006,Z7781,Z2006,Z2006⟩,Z2983,(R (R Z4566 u32 32) u96 96)⟩,⟨⟨(R Z1067 u22 22),Z7030,(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u107 Z2235 107),Z3173,(R (R (R Z5381 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5978,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1439 u12 12) u32 32),Z7442,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,(R u113 Z2554 113),Z3519⟩,⟨⟨(R u72 Z333 72),Z6430,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1856,Z7600,Z1856,Z1856⟩,Z2787,Z3829⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z6837,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u48 Z2051 48),Z7822,(R u48 Z2051 48),(R u48 Z2051 48)⟩,(R u43 Z3005 43),(R (R Z4944 u12 12) u84 84)⟩,⟨⟨Z1161,(R Z7135 u92 92),Z1161,Z1161⟩,(R u107 Z2276 107),Z3208,(R (R (R Z5550 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1585,Z7462,Z1585,Z1585⟩,(R u113 Z2616 113),Z3598⟩,⟨⟨Z429,(R Z6562 u92 92),Z429,Z429⟩,⟨Z1885,Z7702,Z1885,Z1885⟩,Z2842,Z3878⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6877,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 (R u43 Z2115 43) 45),Z3067,(R (R (R (R Z5198 u15 15) u32 32) u84 84) u96 96)⟩,⟨⟨Z1307,Z7201,Z1307,Z1307⟩,(R u109 Z2325 109),Z3262,(R (R Z5670 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z6198,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1742,Z7513,Z1742,Z1742⟩,(R (R Z2676 u84 84) u120 120),Z3707⟩,⟨⟨Z500,Z6630,Z500,Z500⟩,⟨Z1955,(R Z7739 u92 92),Z1955,Z1955⟩,(R u113 Z2934 113),(R (R Z4300 u84 84) u120 120)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6991,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u43 Z2210 43),(R Z3101 u92 92),(R (R (R Z5276 u15 15) u32 32) u96 96)⟩,⟨⟨Z1330,(R Z7255 u92 92),Z1330,Z1330⟩,(R u49 Z2496 49),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z5759 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5787 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1407 u92 92),(R Z7413 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2524 49),Z3488⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z6350,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨(R u43 Z1802 43),Z7552,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2745,Z3765⟩,⟨⟨Z606,Z6787,Z606,Z606⟩,⟨Z2028,Z7786,Z2028,Z2028⟩,Z2987,(R (R Z4577 u32 32) u96 96)⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),Z7052,(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,(R u107 Z2239 107),(R Z3184 u46 46),(R Z5402 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6006,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1489,(R Z7447 u92 92),Z1489,Z1489⟩,(R u49 Z2576 49),Z3553⟩,⟨⟨(R u72 Z383 72),Z6446,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1864,Z7606,Z1864,Z1864⟩,Z2795,Z3854⟩,⟨⟨Z767,(R Z6844 u92 92),Z767,Z767⟩,⟨(R u48 Z2057 48),Z7839,(R u48 Z2057 48),(R u48 Z2057 48)⟩,(R u107 Z3031 107),(R (R (R Z4992 u12 12) u32 32) u96 96)⟩,⟨⟨Z1254,Z7142,Z1254,Z1254⟩,(R u45 Z2309 45),(R Z3232 u47 47),(R (R Z5611 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,Z6078,Z139,Z139⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z7473,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,Z2645,Z3639⟩,⟨⟨(R u65 Z446 65),Z6574,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u45 Z1892 45),Z7711,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2848,Z3882⟩,⟨⟨(R Z906 u22 22),Z6910,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u109 (R u107 Z2141 107) 109),Z3074,(R (R Z5205 u15 15) u84 84)⟩,⟨⟨Z1311,(R Z7217 u92 92),Z1311,Z1311⟩,(R u109 Z2360 109),(R u48 Z3267 48),(R (R (R Z5709 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6218,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1756,(R Z7522 u92 92),Z1756,Z1756⟩,(R (R Z2680 u84 84) u120 120),Z3713⟩,⟨⟨(R Z507 u78 78),Z6662,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1964 u46 46),(R Z7746 u92 92),(R Z1964 u46 46),(R Z1964 u46 46)⟩,Z2950,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z992,(R Z6997 u92 92),Z992,Z992⟩,(R u43 Z2222 43),Z3105,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96)⟩,⟨⟨Z1343,Z7261,Z1343,Z1343⟩,(R u113 Z2508 113),Z3325,(R (R (R Z5764 u32 32) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5770 u32 32) u96 96) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1357 u92 92),Z7286,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2513 113),Z3357⟩,⟨⟨(R u65 Z232 65),Z6308,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1774,Z7531,Z1774,Z1774⟩,(R u113 Z2708 113),Z3733⟩,⟨⟨(R u43 Z532 43),Z6722,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1988,(R Z7762 u92 92),Z1988,Z1988⟩,Z2968,(R (R (R Z4516 u32 32) u93 93) u96 96)⟩,⟨⟨Z1003,Z7004,Z1003,Z1003⟩,(R u107 Z2227 107),(R u45 Z3125 45),(R (R (R Z5373 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5819 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1412,Z7435,Z1412,Z1412⟩,(R u49 Z2531 49),Z3496⟩,⟨⟨Z319,Z6406,Z319,Z319⟩,⟨(R u107 Z1828 107),Z7579,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2758 u22 22),Z3811⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6798,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z2043,Z7791,Z2043,Z2043⟩,Z2993,(R (R Z4586 u32 32) u96 96)⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),Z7086,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,(R u43 Z2245 43),Z3197,(R (R (R (R Z5532 u32 32) u87 87) u93 93) u96 96)⟩⟩,⟨⟨⟨Z88,Z6022,Z88,Z88⟩,⟨(R u14 Z1529 14),Z7454,(R u14 Z1529 14),(R u14 Z1529 14)⟩,(R u49 Z2591 49),Z3582⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z6504,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1875,Z7631,Z1875,Z1875⟩,Z2827,Z3866⟩,⟨⟨Z776,Z6852,Z776,Z776⟩,Z2076,(R u107 Z3042 107),(R (R (R Z5015 u12 12) u32 32) u96 96)⟩,⟨⟨Z1283,Z7169,Z1283,Z1283⟩,(R u109 Z2315 109),Z3241,Z5630⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6100,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1624 u87 87) u93 93),Z7482,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2651,Z3668⟩,⟨⟨(R u14 Z476 14),Z6600,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u109 Z1930 109),Z7730,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2861,(R (R (R Z4083 u12 12) u32 32) u96 96)⟩,⟨⟨Z941,Z6944,Z941,Z941⟩,(R Z2178 u46 46),Z3080,(R (R (R Z5268 u15 15) u32 32) u96 96)⟩,⟨⟨Z1318,Z7247,Z1318,Z1318⟩,(R u109 (R u107 Z2421 107) 109),(R u48 Z3276 48),(R (R (R Z5715 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5776 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1365,(R Z7401 u92 92),Z1365,Z1365⟩,(R u113 Z2517 113),Z3378⟩,⟨⟨Z244,Z6320,Z244,Z244⟩,⟨Z1780,Z7535,Z1780,Z1780⟩,(R u113 Z2719 113),Z3756⟩,⟨⟨(R u107 Z548 107),Z6755,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1994,Z7776,Z1994,Z1994⟩,Z2976,(R (R Z4560 u32 32) u96 96)⟩,⟨⟨Z1056,Z7022,Z1056,Z1056⟩,(R u107 Z2232 107),(R u109 Z3143 109),(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5954,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1428,Z7439,Z1428,Z1428⟩,(R u113 Z2551 113),Z3505⟩,⟨⟨(R u72 Z328 72),Z6420,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1849,(R Z7595 u92 92),Z1849,Z1849⟩,(R u86 Z2778 86),Z3823⟩,⟨⟨(R u109 Z659 109),Z6809,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2048,Z7804,Z2048,Z2048⟩,Z2997,(R (R Z4939 u12 12) u84 84)⟩,⟨⟨(R u86 Z1146 86),Z7119,(R u86 Z1146 86),(R u86 Z1146 86)⟩,(R u107 Z2270 107),Z3205,(R (R (R (R Z5547 u32 32) u87 87) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6050,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),Z7458,(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,(R u113 Z2605 113),Z3593⟩,⟨⟨(R u1 Z414 1),(R Z6538 u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1880,(R Z7695 u92 92),Z1880,Z1880⟩,(R (R Z2837 u87 87) u120 120),Z3875⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6869,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z2096 u112 112) u120 120),Z3056,(R (R (R Z5020 u12 12) u32 32) u96 96)⟩,⟨⟨Z1304,Z7195,Z1304,Z1304⟩,(R u109 Z2322 109),Z3255,(R (R Z5666 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z6174,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7492,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2662,Z3675⟩,⟨⟨Z489,Z6624,Z489,Z489⟩,⟨Z1943,(R Z7736 u92 92),Z1943,Z1943⟩,(R u49 Z2902 49),(R (R (R Z4216 u15 15) u32 32) u96 96)⟩,⟨⟨Z982,Z6958,Z982,Z982⟩,Z2203,Z3095,(R (R (R (R Z5273 u15 15) u32 32) u96 96) u120 120)⟩,⟨⟨Z1323,(R Z7252 u92 92),Z1323,Z1323⟩,(R u49 Z2491 49),(R (R Z3311 u112 112) u120 120),(R (R Z5755 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5784 u32 32) u96 96) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1397,Z7406,Z1397,Z1397⟩,(R u113 Z2521 113),Z3401⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z6342,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u43 Z1789 43),Z7544,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2731,Z3761⟩,⟨⟨(R u107 Z557 107),(R Z6783 u92 92),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z2017 u47 47),Z7782,(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2984,(R (R Z4568 u32 32) u96 96)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z7033,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u107 Z2236 107),Z3176,(R (R Z5386 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5994,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1471,Z7443,Z1471,Z1471⟩,(R u113 Z2556 113),Z3521⟩,⟨⟨(R u72 Z335 72),Z6434,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1858,Z7601,Z1858,Z1858⟩,Z2790,Z3830⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z6839 u92 92),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z2052,Z7829,Z2052,Z2052⟩,(R u43 Z3009 43),(R (R Z4949 u12 12) u84 84)⟩,⟨⟨Z1162,Z7139,Z1162,Z1162⟩,(R u107 Z2277 107),Z3209,(R (R Z5588 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6070,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1587,Z7465,Z1587,Z1587⟩,(R u113 Z2617 113),Z3613⟩,⟨⟨(R u65 Z434 65),(R Z6564 u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1887,Z7703,Z1887,Z1887⟩,Z2843,Z3879⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6902,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 (R u107 Z2129 107) 109),Z3068,(R (R Z5199 u15 15) u84 84)⟩,⟨⟨Z1308,Z7204,Z1308,Z1308⟩,(R u109 Z2326 109),Z3263,(R (R Z5671 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6204,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1743,Z7514,Z1743,Z1743⟩,(R (R Z2677 u84 84) u120 120),Z3708⟩,⟨⟨Z501,Z6638,Z501,Z501⟩,⟨Z1956,(R Z7740 u92 92),Z1956,Z1956⟩,(R u113 Z2937 113),(R (R (R Z4382 u32 32) u87 87) u96 96)⟩,⟨⟨(R Z986 u84 84),(R Z6992 u92 92),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u43 Z2212 43),(R Z3102 u92 92),(R (R Z5281 u15 15) u120 120)⟩,⟨⟨Z1339,(R Z7256 u92 92),Z1339,Z1339⟩,(R u49 Z2505 49),Z3317,(R (R Z5760 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5788 u32 32) u96 96),Z35,Z35⟩,⟨(R Z1408 u92 92),Z7414,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2526 49),Z3489⟩,⟨⟨(R u72 Z286 72),Z6369,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u107 Z1815 107),Z7556,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2746,Z3773⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6788,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z2032,Z7787,Z2032,Z2032⟩,Z2988,(R (R Z4578 u32 32) u96 96)⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),Z7071,(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,(R u107 Z2240 107),Z3188,(R (R Z5404 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1490,(R Z7448 u92 92),Z1490,Z1490⟩,(R u49 Z2578 49),Z3569⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z6493 u92 92),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1866,Z7617,Z1866,Z1866⟩,Z2796,Z3859⟩,⟨⟨(R Z772 u80 80),(R Z6847 u92 92),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u48 Z2060 48),Z7845,(R u48 Z2060 48),(R u48 Z2060 48)⟩,(R u107 Z3033 107),(R (R (R (R Z5002 u12 12) u32 32) u93 93) u96 96)⟩,⟨⟨Z1255,Z7144,Z1255,Z1255⟩,(R u45 Z2311 45),(R Z3234 u47 47),(R (R (R Z5613 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z141,Z6082,Z141,Z141⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z7474,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,Z2646,Z3641⟩,⟨⟨(R u65 Z449 65),Z6578,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1913,Z7713,Z1913,Z1913⟩,Z2851,Z3884⟩,⟨⟨Z907,Z6912,Z907,Z907⟩,Z2169,Z3075,(R (R (R (R Z5225 u15 15) u32 32) u87 87) u96 96)⟩,⟨⟨Z1312,Z7226,Z1312,Z1312⟩,(R u109 Z2361 109),Z3269,(R (R (R Z5710 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6222,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1768,(R Z7523 u92 92),Z1768,Z1768⟩,(R u49 Z2682 49),Z3715⟩,⟨⟨(R Z508 u78 78),Z6670,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1965 u46 46),(R Z7747 u92 92),(R Z1965 u46 46),(R Z1965 u46 46)⟩,Z2958,(R (R Z4432 u32 32) u96 96)⟩,⟨⟨Z993,(R Z6999 u92 92),Z993,Z993⟩,(R u43 Z2223 43),(R u45 Z3108 45),(R (R Z5339 u84 84) u87 87)⟩,⟨⟨Z1351,Z7264,Z1351,Z1351⟩,(R u113 Z2509 113),Z3328,(R (R Z5765 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18858 ok18858)
