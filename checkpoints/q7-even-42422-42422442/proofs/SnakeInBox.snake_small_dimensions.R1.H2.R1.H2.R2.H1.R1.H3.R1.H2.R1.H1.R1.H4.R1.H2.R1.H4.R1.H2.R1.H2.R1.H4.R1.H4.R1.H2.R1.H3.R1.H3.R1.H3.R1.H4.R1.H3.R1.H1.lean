import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s35945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783987) (lf 7010555471708161441828) (lf 57349)) (node (lf 86441664369572064459407374) (lf 107212047908880) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33538661720085) (lf 927825091357048856) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 113257751363648) (lf 974937) (lf 974937))) (node (node (lf 40133852274697) (lf 1153061708850118846) (lf 8560172049193664806954) (lf 40133852274697)) (node (lf 1384489) (lf 927848737836482614) (lf 1384489) (lf 1384489)) (node (lf 1126002723126591642) (lf 918821190502973470) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 738665109706276872) (lf 778319) (lf 778319))) (node (node (lf 25840603766799) (lf 3457325) (lf 882809985938522174) (lf 25840603766799)) (node (lf 33538393350181) (lf 6862900443329807499280) (lf 33538393350181) (lf 33538393350181)) (node (lf 8657575997) (lf 7527055302971760164908) (lf 8657575997) (lf 8657575997)) (node (lf 15638257863) (lf 6493920523659648335884) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (node (lf 131404458746027) (lf 9298086833846011674640) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114947140) (lf 9297996781644673400884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 9445777877827245113356) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1138823) (lf 8523833451) (lf 1098968476816998436) (lf 1138823)) (node (lf 532497) (lf 954852741401444376) (lf 532497) (lf 532497)) (node (lf 1499191) (lf 9371873814539030609944) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 954875279242330188) (lf 1630359) (lf 1630359))) (node (node (lf 110510650499205) (lf 3285391) (lf 1153018270220517424) (lf 110510650499205)) (node (lf 128104447402149) (lf 113262784528448) (lf 128104447402149) (lf 128104447402149)) (node (lf 68723570810925) (lf 9298113863140357341214) (lf 68723570810925) (lf 68723570810925)) (node (lf 942187) (lf 7231889363602151653384) (lf 942187) (lf 942187))) (node (node (lf 113811198713999) (lf 3506485) (lf 113811198713999) (lf 113811198713999)) (node (lf 130303739125901) (lf 9371702673355143708688) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412634141899923931268) (lf 954857684640202796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 747674507984289804) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190661) (lf 3309923) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416605737) (lf 711652312061558808) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472097415308) (lf 9371864822732938641460) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248886961) (lf 855761998687207438) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 4630618117) (lf 68727329366077) (lf 8560081975002093977638) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 954870333990141982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16577388711) (lf 7822194193255813709854) (lf 16577388711) (lf 16577388711)) (node (lf 778333) (lf 116007604191240) (lf 778333) (lf 778333))) (node (node (lf 2885787659) (lf 3326223) (lf 9003083061446384140336) (lf 2885787659)) (node (lf 8560081976655523119240) (lf 954875284275494988) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216705591) (lf 783718702192640040) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 1044909887320457224) (lf 1990851) (lf 1990851))) (node (node (lf 1140973581) (lf 3408193) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994343) (lf 810727102059282448) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535120437257) (lf 6862999539014284247086) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 7231916387398939181068) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546503) (lf 3482023) (lf 10671546503) (lf 10671546503)) (node (lf 797232803100295312) (lf 7822194189957278826520) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071970524325265550) (lf 1144014369366474806) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727597867123) (lf 792714902304587796) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 2617319431) (lf 1153060609204256988) (lf 8560081977201117233194) (lf 2617319431)) (node (lf 1368103) (lf 918828892922937388) (lf 1368103) (lf 1368103)) (node (lf 34638710399019) (lf 7822230222052832739358) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 5239505895649074839560) (lf 1663131) (lf 1663131))) (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 1044942872669356092) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 1144052854756982908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551833775) (lf 1134999473396121640) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638241477) (lf 8707908112678497615880) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435957257) (lf 3391821) (lf 5435957257) (lf 5435957257)) (node (lf 91276186993368266130636814) (lf 918813493921579024) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296258696) (lf 1135002771931004974) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980484301) (lf 855760900383555596) (lf 16980484301) (lf 16980484301))) (node (node (lf 3959676955) (lf 3391869) (lf 3959676955) (lf 3959676955)) (node (lf 102816619585683) (lf 7379517368183718068248) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632900) (lf 9298113878533520130106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 6494001601647080685604) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 90119) (lf 16577781943) (lf 9002803831672416895012) (lf 90119)) (node (lf 87421510402190) (lf 1135014318145765392) (lf 87421510402190) (lf 87421510402190)) (node (lf 11363716799950764785684) (lf 1143997876692058136) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 974919) (lf 1135023662652096576) (lf 974919) (lf 974919))) (node (node (lf 79791760605864921497911300) (lf 70927023841345) (lf 8707908131370195288106) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 107214866481210) (lf 26940786663433) (lf 26940786663433)) (node (lf 68723839311931) (lf 1134993975837982750) (lf 68723839311931) (lf 68723839311931)) (node (lf 17181671640) (lf 8707601867903835865096) (lf 17181671640) (lf 17181671640))) (node (node (lf 81604190059559036492267526) (lf 3211569) (lf 1098982770468323390) (lf 81604190059559036492267526)) (node (lf 59927477755949) (lf 711647914015047696) (lf 59927477755949) (lf 59927477755949)) (node (lf 1630403) (lf 9297942734051098345516) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 6125057699778824273932) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 1134986279257047056) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 927840484519837748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143362735) (lf 9445831921022773657612) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 1335435) (lf 16980599019) (lf 882795692287361060) (lf 1335435)) (node (lf 352291) (lf 107212585238552) (lf 352291) (lf 352291)) (node (lf 11437260579116744491030) (lf 1134990677303558168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385289) (lf 1144026463994839116) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001391241) (lf 3547567) (lf 8707718983484380266544) (lf 92919001391241)) (node (lf 15637749927) (lf 116561319460928) (lf 15637749927) (lf 15637749927)) (node (lf 1564735) (lf 9372080983420424912926) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 792708305234821128) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3424567) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739076749) (lf 7527046280379342618640) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302198343) (lf 7527172396562072010796) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 9445480640251838119948) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 3309929) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11215841098488869093392) (lf 756688304577249304) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100948774286038799349235726) (lf 9371900851529957670964) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753462198448) (lf 1062927584633257998) (lf 140753462198448) (lf 140753462198448)))) (node (node (node (lf 9463472261) (lf 114852675792889672121417788) (lf 1044926379994873894) (lf 9463472261)) (node (lf 95119098552453) (lf 1134996726899245086) (lf 95119098552453) (lf 95119098552453)) (node (lf 9076653868811560468630) (lf 6641611579735509680158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 116007872626700) (lf 680011) (lf 680011))) (node (node (lf 11476770955) (lf 3408153) (lf 1071954575231516722) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 954876383787122766) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 34638307647519) (lf 810740299956912168) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315726437) (lf 1152996279987961864) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854089) (lf 3547567) (lf 26939175854089) (lf 26939175854089)) (node (lf 61027123601455) (lf 9371756716550672252944) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135164195684672269221896) (lf 9297969756748374245422) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792429645) (lf 8781442889593360089100) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13745439023113) (lf 3309941) (lf 13745439023113) (lf 13745439023113)) (node (lf 63225878454323) (lf 6715398552731947221016) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535388905489) (lf 1144014369366933558) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867093) (lf 9002812830075578630164) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10134560903) (lf 115457138711704186634616894) (lf 801734196187250730) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 837765192699297838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 94905178124558541550600218) (lf 6863008537417445982238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 630578718649188360) (lf 6241820749) (lf 6241820749))) (node (node (lf 95117487743109) (lf 3211559) (lf 127550328799292) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 6346364587667236257808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1144019321196298414) (lf 900812292504485928) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15906676901) (lf 9003074032256896827400) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015053) (lf 3359055) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524510351) (lf 1134986279256588304) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893214411) (lf 7822338317239982850094) (lf 13893214411) (lf 13893214411)) (node (lf 9298226494919463764140) (lf 882782498147827724) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12550627475) (lf 3539325) (lf 12550627475) (lf 12550627475)) (node (lf 6863008549520194945170) (lf 819738703118647320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726246480931749908) (lf 918844280247222336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041812513980628) (lf 8707610890496253411364) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 548875) (lf 13872528070710259515496) (lf 9002812838871671652388) (lf 548875)) (node (lf 855771350710796430) (lf 878296495538143256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16443154611) (lf 9371846792941266337816) (lf 16443154611) (lf 16443154611)) (node (lf 1777875) (lf 1144052852273938496) (lf 1777875) (lf 1777875))) (node (node (lf 84122371432583) (lf 17249067261) (lf 9445831937515448074282) (lf 84122371432583)) (node (lf 57727649128485) (lf 107214866939962) (lf 57727649128485) (lf 57727649128485)) (node (lf 68723570860077) (lf 9371846796239801221150) (lf 68723570860077) (lf 68723570860077)) (node (lf 2097368) (lf 747672308961034248) (lf 2097368) (lf 2097368))) (node (node (lf 87420906365067) (lf 3326257) (lf 8707908145663846449220) (lf 87420906365067)) (node (lf 59926403915789) (lf 6420223621556246741008) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 9297969755648862617644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 7010501415318493364236) (lf 1908841) (lf 1908841))) (node (node (lf 3556974613) (lf 3473755) (lf 3556974613) (lf 3556974613)) (node (lf 8781505959783715651726) (lf 6420178589958019465240) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 1144013269854847028) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936173) (lf 8707601871202370748430) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 7158066364012550996100) (lf 17114816699) (lf 8707908128071660404772) (lf 7158066364012550996100)) (node (lf 1400995) (lf 878297595452440606) (lf 1400995) (lf 1400995)) (node (lf 12819292339) (lf 6862945487022662680606) (lf 12819292339) (lf 12819292339)) (node (lf 5973286937) (lf 9371900865823608832078) (lf 5973286937) (lf 5973286937))) (node (node (lf 6198790635083801870468) (lf 3293449) (lf 8707746005082144538672) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 138551552344128) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823350956091) (lf 774711499179786280) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876131) (lf 8707655911099364409352) (lf 1876131) (lf 1876131))) (node (node (lf 6420178585566483398790) (lf 3522875) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062946280693907596) (lf 6641611572038928285712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15503843527) (lf 9371846803936382615596) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 7231889365801174908940) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 3260781) (lf 3691192343) (lf 3691192343)) (node (lf 97318524526737) (lf 9371702677753190219800) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405532717255) (lf 837769590544482358) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 9445831922122285285390) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10000375941) (lf 141304224719085) (lf 8560172046994641551398) (lf 10000375941)) (node (lf 99517413499013) (lf 1144001175226966046) (lf 99517413499013) (lf 99517413499013)) (node (lf 12148088985) (lf 7822203200455068467230) (lf 12148088985) (lf 12148088985)) (node (lf 1810643) (lf 116010288382000) (lf 1810643) (lf 1810643))) (node (node (lf 13624270987) (lf 3490077) (lf 9445831941913494585394) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 116559172272212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 96111964126363120197550110) (lf 837761893963087912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7852630117) (lf 882780299124572168) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398543) (lf 3260741) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049810471) (lf 9297978747454954586128) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 837765192497971246) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016824868412175078228012) (lf 855760899175579660) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893321) (lf 3424633) (lf 10268893321) (lf 10268893321)) (node (lf 92487031301390908245950482) (lf 783709906099617816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513254010118275088) (lf 927843783054721082) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 68727329300565) (lf 1044916484390223892) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11208351879) (lf 141304358985967) (lf 93463857561642) (lf 11208351879)) (node (lf 127005338443943) (lf 954870335063883822) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015911211163) (lf 9297978755151535980574) (lf 105015911211163) (lf 105015911211163)) (node (lf 761933) (lf 6493893499862860808200) (lf 761933) (lf 761933))) (node (node (lf 774698310208405636) (lf 3326247) (lf 140746078945340) (lf 774698310208405636)) (node (lf 26941055131661) (lf 6862873421732043227152) (lf 26941055131661) (lf 26941055131661)) (node (lf 35738356260913) (lf 9371864816135868874792) (lf 35738356260913) (lf 35738356260913)) (node (lf 9003074085041038983332) (lf 6272532573176966791180) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724123619464) (lf 3211601) (lf 79724123619464) (lf 79724123619464)) (node (lf 131403519221927) (lf 900799098364952592) (lf 131403519221927) (lf 131403519221927)) (node (lf 8634004080183119200394) (lf 954858786567913518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503516619794991923246) (lf 1044912086343876620) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 4093861909) (lf 3441023) (lf 4093861909) (lf 4093861909)) (node (lf 8929061901273685835922) (lf 7379535382582227583000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 1135017065582231616) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 765702100633337892) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1138821) (lf 13872528070710125199448) (lf 90165322678308) (lf 1138821)) (node (lf 4362330137) (lf 83567380529176) (lf 4362330137) (lf 4362330137)) (node (lf 16443154597) (lf 9371864807339775852568) (lf 16443154597) (lf 16443154597)) (node (lf 1728711) (lf 9371900862525073948744) (lf 1728711) (lf 1728711))) (node (node (lf 110511187370119) (lf 3195139) (lf 1044931877553012784) (lf 110511187370119)) (node (lf 10920940892388331913224) (lf 1144021520219095098) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 4362575917) (lf 9371864810638310735902) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 8781397851398063046664) (lf 827459) (lf 827459))) (node (node (lf 96216999387271) (lf 3277107) (lf 1153051255569743952) (lf 96216999387271)) (node (lf 97318390292621) (lf 7600815242275805528080) (lf 97318390292621) (lf 97318390292621)) (node (lf 125908377215173) (lf 9371783753541599313964) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004648) (lf 8707601870102859120652) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5704687637) (lf 3162467) (lf 5704687637) (lf 5704687637)) (node (lf 26941189365777) (lf 711652308303462424) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097464516) (lf 9371846808334429126708) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248936113) (lf 8707628892800135020558) (lf 17248936113) (lf 17248936113)))) (node (node (node (lf 2483101701) (lf 68727732019261) (lf 9445831934216913190948) (lf 2483101701)) (node (lf 55528894308389) (lf 89620801388574) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819292327) (lf 9297915704756752678942) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 1144030862041350228) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793767399558) (lf 3162383) (lf 1062946276331094064) (lf 7379454317793767399558)) (node (lf 11879653513) (lf 109964249989192) (lf 11879653513) (lf 11879653513)) (node (lf 35738356146207) (lf 9297933724652820332584) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892515) (lf 8560090965708674318344) (lf 1892515) (lf 1892515))) (node (node (lf 7600842271574581174406) (lf 3326269) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189349415) (lf 7600842263873569800208) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 9371900847131911159852) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846282987) (lf 8781415867995595816972) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3260783) (lf 10268893319) (lf 10268893319)) (node (lf 11879702673) (lf 774702703086764056) (lf 11879702673) (lf 11879702673)) (node (lf 130855776895174) (lf 927841584031465526) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577880243) (lf 9002749779680795328532) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221666949) (lf 1153060609606975724) (lf 792726996932493354) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 954855490918711336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12215189656) (lf 6862999530218191224862) (lf 12215189656) (lf 12215189656)) (node (lf 1728715) (lf 129756532932668) (lf 1728715) (lf 1728715))) (node (node (lf 3020038157) (lf 3277089) (lf 1062953972912341052) (lf 3020038157)) (node (lf 102815948431499) (lf 1144030866671910996) (lf 102815948431499) (lf 102815948431499)) (node (lf 105015911243935) (lf 918826688061112360) (lf 105015911243935) (lf 105015911243935)) (node (lf 7852564517) (lf 1062924286098538504) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288473613) (lf 3408201) (lf 3288473613) (lf 3288473613)) (node (lf 34637770711055) (lf 837748703581650960) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044953874296258756) (lf 918829986595995694) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726061) (lf 1062926485121630220) (lf 15906726061) (lf 15906726061))) (node (node (lf 972861642219094152) (lf 3539321) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 133602945179827) (lf 7822230218754297856024) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990867) (lf 1144016568389730362) (lf 1990867) (lf 1990867)) (node (lf 112434676557187076642734132) (lf 882786896194338836) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 7305658333200028598407) (lf 140204578824383) (lf 1098971775351881770) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 98966985769012) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 855786745484361882) (lf 837756400163045406) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2072797) (lf 666607517010395144) (lf 2072797) (lf 2072797))) (node (node (lf 918828891447050372) (lf 3244331) (lf 1071986461069115452) (lf 918828891447050372)) (node (lf 59926403964965) (lf 9297843639466133225488) (lf 59926403964965) (lf 59926403964965)) (node (lf 70922862583857) (lf 1144006672785539112) (lf 70922862583857) (lf 70922862583857)) (node (lf 7449927719) (lf 8559928838321111941132) (lf 7449927719) (lf 7449927719))) (node (node (lf 96766755176584) (lf 3391829) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015105904807) (lf 918813496874467344) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928820162629) (lf 819754092523339828) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 1152998479011381260) (lf 17114718439) (lf 17114718439))) (node (node (lf 4093812749) (lf 734170311808974864) (lf 4093812749) (lf 4093812749)) (node (lf 64325524299827) (lf 9297996766251510611992) (lf 64325524299827) (lf 64325524299827)) (node (lf 9002984002601856041108) (lf 112158239719488) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 8707628904894762926116) (lf 8523817079) (lf 8523817079)))))) (node (node (node (node (node (lf 90117) (lf 16577880247) (lf 792723699739787300) (lf 90117)) (node (lf 87421577519247) (lf 918841536031588368) (lf 87421577519247) (lf 87421577519247)) (node (lf 64325524299813) (lf 954846689523925016) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 1135020364117164096) (lf 729111) (lf 729111))) (node (node (lf 40134926016521) (lf 1148555360443678910) (lf 9445615764733333897258) (lf 40134926016521)) (node (lf 26940786663461) (lf 1135014320695902262) (lf 26940786663461) (lf 26940786663461)) (node (lf 9224227823600260169882) (lf 927828389891932190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040479) (lf 7231862342004387381256) (lf 1040479) (lf 1040479))) (node (node (lf 43432789811215) (lf 3359023) (lf 8560172060188781084734) (lf 43432789811215)) (node (lf 26941055082509) (lf 711647910256951312) (lf 26941055082509) (lf 26941055082509)) (node (lf 11806492703664705601584) (lf 7600842279266732589100) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638257831) (lf 666609714691473420) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (node (lf 131403384971407) (lf 954842293893496848) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 9371783757939645825076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040714415) (lf 8781713105571002810380) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1204359) (lf 8523833403) (lf 1153011673150750756) (lf 1204359)) (node (lf 1297071879068254224) (lf 954870333587488792) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 34638307680295) (lf 954846691940007960) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 9298113888429124780108) (lf 2023575) (lf 2023575))) (node (node (lf 92919001325701) (lf 3293443) (lf 7231979457584931782704) (lf 92919001325701)) (node (lf 11879653543) (lf 116553870213155) (lf 11879653543) (lf 11879653543)) (node (lf 8389107765) (lf 9371900839435329765406) (lf 8389107765) (lf 8389107765)) (node (lf 876611) (lf 765686708812726280) (lf 876611) (lf 876611))) (node (node (lf 96217938911371) (lf 3522869) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390243469) (lf 6420241635954756255760) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 94566053576748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 7231871351402665394188) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235077) (lf 3342691) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737416572945) (lf 9297870665461944008728) (lf 35737416572945) (lf 35737416572945)) (node (lf 1695823) (lf 927840487338524724) (lf 1695823) (lf 1695823)) (node (lf 140753462198504) (lf 882783596854083598) (lf 140753462198504) (lf 140753462198504)))) (node (node (node (lf 2483200005) (lf 114852675792889672658419804) (lf 9445525690541763067942) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 89620801847326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015642841255) (lf 774706005379743774) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 74773166686216) (lf 761931) (lf 761931))) (node (node (lf 2885804043) (lf 3277077) (lf 9445831940813982957616) (lf 2885804043)) (node (lf 1400875) (lf 112163273244748) (lf 1400875) (lf 1400875)) (node (lf 34638576082975) (lf 9297942731852075089960) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990819) (lf 1062924286098374664) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854093) (lf 3440961) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189316623) (lf 7822230214356251344912) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 810743594733699118) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 792710505600253964) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282224791) (lf 3178869) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 774702706844860440) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 9371864823832450269238) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528306159701) (lf 8707655917696434176020) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 2617368583) (lf 2089087) (lf 8707655929791062081578) (lf 2617368583)) (node (lf 30239724216359) (lf 1135001675037114412) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064487979) (lf 810734802398773278) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 6051162634893771505672) (lf 2056347) (lf 2056347))) (node (node (lf 95117487743115) (lf 3309861) (lf 1062957271447273532) (lf 95117487743115)) (node (lf 8633913991695816810658) (lf 1144052856904466556) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551833759) (lf 1144006672785080360) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241445) (lf 8781695088973470040072) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3440973) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943850287122137102) (lf 927820693310537744) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044953874296242312) (lf 1144009971319963694) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980484269) (lf 8560145011103226118156) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671579283) (lf 3416479) (lf 10671579283) (lf 10671579283)) (node (lf 133603213631667) (lf 7527091320773662916632) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762089264516544363790356) (lf 9371900854828492554298) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 747687702123823140) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 155655) (lf 1144050111280365750) (lf 9445525689442251440164) (lf 155655)) (node (lf 104464276209814) (lf 1144021517400522768) (lf 104464276209814) (lf 104464276209814)) (node (lf 11363716799950764670996) (lf 7822320290746845429784) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 581655) (lf 1144030862041055296) (lf 581655) (lf 581655))) (node (node (lf 79791760605869319544422404) (lf 70927023808577) (lf 8781713122063677227050) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 918841538850160698) (lf 57727649128487) (lf 57727649128487)) (node (lf 4094124085) (lf 1144001175226941470) (lf 4094124085) (lf 4094124085)) (node (lf 1802456) (lf 8781388844198808289288) (lf 1802456) (lf 1802456))) (node (node (lf 81605370723237347941498886) (lf 3244337) (lf 9003083069142965534782) (lf 81605370723237347941498886)) (node (lf 59926672416781) (lf 9297870661063897497616) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663171) (lf 9371729710346070769708) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 6272631652368769122316) (lf 16577781927) (lf 16577781927))) (node (node (lf 46730922074131) (lf 3359067) (lf 46730922074131) (lf 46730922074131)) (node (lf 131404458745999) (lf 1143993478646005776) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871749) (lf 954862082686713908) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773255855) (lf 666610814203101198) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1597579) (lf 16980598971) (lf 8560172045895129923620) (lf 1597579)) (node (lf 417827) (lf 1134996726496591896) (lf 417827) (lf 417827)) (node (lf 11437512784544503578662) (lf 1143997876692516888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901717) (lf 9372081008709192351820) (lf 8120901717) (lf 8120901717))) (node (node (lf 110511187435657) (lf 3178761) (lf 9002866888664269963312) (lf 110511187435657)) (node (lf 128104447402121) (lf 10939727936) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356244535) (lf 6420241649148895789096) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 7231916385199915925512) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955783) (lf 3359035) (lf 113810124955783) (lf 113810124955783)) (node (lf 792728653582860428) (lf 774698308798349328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893181639) (lf 7822320301741961707564) (lf 13893181639) (lf 13893181639)) (node (lf 7449976939) (lf 6494019602851450667020) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813074) (lf 3342697) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11215908654132681342992) (lf 7822176175558769311768) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100949364644900102929465358) (lf 1135006070466347060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753462165680) (lf 1071934784022216718) (lf 140753462165680) (lf 140753462165680)))) (node (node (node (lf 10000343173) (lf 114852565098911132447113276) (lf 1062940778772791334) (lf 10000343173)) (node (lf 125905692598437) (lf 1134993975838007326) (lf 125905692598437) (lf 125905692598437)) (node (lf 12282405033) (lf 6715398556030482104350) (lf 12282405033) (lf 12282405033)) (node (lf 614427) (lf 1062965519932293132) (lf 614427) (lf 614427))) (node (node (lf 13624254603) (lf 3424537) (lf 1098976173398392882) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 113262784872526) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 69823216672815) (lf 9297969753449839362088) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852597349) (lf 7231979435594699227144) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3178821) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026184060943) (lf 819734301314039824) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877768) (lf 819750793988456494) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 9002803818478277361676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1677893641) (lf 3252619) (lf 1677893641) (lf 1677893641)) (node (lf 63225878470707) (lf 6862972505321892069400) (lf 63225878470707) (lf 63225878470707)) (node (lf 1513254010252525640) (lf 9372080996614564446262) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 68727597867061) (lf 9445534687845413175316) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11208302727) (lf 115457138711704186097745982) (lf 8707664936990316838954) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 95668450885678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911276715) (lf 819741997895434270) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 7231754255613330292744) (lf 8389369941) (lf 8389369941))) (node (node (lf 112709673787525) (lf 3227943) (lf 129749620490300) (lf 112709673787525)) (node (lf 1417261) (lf 6420151563962208682000) (lf 1417261) (lf 1417261)) (node (lf 1144019321196298398) (lf 9371846801737359360040) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443547845) (lf 9445795890026731372552) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015049) (lf 3408207) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221931) (lf 1143993478645547024) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772262603) (lf 9371864819434403758126) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 8560172032700990390284) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 3359103) (lf 12550627467) (lf 12550627467)) (node (lf 8929061901273753084066) (lf 9297978751853001097240) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134704738771093) (lf 927851479636181056) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 8781397866791225835556) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 548883) (lf 13872528070710259515480) (lf 9445534696641506197540) (lf 548883)) (node (lf 253977) (lf 878304192119652376) (lf 253977) (lf 253977)) (node (lf 99517816152213) (lf 7822338305145354944536) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 9371864833728054919240) (lf 1777863) (lf 1777863))) (node (node (lf 92918464454791) (lf 2105599) (lf 855780690384879664) (lf 92918464454791)) (node (lf 57727112224777) (lf 1135009371618508858) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389107771) (lf 7822338308443889827870) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 747672310303211528) (lf 843877) (lf 843877))) (node (node (lf 96216999387275) (lf 3162419) (lf 8781695121958818873412) (lf 96216999387275)) (node (lf 59927477723149) (lf 756683906530738192) (lf 59927477723149) (lf 59927477723149)) (node (lf 97926681115941660810297348) (lf 819749694476828716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 7231862344203410636812) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5704458261) (lf 3490139) (lf 5704458261) (lf 5704458261)) (node (lf 8781505959783715618958) (lf 6641539518842936737816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 7822320306140008218676) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960177) (lf 747675607495917582) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 1089541) (lf 16846315707) (lf 8781695104366632828964) (lf 1089541)) (node (lf 1466531) (lf 819744752982736926) (lf 1466531) (lf 1466531)) (node (lf 12282388647) (lf 756691603112132638) (lf 12282388647) (lf 12282388647)) (node (lf 8120901657) (lf 1135020364117508174) (lf 8120901657) (lf 8120901657))) (node (node (lf 7379382255801213173892) (lf 3326217) (lf 9002893910262034235440) (lf 7379382255801213173892)) (node (lf 11342749833) (lf 139648916504640) (lf 11342749833) (lf 11342749833)) (node (lf 35738356211759) (lf 7600833269868454576168) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925351) (lf 9002803816279254106120) (lf 1925351) (lf 1925351))) (node (node (lf 7600770206283894702214) (lf 3178813) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1062944631225090188) (lf 6715398548333900709904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893165191) (lf 9298077842039919706156) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 765688907835981836) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 3342701) (lf 3691241495) (lf 3691241495)) (node (lf 11879702701) (lf 6641602569237720039448) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 9371783759039157452854) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 6567779561946705330196) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074117765) (lf 141304224719069) (lf 1044926379995037734) (lf 11074117765)) (node (lf 125906229502117) (lf 1144021518340046878) (lf 125906229502117) (lf 125906229502117)) (node (lf 12215287976) (lf 783713204634501150) (lf 12215287976) (lf 12215287976)) (node (lf 1810635) (lf 96762593935408) (lf 1810635) (lf 1810635))) (node (node (lf 11476885643) (lf 3522845) (lf 882809985133166652) (lf 11476885643)) (node (lf 102816082665643) (lf 116561319755860) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911309487) (lf 837761897721184296) (lf 105015911309487) (lf 105015911309487)) (node (lf 7315693637) (lf 8560172030501967134728) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140957193) (lf 3293509) (lf 1140957193) (lf 1140957193)) (node (lf 34637770743823) (lf 9371765723749927010320) (lf 34637770743823) (lf 34637770743823)) (node (lf 119310502109321) (lf 837765196256067630) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944442740780) (lf 882782497342455820) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10268876937) (lf 3449251) (lf 10268876937) (lf 10268876937)) (node (lf 92487031319405306755432466) (lf 9297942723055982067736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 696403) (lf 954865381221597242) (lf 696403) (lf 696403)) (node (lf 68727329169461) (lf 1062930883168141332) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13355835527) (lf 141304358985919) (lf 1044928579018129450) (lf 13355835527)) (node (lf 100617059360903) (lf 1135002774548742190) (lf 100617059360903) (lf 100617059360903)) (node (lf 138001528610987) (lf 9371765731446508404766) (lf 138001528610987) (lf 138001528610987)) (node (lf 1024093) (lf 639585917903945736) (lf 1024093) (lf 1024093))) (node (node (lf 918813498284261508) (lf 3457321) (lf 1062977062656868412) (lf 918813498284261508)) (node (lf 59926672416811) (lf 684626312492679184) (lf 59926672416811) (lf 59926672416811)) (node (lf 4362592317) (lf 927833890268758056) (lf 4362592317) (lf 4362592317)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455))) (node (node (lf 792713258540826760) (lf 3244369) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015240155279) (lf 9298059812248247402512) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 9298113871936450363438) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 1062926485121794060) (lf 17114718443) (lf 17114718443))) (node (node (lf 172045) (lf 3473791) (lf 172045) (lf 172045)) (node (lf 1482805) (lf 7527109335172172431384) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 1144024264971190336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041811574325428) (lf 7010528450110397169700) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1204357) (lf 2056315) (lf 1044925280483246116) (lf 1204357)) (node (lf 4362330129) (lf 107212584779800) (lf 4362330129) (lf 4362330129)) (node (lf 16443154581) (lf 7822347312344609701912) (lf 16443154581) (lf 16443154581)) (node (lf 2023635) (lf 1135017065582624840) (lf 2023635) (lf 2023635))) (node (node (lf 110512261111943) (lf 3219847) (lf 1062946276330930224) (lf 110512261111943)) (node (lf 97318121824421) (lf 109962102112320) (lf 97318121824421) (lf 97318121824421)) (node (lf 68723839311917) (lf 927828392710619166) (lf 68723839311917) (lf 68723839311917)) (node (lf 827427) (lf 9445480638052814864392) (lf 827427) (lf 827427))) (node (node (lf 113809185431687) (lf 3309875) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577771) (lf 7822176171160722800656) (lf 130304007577771) (lf 130304007577771)) (node (lf 125908377247941) (lf 900814488306450476) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 8781388846397831544844) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840614172431630340) (lf 3195235) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622121) (lf 7526983234382605828120) (lf 35737416622121) (lf 35737416622121)) (node (lf 990904631520952460) (lf 7822338320538517733428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248919785) (lf 792711603769704462) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 4630585349) (lf 70926889558125) (lf 765703200144965670) (lf 4630585349)) (node (lf 55528088969221) (lf 107212987432990) (lf 55528088969221) (lf 55528088969221)) (node (lf 12819292311) (lf 6420241643651337650206) (lf 12819292311) (lf 12819292311)) (node (lf 1777865) (lf 9372081013107238862932) (lf 1777865) (lf 1777865))) (node (node (lf 7379454317793767399556) (lf 3211535) (lf 1098975073886928944) (lf 7379454317793767399556)) (node (lf 15637815465) (lf 1135017070347386952) (lf 15637815465) (lf 15637815465)) (node (lf 69823350956079) (lf 9371720700947792756776) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990891) (lf 855758700152324104) (lf 1990891) (lf 1990891))) (node (node (lf 7600842271574514024582) (lf 3162431) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994347) (lf 7822203192758487072784) (lf 34637904994347) (lf 34637904994347)) (node (lf 40136939708425) (lf 1135001672419835948) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 9002776796880513089548) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282175639) (lf 3285391) (lf 12282175639) (lf 12282175639)) (node (lf 11879686313) (lf 7379472332187444281368) (lf 11879686313) (lf 11879686313)) (node (lf 113813011087502) (lf 954863182198341686) (lf 113813011087502) (lf 113813011087502)) (node (lf 16846315699) (lf 9445471637450629873684) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221798021) (lf 1153060609606975708) (lf 7010555475006696325162) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 92369916461096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12080971928) (lf 810734798640676894) (lf 12080971928) (lf 12080971928)) (node (lf 2056403) (lf 134148203896892) (lf 2056403) (lf 2056403))) (node (node (lf 5167521805) (lf 3178789) (lf 1071961172301299772) (lf 5167521805)) (node (lf 129205167038635) (lf 138549404860536) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866543) (lf 927833887450071080) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778560549) (lf 1071931485487497224) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957261) (lf 3424585) (lf 5435957261) (lf 5435957261)) (node (lf 61027123585063) (lf 9297996761853464100880) (lf 61027123585063) (lf 61027123585063)) (node (lf 972888033719779464) (lf 927837185984954414) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484325) (lf 1071933684510588940) (lf 16980484325) (lf 16980484325))) (node (node (lf 253979) (lf 3187075) (lf 253979) (lf 253979)) (node (lf 102816485367955) (lf 810731503863889944) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728659) (lf 7822338323837052616762) (lf 1728659) (lf 1728659)) (node (lf 139104664576213) (lf 1098959680724140052) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1122313) (lf 1153061709118619886) (lf 1153014971685634090) (lf 1122313)) (node (lf 8486285992611741450374) (lf 927848737702264884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1126004372998078634) (lf 9297996769550045495326) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891648401540) (lf 3260715) (lf 1099008059235991612) (lf 918828891648401540)) (node (lf 33538124898317) (lf 9371630615761105649680) (lf 33538124898317) (lf 33538124898317)) (node (lf 8657575999) (lf 6641611587432091074604) (lf 8657575999) (lf 8657575999)) (node (lf 6912794663) (lf 8707502790911056789516) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 9298077826646756917264) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 9371765743541136310324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 8707908114877520871436) (lf 16040911055) (lf 16040911055))) (node (node (lf 10478164998019837231116) (lf 878285499884830736) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 29140480991253) (lf 9371783742546483036184) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 1135019264605519936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 8781415881189735350308) (lf 8121147495) (lf 8121147495)))))) (node (node (node (node (node (lf 155653) (lf 17114783975) (lf 8560081973902582349860) (lf 155653)) (node (lf 105014032031887) (lf 107212048367632) (lf 105014032031887) (lf 105014032031887)) (node (lf 64325524299797) (lf 83570937298968) (lf 64325524299797) (lf 64325524299797)) (node (lf 680007) (lf 1144027563506122816) (lf 680007) (lf 680007))) (node (node (lf 40134926082057) (lf 2105473) (lf 1044928579018293290) (lf 40134926082057)) (node (lf 22542605918217) (lf 1144014371850010678) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738222026805) (lf 954849988058808350) (lf 35738222026805) (lf 35738222026805)) (node (lf 778271) (lf 738665111048454152) (lf 778271) (lf 778271))) (node (node (lf 43433863553039) (lf 3457327) (lf 9002893917958615629886) (lf 43433863553039)) (node (lf 59926672416805) (lf 7526983229984559317008) (lf 59926672416805) (lf 59926672416805)) (node (lf 565315) (lf 7822203208151649861676) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 8559955859918876213260) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (node (lf 105015105872015) (lf 9298113855443775946768) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827885064449117683724) (lf 900818886352961588) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773485231) (lf 9003074034455920082956) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1597575) (lf 17114833147) (lf 8707718976887310499876) (lf 1597575)) (node (lf 303139) (lf 83570937061400) (lf 303139) (lf 303139)) (node (lf 30239992635415) (lf 9298113859841822457880) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004269683425430) (lf 9371900864724097204300) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 110511187370117) (lf 3318163) (lf 855780691592855600) (lf 110511187370117)) (node (lf 97318121824393) (lf 116559171977280) (lf 97318121824393) (lf 97318121824393)) (node (lf 8389107757) (lf 1134993975838441502) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 8560054936911655288840) (lf 942147) (lf 942147))) (node (node (lf 113810124955787) (lf 3359031) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304007577765) (lf 6862963493724590800912) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 1135001672419377196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638012073) (lf 747674509326467084) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136316053) (lf 3178857) (lf 117110136316053) (lf 117110136316053)) (node (lf 91880723694654925561987088) (lf 9371657641756916432920) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 61028331806735) (lf 9298086853637220974644) (lf 61028331806735) (lf 61028331806735)) (node (lf 1153052362330144944) (lf 78070694772750) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 4630683653) (lf 114852675792889672658419772) (lf 855775192826740774) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 107212987891742) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015642742935) (lf 9297933719155262193694) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 950356287794053132) (lf 1007709) (lf 1007709))) (node (node (lf 9597722763) (lf 3293461) (lf 855781789896507442) (lf 9597722763)) (node (lf 32438747504683) (lf 1135019269370642508) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823216705583) (lf 810740296198815784) (lf 69823216705583) (lf 69823216705583)) (node (lf 8929278100447367282850) (lf 1071931485487333384) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 3473729) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026184060967) (lf 810727105817378832) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 7822230230848925761582) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 8560081960708442816524) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 3228021) (lf 12282159239) (lf 12282159239)) (node (lf 32439284441139) (lf 9297933715856727310360) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 954863184614424630) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329415253) (lf 801722101559345172) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4765048839) (lf 70927023726655) (lf 9002803834970951778346) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 1135014320024813612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576115755) (lf 9297969747952281223198) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126020867216195738) (lf 6272523563778688778248) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 112709673787531) (lf 3326245) (lf 1098986069003108412) (lf 112709673787531)) (node (lf 8633859947400709554314) (lf 5829855753602429288464) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551768223) (lf 7600959370658021179432) (lf 140200551768223) (lf 140200551768223)) (node (lf 16443613413) (lf 9003056017858387312648) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219409) (lf 3457357) (lf 5436219409) (lf 5436219409)) (node (lf 97318524510375) (lf 954842291477413904) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 7600959373956556062766) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 8707718963693170966540) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671579275) (lf 3441021) (lf 10671579275) (lf 10671579275)) (node (lf 133602945163411) (lf 7600878297068635340824) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 1135009369001230394) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 747687703466000420) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 548871) (lf 70926621122665) (lf 801730897652367396) (lf 548871)) (node (lf 104464276209806) (lf 878288798956634136) (lf 104464276209806) (lf 104464276209806)) (node (lf 12148170917) (lf 900803496411463704) (lf 12148170917) (lf 12148170917)) (node (lf 974871) (lf 138546787582016) (lf 974871) (lf 974871))) (node (node (lf 79791760605869320014209030) (lf 70926889590849) (lf 9445795908718429044778) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 927848738104918074) (lf 57727112241161) (lf 57727112241161)) (node (lf 68723570860085) (lf 7822320294045380313118) (lf 68723570860085) (lf 68723570860085)) (node (lf 17181671640) (lf 9445471630853560107016) (lf 17181671640) (lf 17181671640))) (node (node (lf 81605370723245044590043146) (lf 3260721) (lf 1098986069003206724) (lf 81605370723245044590043146)) (node (lf 33538124849165) (lf 9371657637358869921808) (lf 33538124849165) (lf 33538124849165)) (node (lf 1613893) (lf 810742495222071340) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 6493992581253686394892) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704425491) (lf 3391835) (lf 5704425491) (lf 5704425491)) (node (lf 8781505959783715651750) (lf 9372080975723843518480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 98964100087860) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372022478413690945710) (lf 6272631653468280750094) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1335443) (lf 17114816755) (lf 1044925280483409956) (lf 1335443)) (node (lf 1351843) (lf 1135014318682636312) (lf 1351843) (lf 1351843)) (node (lf 11437512784544503578646) (lf 9372080980121890029592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385241) (lf 954876378753957966) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261177481) (lf 3211529) (lf 882802289357127728) (lf 110512261177481)) (node (lf 11879653541) (lf 13087211584) (lf 11879653541) (lf 11879653541)) (node (lf 35738356244527) (lf 6715389554328785485864) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990885) (lf 792708306576998408) (lf 1990885) (lf 1990885))) (node (node (lf 113811198697607) (lf 3391803) (lf 113811198697607) (lf 113811198697607)) (node (lf 1062946280693907620) (lf 9297933711458680799248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15503794375) (lf 900814491527741484) (lf 15503794375) (lf 15503794375)) (node (lf 7315742763) (lf 765688906493804556) (lf 7315742763) (lf 7315742763))) (node (node (lf 954862087049461892) (lf 3178861) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11215908654132681310224) (lf 756688308335345688) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100949364644900102929432590) (lf 1144013269855305780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753327947952) (lf 1152999578522845198) (lf 140753327947952) (lf 140753327947952)))) (node (node (node (lf 11074084997) (lf 114852675792886373586534460) (lf 1098969576328626214) (lf 11074084997)) (node (lf 99517145063557) (lf 1135014319085289502) (lf 99517145063557) (lf 99517145063557)) (node (lf 12282405017) (lf 6862972508620426952734) (lf 12282405017) (lf 12282405017)) (node (lf 1007643) (lf 792711605313208334) (lf 1007643) (lf 1007643))) (node (node (lf 10403045515) (lf 3522841) (lf 1153019369732145202) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 1135020368882270286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69823216672799) (lf 819747499211669544) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 855758701360300040) (lf 7047258181) (lf 7047258181))) (node (node (lf 3288473615) (lf 3195205) (lf 3288473615) (lf 3288473615)) (node (lf 34637770743847) (lf 7822239221555506102288) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595147973) (lf 7822239238048180518958) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845590572) (lf 9445525676248111906828) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10330573011789929414664) (lf 3375481) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 92484965266054652776169490) (lf 783709902341521432) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12396576851988690042896) (lf 900822184887844922) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 66528306045013) (lf 855765297222090772) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13355786375) (lf 115457138711701987074490430) (lf 855777391849996330) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 107214061174830) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911276699) (lf 7822239229252087496734) (lf 105015911276699) (lf 105015911276699)) (node (lf 761941) (lf 630578719991365640) (lf 761941) (lf 761941))) (node (node (lf 112711552868493) (lf 3260711) (lf 130849266335804) (lf 112711552868493)) (node (lf 26941055131685) (lf 6641512492847125954576) (lf 26941055131685) (lf 26941055131685)) (node (lf 1144019321196232862) (lf 7822338313941447966760) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16443547813) (lf 9445831918823750402056) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316510998665) (lf 3440975) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015240155303) (lf 7527172381168909221904) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772278987) (lf 927837188803641390) (lf 15772278987) (lf 15772278987)) (node (lf 69826438094895) (lf 8707745985290935238668) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 837756402512576650) (lf 3383707) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8929043885775664726162) (lf 9371765728147973521432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 954873077803057216) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513849524) (lf 9445480653445977653284) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872496543863466164312) (lf 855774093315112996) (lf 77978150488493595035746308)) (node (lf 253969) (lf 83567178965016) (lf 253969) (lf 253969)) (node (lf 134702322573477) (lf 918817894920978456) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023641) (lf 954873080219074632) (lf 2023641) (lf 2023641))) (node (node (lf 110510650499207) (lf 2105597) (lf 882802288551755824) (lf 110510650499207)) (node (lf 57727649128457) (lf 1135014320964337722) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362575925) (lf 918821193455861790) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 8560036922513145774088) (lf 876645) (lf 876645))) (node (node (lf 113809185431691) (lf 3195187) (lf 9445795923012080205892) (lf 113809185431691)) (node (lf 90673421238059478307602444) (lf 7379454313390888255504) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115943859833552900) (lf 7379535393577343860780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500738633) (lf 738667310071709708) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46730922074117) (lf 3318163) (lf 46730922074117) (lf 46730922074117)) (node (lf 1450033) (lf 6715326495137909162008) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 900818889574252596) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936169) (lf 6494019603950962294798) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 872488965) (lf 16846250171) (lf 8781713118765142343716) (lf 872488965)) (node (lf 1351717) (lf 878301993499017246) (lf 1351717) (lf 1351717)) (node (lf 12282388631) (lf 7822176178857304195102) (lf 12282388631) (lf 12282388631)) (node (lf 1777877) (lf 1144027563506466894) (lf 1777877) (lf 1777877))) (node (node (lf 7379454313395251101828) (lf 3195149) (lf 9445615768031868780592) (lf 7379454313395251101828)) (node (lf 15637749925) (lf 139651063988288) (lf 15637749925) (lf 15637749925)) (node (lf 35738356211743) (lf 7822194198753371848744) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990887) (lf 9445525674049088651272) (lf 1990887) (lf 1990887))) (node (node (lf 7600842263877932630150) (lf 3244349) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1062946280693858444) (lf 6862972500923845558288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8486430125394151096454) (lf 927836089292013612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 8560054939110678544396) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893331) (lf 3162479) (lf 10268893331) (lf 10268893331)) (node (lf 97318524493969) (lf 6715389545532692463640) (lf 97318524493969) (lf 97318524493969)) (node (lf 131405532717199) (lf 900819985864589366) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 738671706776043540) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221601413) (lf 139104664527069) (lf 8781695105466144456742) (lf 13221601413)) (node (lf 125905692565637) (lf 92369916002344) (lf 125905692565637) (lf 125905692565637)) (node (lf 12215287960) (lf 9297942726354516951070) (lf 12215287960) (lf 12215287960)) (node (lf 2056413) (lf 1062965522348212272) (lf 2056413) (lf 2056413))) (node (node (lf 13624500363) (lf 3408159) (lf 104458973855804) (lf 13624500363)) (node (lf 96218878664843) (lf 1135023667417153620) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911309471) (lf 9371783751342576058408) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693605) (lf 8707745983091911983112) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175837705) (lf 3342661) (lf 26939175837705) (lf 26939175837705)) (node (lf 61027123585067) (lf 837748699823554576) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595131529) (lf 9371783754641110941742) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 76971183144972) (lf 16980484331) (lf 16980484331))) (node (node (lf 14563877013) (lf 3473785) (lf 14563877013) (lf 14563877013)) (node (lf 102816619602099) (lf 9371729699350954491928) (lf 102816619602099) (lf 102816619602099)) (node (lf 1745107) (lf 102262634971194) (lf 1745107) (lf 1745107)) (node (lf 112434676557187077582389300) (lf 1098959680723976212) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 11208417415) (lf 141304358953151) (lf 1062942977796046890) (lf 11208417415)) (node (lf 127005875364007) (lf 1135002771931029550) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816351084699) (lf 837756396404949022) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 639585919246123016) (lf 1810645) (lf 1810645))) (node (node (lf 7527046280383705464964) (lf 3162411) (lf 1071984262045827132) (lf 7527046280383705464964)) (node (lf 33538124898341) (lf 7822104113566684741648) (lf 33538124898341) (lf 33538124898341)) (node (lf 70922862583869) (lf 954855488033030184) (lf 70922862583869) (lf 70922862583869)) (node (lf 7449944167) (lf 639588116927201292) (lf 7449944167) (lf 7449944167))) (node (node (lf 96766755192972) (lf 3342673) (lf 96766755192972) (lf 96766755192972)) (node (lf 131404458762415) (lf 7600977371862391160848) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551710789) (lf 1135002771931463726) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 1071933684510752780) (lf 16040943823) (lf 16040943823))) (node (node (lf 499733) (lf 3506559) (lf 499733) (lf 499733)) (node (lf 33538661834789) (lf 7822257240352062128152) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117540287063797563540) (lf 927853678659469376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 765702101975515172) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335429) (lf 8523849851) (lf 1062939679261163556) (lf 1335429)) (node (lf 204817) (lf 900827138058944536) (lf 204817) (lf 204817)) (node (lf 134702322458773) (lf 927825094175735832) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 1144024264971583560) (lf 1728663) (lf 1728663))) (node (node (lf 84122371432581) (lf 3227907) (lf 1071953475719888944) (lf 84122371432581)) (node (lf 11342766245) (lf 109964249595968) (lf 11342766245) (lf 11342766245)) (node (lf 8389140541) (lf 9298086841542593069086) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 6494019600652427411464) (lf 876647) (lf 876647))) (node (node (lf 96217938927759) (lf 3326259) (lf 96217938927759) (lf 96217938927759)) (node (lf 95119232770189) (lf 756683910288834576) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172896167502018) (lf 918828887084367916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 9002749775282748817420) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 3228003) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189333009) (lf 7600770210677578252312) (lf 26941189333009) (lf 26941189333009)) (node (lf 1062962225558880396) (lf 918833288083767348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906709681) (lf 792711605111881742) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 1409392645) (lf 70926889558077) (lf 792724797909237798) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 927848736225869854) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16577454263) (lf 774706001621647390) (lf 16577454263) (lf 16577454263)) (node (lf 1777817) (lf 1144052852273938552) (lf 1777817) (lf 1777817))) (node (node (lf 1138699) (lf 3244303) (lf 8707908134668730171440) (lf 1138699)) (node (lf 128104984289417) (lf 1144024269602144328) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823350956063) (lf 7527055300772736909352) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925315) (lf 882780298319200264) (lf 1925315) (lf 1925315))) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 26941189349391) (lf 783705508053106704) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 1144008871808794668) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 9445498654650347634700) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546515) (lf 3309935) (lf 10671546515) (lf 10671546515)) (node (lf 11879686289) (lf 7527046284777389129752) (lf 11879686289) (lf 11879686289)) (node (lf 130855776895118) (lf 100063611715638) (lf 130855776895118) (lf 130855776895118)) (node (lf 9224480056519836713138) (lf 747678906030800916) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1105927) (lf 1153060609606910172) (lf 7231916403891613597738) (lf 1105927)) (node (lf 8412526037914533249156) (lf 107213658980392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1531963) (lf 7379508364282998194206) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 134148203995196) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 3195173) (lf 1098982770468175932) (lf 42334217707533)) (node (lf 102816082649227) (lf 139648916504696) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200551866527) (lf 954855485616947240) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906709733) (lf 1098953083654373384) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398541) (lf 3457353) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026049777679) (lf 9371783738148436525072) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 954858784151830574) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 1098955282677465100) (lf 15906676941) (lf 15906676941))) (node (node (lf 221203) (lf 3219847) (lf 221203) (lf 221203)) (node (lf 133603213615283) (lf 9297969744653746339864) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 9371864826031473524794) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 9445831925420820168724) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 22541129293831) (lf 1153061709118619838) (lf 8707718980185845383210) (lf 22541129293831)) (node (lf 8486322021408760414342) (lf 837769597188259894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1126004372998078618) (lf 9371783745845017919518) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353237) (lf 6272631650169745866760) (lf 16980353237) (lf 16980353237))) (node (node (lf 1171471) (lf 3309867) (lf 1153051255569743932) (lf 1171471)) (node (lf 59927477723179) (lf 6420178585559972954128) (lf 59927477723179) (lf 59927477723179)) (node (lf 4362575921) (lf 6862972516317008347180) (lf 4362575921) (lf 4362575921)) (node (lf 16040927463) (lf 6051198665889813790732) (lf 16040927463) (lf 16040927463))) (node (node (lf 3422724115) (lf 3473749) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971431) (lf 7822347307946563190800) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 837768491032854580) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 8781695091172493295628) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 774698305241579536) (lf 1302559) (lf 1302559)) (node (lf 64324987412517) (lf 900803493190172696) (lf 64324987412517) (lf 64324987412517)) (node (lf 729171) (lf 1144026463994478656) (lf 729171) (lf 729171)) (node (lf 8121147447) (lf 9445498667844487168036) (lf 8121147447) (lf 8121147447)))))) (node (node (node (node (node (lf 548869) (lf 17114783927) (lf 8707655926492527198244) (lf 548869)) (node (lf 105014031999119) (lf 1134996725959720976) (lf 105014031999119) (lf 105014031999119)) (node (lf 64324987297813) (lf 1134990677303099416) (lf 64324987297813) (lf 64324987297813)) (node (lf 679959) (lf 116556286296128) (lf 679959) (lf 679959))) (node (node (lf 79790579942186610048679940) (lf 70927023841401) (lf 1062942977796210730) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 102265520652346) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362575931) (lf 86869472182302) (lf 4362575931) (lf 4362575931)) (node (lf 17248788697) (lf 8560027915313891016712) (lf 17248788697) (lf 17248788697))) (node (node (lf 43433863667727) (lf 3178801) (lf 1044939574134571070) (lf 43433863667727)) (node (lf 33538393350157) (lf 7822131135164449013776) (lf 33538393350157) (lf 33538393350157)) (node (lf 1614019) (lf 783720901215895596) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8707529812508821061644) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458746023) (lf 9371900831738748370960) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 918833285130879028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452463) (lf 9445795892225754628108) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1204363) (lf 16980599027) (lf 9002866882067200196644) (lf 1204363)) (node (lf 319523) (lf 83570937323544) (lf 319523) (lf 319523)) (node (lf 65424633258023) (lf 9371900836136794882072) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1135019264605880396) (lf 1777753) (lf 1777753))) (node (node (lf 110512261111941) (lf 3350935) (lf 8560145030894435418160) (lf 110512261111941)) (node (lf 128104984289447) (lf 116553870237760) (lf 128104984289447) (lf 128104984289447)) (node (lf 95509714830349899919687724) (lf 1144001175227400222) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 106994141370981130044981282) (lf 8707628889501600137224) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113811198697611) (lf 3408183) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304007577741) (lf 774698305040252944) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630279) (lf 1144008871808335916) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 8560036924712169029644) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 810731505810817156) (lf 3211625) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11215908654132681343016) (lf 6346436649659320827928) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929465414) (lf 9298113875234985246772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857723297968) (lf 1044913185855340558) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 4630814725) (lf 114852675792889672658288700) (lf 91264834306086) (lf 4630814725)) (node (lf 99517413531813) (lf 1134993975837745182) (lf 99517413531813) (lf 99517413531813)) (node (lf 135802505322663) (lf 9371720695450234617886) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 116007872462860) (lf 761883) (lf 761883))) (node (node (lf 10403029131) (lf 3375385) (lf 1062947375842558002) (lf 10403029131)) (node (lf 58827831894059) (lf 1144026468625399884) (lf 58827831894059) (lf 58827831894059)) (node (lf 69823216705567) (lf 7822230227550390878248) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1098953083654209544) (lf 1876069) (lf 1876069))) (node (node (lf 1140973577) (lf 3522881) (lf 1140973577) (lf 1140973577)) (node (lf 34637904994319) (lf 9297969740255699828752) (lf 34637904994319) (lf 34637904994319)) (node (lf 99135754527527676485877828) (lf 810743598491795502) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792478797) (lf 8707655913298387664908) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1253401) (lf 3277173) (lf 1253401) (lf 1253401)) (node (lf 63225610018867) (lf 9371720692151699734552) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523123217) (lf 9371900852629469298742) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867109) (lf 7010564470111323176980) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 9597689991) (lf 115457138711704186634747998) (lf 9445525692740786323498) (lf 9597689991)) (node (lf 88859811120685952419553314) (lf 810743594935025710) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 94905178124558541550665754) (lf 9371756724247253647390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 6493884492663606050824) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835723) (lf 3162407) (lf 1153029265336860732) (lf 112711552835723)) (node (lf 8633913990596238000266) (lf 6198790635077291409424) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 860289795624386718) (lf 7822320299542938452008) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906676933) (lf 9445777875628221857800) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3490125) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015240155307) (lf 79172890787856) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302231115) (lf 7600977388355065577518) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 9002866868873060663308) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12550660251) (lf 3506557) (lf 12550660251) (lf 12550660251)) (node (lf 133603213598867) (lf 7822239225953552613400) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974708232082422267924) (lf 1144016568390189114) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134705544077493) (lf 8560036937906308562980) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 155659) (lf 113643749955258445950943320) (lf 7010564478907416199204) (lf 155659)) (node (lf 104464276177038) (lf 774708756306296856) (lf 104464276177038) (lf 104464276177038)) (node (lf 12148170901) (lf 9298059816646293913624) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038938879508502) (lf 139646433427520) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 79791760605869320014209028) (lf 17249067261) (lf 9003083058147849257002) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 954870335869190202) (lf 26940786647049) (lf 26940786647049)) (node (lf 4094124077) (lf 9298059819944828796958) (lf 4094124077) (lf 4094124077)) (node (lf 2097372) (lf 6494001586253917896712) (lf 2097372) (lf 2097372))) (node (node (lf 81605370723245044590043142) (lf 3309873) (lf 1153029265336959044) (lf 81605370723245044590043142)) (node (lf 59927477723173) (lf 6346436645261274316816) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734412161093) (lf 7379508371979579588652) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 738667308729532428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801122323) (lf 3440987) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781442908838841073806) (lf 6346391613663047041048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871693) (lf 1135006070465888308) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960233) (lf 738668408241160206) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1597587) (lf 17114816747) (lf 1062939679261327396) (lf 1597587)) (node (lf 1368227) (lf 1144021517937393688) (lf 1368227) (lf 1368227)) (node (lf 11437512784544503480342) (lf 6346436652957855711262) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901705) (lf 9298113889528636407886) (lf 8120901705) (lf 8120901705))) (node (node (lf 110512261243017) (lf 3227913) (lf 8560172052492199690288) (lf 110512261243017)) (node (lf 97318121808009) (lf 138549404860480) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356244511) (lf 6862963506918730334248) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 8560081958509419560968) (lf 1876163) (lf 1876163))) (node (node (lf 113811198828687) (lf 3440955) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707655931444491223180) (lf 9371720687753653223440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512007) (lf 9298059827641410191404) (lf 13490512007) (lf 13490512007)) (node (lf 7449960491) (lf 7010528436916257636364) (lf 7449960491) (lf 7449960491))) (node (node (lf 954862087250813060) (lf 3244397) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11215908654132547092496) (lf 9297915701458217795608) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100949364644899552838074382) (lf 9372080995515052818484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1990771) (lf 855761999895183374) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221568645) (lf 139105067245805) (lf 1153012772662378534) (lf 13221568645)) (node (lf 125906229469349) (lf 1144003926154002462) (lf 125906229469349) (lf 125906229469349)) (node (lf 12282306713) (lf 783713200876404766) (lf 12282306713) (lf 12282306713)) (node (lf 104576584825608356753915930) (lf 792724799452741670) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3391773) (lf 8707718984583891894322) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 1144027568137027662) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823216607263) (lf 9371765736944066543656) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258149) (lf 8560145008904202862600) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435957263) (lf 3227973) (lf 5435957263) (lf 5435957263)) (node (lf 25841409253391) (lf 819734305072136208) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 8560090967907697573900) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893333) (lf 3408249) (lf 10268893333) (lf 10268893333)) (node (lf 92487031319406406334308386) (lf 7822203197156533583896) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1513254010252492816) (lf 918836583665762362) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 66528305913909) (lf 81369229656084) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 10134610055) (lf 115457101795695841518534718) (lf 882798990016872490) (lf 10134610055)) (node (lf 100617059377319) (lf 954858789453594670) (lf 100617059377319) (lf 100617059377319)) (node (lf 138001528610995) (lf 819742001653530654) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369933) (lf 8559919828922833928200) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835717) (lf 3309863) (lf 134148203872316) (lf 112711552835717)) (node (lf 33538393350187) (lf 6715299469142098378768) (lf 33538393350187) (lf 33538393350187)) (node (lf 1144019320927797406) (lf 918826691014000680) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369543845) (lf 6051171644292049518604) (lf 15369543845) (lf 15369543845))) (node (node (lf 792713258540826760) (lf 3457359) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524477583) (lf 7822320286348798918672) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197963) (lf 9298086850338686091310) (lf 13893197963) (lf 13893197963)) (node (lf 13503584176538450182190) (lf 9445615748240659480588) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1812111373) (lf 3408255) (lf 1812111373) (lf 1812111373)) (node (lf 8929061900174174208146) (lf 837753097870065688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134705007206549) (lf 109959216431168) (lf 134705007206549) (lf 134705007206549)) (node (lf 1103514964915290292) (lf 6494019616045590200356) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1106053) (lf 13872528070710259417176) (lf 882795691481989156) (lf 1106053)) (node (lf 532511) (lf 89620398735384) (lf 532511) (lf 532511)) (node (lf 12148056213) (lf 9298077831044803428376) (lf 12148056213) (lf 12148056213)) (node (lf 1777815) (lf 9298113886230101524552) (lf 1777815) (lf 1777815))) (node (node (lf 92919001325703) (lf 3187075) (lf 96762392444976) (lf 92919001325703)) (node (lf 10920940892388331929608) (lf 1144016570873266234) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 68723839311925) (lf 9298077834343338311710) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 8707610875103090622472) (lf 942181) (lf 942181))) (node (node (lf 87420906365063) (lf 3227955) (lf 1062977062656868432) (lf 87420906365063)) (node (lf 97318390292645) (lf 7527028265980833103888) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907840344261) (lf 9297996777246626889772) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500509225) (lf 8560027917512914272268) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 6862900447727854010392) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 9298059832039456702516) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040927409) (lf 765690006005432334) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 1409359877) (lf 2072701) (lf 9445795905419894161444) (lf 1409359877)) (node (lf 29140078370853) (lf 878304192522305566) (lf 29140078370853) (lf 29140078370853)) (node (lf 16577388723) (lf 756691606870229022) (lf 16577388723) (lf 16577388723)) (node (lf 14564368585) (lf 1135023662652391508) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454317793297612932) (lf 3293453) (lf 1044931877553176624) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 954873085252239432) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823350956087) (lf 774711502937882664) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892547) (lf 801715505831755784) (lf 1892547) (lf 1892547))) (node (node (lf 7600842271574581174410) (lf 3277117) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1433647) (lf 783705504295010320) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 9298086849239174463532) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 8707628891700623392780) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671562903) (lf 3211631) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 6862963498122637312024) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 918834384642506806) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 7010501419716539875348) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 9445872513900345131228) (lf 9445831935316424818726) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 107213658521640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100067639099544) (lf 9371729702649489375262) (lf 100067639099544) (lf 100067639099544)) (node (lf 1810587) (lf 5570691132) (lf 1810587) (lf 1810587))) (node (node (lf 1155085) (lf 3490079) (lf 1044939574134423612) (lf 1155085)) (node (lf 129204361732267) (lf 1144030864524427348) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866551) (lf 900812289283194920) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852564549) (lf 1044909887320621064) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3375433) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049810447) (lf 7822257235954015617040) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906121) (lf 900815587818078254) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726093) (lf 1044912086343712780) (lf 15906726093) (lf 15906726093))) (node (node (lf 14563877001) (lf 3506553) (lf 14563877001) (lf 14563877001)) (node (lf 100617462112403) (lf 810731500105793560) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728707) (lf 1135009369000771642) (lf 1728707) (lf 1728707)) (node (lf 112434676543674628493180980) (lf 1153002877057728532) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13356032135) (lf 141304358887615) (lf 1071950177185005610) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 1135014320159031342) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138001260109995) (lf 7822257243650597011486) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810637) (lf 666607515668217864) (lf 1810637) (lf 1810637))) (node (node (lf 918828891648401546) (lf 3195179) (lf 1099005860212703292) (lf 918828891648401546)) (node (lf 24741897609229) (lf 684626316250775568) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362592305) (lf 1134999473396580392) (lf 4362592305) (lf 4362592305)) (node (lf 7047274535) (lf 639588118269378572) (lf 7047274535) (lf 7047274535))) (node (node (lf 96766755192968) (lf 3375445) (lf 96766755192968) (lf 96766755192968)) (node (lf 131403519221903) (lf 7822338300747308433424) (lf 131403519221903) (lf 131403519221903)) (node (lf 42336231399437) (lf 1144009971320422446) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 1098955282677628940) (lf 16040943791) (lf 16040943791))) (node (node (lf 499725) (lf 3539327) (lf 499725) (lf 499725)) (node (lf 33538661834773) (lf 837753101628162072) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406036) (lf 954875276826345536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147507) (lf 8560054952304818077732) (lf 8121147507) (lf 8121147507))))) (node (node (node (node (lf 1597573) (lf 8389615675) (lf 1071946878650122276) (lf 1597573)) (node (lf 532505) (lf 927848735823216664) (lf 532505) (lf 532505)) (node (lf 1098977826827436180) (lf 9298086838244058185752) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 7822347340931912024140) (lf 2023623) (lf 2023623))) (node (node (lf 92918464454789) (lf 3252619) (lf 1098975073886765104) (lf 92918464454789)) (node (lf 92919941079177) (lf 112163272884288) (lf 92919941079177) (lf 92919941079177)) (node (lf 4094074925) (lf 954849990474891294) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 765686707470549000) (lf 942183) (lf 942183))) (node (node (lf 113810124972175) (lf 3424565) (lf 113810124972175) (lf 113810124972175)) (node (lf 130303739125925) (lf 9297915697060171284496) (lf 130303739125925) (lf 130303739125925)) (node (lf 7822338331541218279556) (lf 927836086473326636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257833) (lf 9445471633052583362572) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108257235091) (lf 3260771) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622097) (lf 7822131139562495524888) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097464460) (lf 9298077846437966217268) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248919729) (lf 801718803024461838) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 2483134469) (lf 70926889492541) (lf 7010555472807673069606) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 954852741804097566) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12282290327) (lf 7379472335485979164702) (lf 12282290327) (lf 12282290327)) (node (lf 14564270233) (lf 74772361379848) (lf 14564270233) (lf 14564270233))) (node (node (lf 1006739467) (lf 3293455) (lf 9003074054247129382960) (lf 1006739467)) (node (lf 15637749897) (lf 954875282128011340) (lf 15637749897) (lf 15637749897)) (node (lf 34638576148511) (lf 7600842277067709333544) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925283) (lf 74772159889416) (lf 1925283) (lf 1925283))) (node (node (lf 9346855575561) (lf 3375425) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060971) (lf 9297942718657935556624) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874309) (lf 9372080991117006307372) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 792710504258076684) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159251) (lf 3342703) (lf 12282159251) (lf 12282159251)) (node (lf 11879653521) (lf 7600833261072361553944) (lf 11879653521) (lf 11879653521)) (node (lf 130855776862350) (lf 1135007169977516086) (lf 130855776862350) (lf 130855776862350)) (node (lf 2007157) (lf 7231871355800711905300) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 1139548161054703836) (lf 792726998274670634) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 1134999473396146216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638710399027) (lf 7527082316872943042590) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 140746078969936) (lf 2056395) (lf 2056395))) (node (node (lf 5167751181) (lf 3227941) (lf 107757508788284) (lf 5167751181)) (node (lf 129205167055019) (lf 139651063988344) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015642808479) (lf 92367030321192) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443580645) (lf 1152996279988125704) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288473609) (lf 3375437) (lf 3288473609) (lf 3288473609)) (node (lf 61027123585039) (lf 900799095143661584) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262138234951729288) (lf 95665565204526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 1152998479011217420) (lf 15906676909) (lf 15906676909))) (node (node (lf 483355) (lf 3375485) (lf 483355) (lf 483355)) (node (lf 133602810945683) (lf 819738699360550936) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135043605) (lf 954865383637680186) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 6272640672762163413028) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 22541666230281) (lf 1153061709118554302) (lf 9002866885365735079978) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 878304194132918326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1126004372998013082) (lf 900806791725056030) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353229) (lf 6493992579054663139336) (lf 16980353229) (lf 16980353229))) (node (node (lf 25839664226315) (lf 3326251) (lf 1153055653616320572) (lf 25839664226315)) (node (lf 59926403964941) (lf 6641539514444890226704) (lf 59926403964941) (lf 59926403964941)) (node (lf 70922862567473) (lf 7379481350381815316524) (lf 70922862567473) (lf 70922862567473)) (node (lf 16577798375) (lf 6124985642184786214924) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422740499) (lf 3490133) (lf 3422740499) (lf 3422740499)) (node (lf 105015105904783) (lf 927820696129224720) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551661581) (lf 837768494790950964) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718415) (lf 9003056020057410568204) (lf 17114718415) (lf 17114718415))) (node (node (lf 4228112399) (lf 79169334018064) (lf 4228112399) (lf 4228112399)) (node (lf 64324987412501) (lf 918817891968090136) (lf 64324987412501) (lf 64324987412501)) (node (lf 778329) (lf 954876376337989696) (lf 778329) (lf 778329)) (node (lf 8523800631) (lf 792723698397610020) (lf 8523800631) (lf 8523800631)))))))
set_option maxRecDepth 524288 in
private def p35945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10cc21882d30afe3a4c65e8ecca3073b641f991851d5a08b4376825904ba006c00f803300a6016c02b8e6d1da2167473c857f23061ca4395872d1db63a8c75f83f71d6e1edc8d083ed0d8a11ac16984330dfa3b347498ed7197b0a2c1a08cbca3073b64369857f0a0a1d3c4d7889f129e460a1e3d1f723ba0f1a8cbc9ad0e9d1d9e13480631ce90f1e8fb91ed056a3b5c14e8e930dee479c8cb8eb705023a8c8de9193078e23dc44d88e904d200343b38ed90d9247c23b3c29d1d260ad476b86f70502479c8fb8ea3232623dc44d88e904d2003447c889f133a23d444b91971d6e46f41e38249049647b41f991851d5a3afc1fb83f91cf23b748fe8ed1229617c43b387f2a3fb241c36691fb8d4e1cbc76d91bf8f2246fc1d351f7a32e3adc8fb80571cf247e61fb8ebea3ef465c75b83f3045a097c3768edd07f23afa8fac90b04ce47ce44f88ea94c308b412f86ef1da21ba476c91851d5a39b42ce857f14c245d28f8d1db0e5a23fc8f7c6a7114e268a8f6c2eb07e64614756822d238e097c8f5c6e91db20c2475f51c380a6470c73651e985d64614756822d0032032412f8e6d0dd20c2c76c51e7a30a478414e9162a3cb1d3c8f1c5730afe452c76851e1866e4614756822d053a3a4c8efc34506863b6c73a873d019e0b948eec31d237739b40fb8ebe91b326ec46c51998a1201cc2db87070a69465e1f9822d232e39e402b91bb04be1ab488f818307e646628edc72d059547662188ecca3770a048c28ead05d646ec751829d22c6464c47a889723af241c8eacebf09fa0e9a8e9c7330e6a19928c9c2eb230a464c75651d19d463ab48b1833b08863b328decea305d60a048c291bd1d5946ee8cb8e790306015c1f9822d237646641f451bb9d7e0bac0c1805705024614756822d08d60b6476684f123761b04018805d053a0ad47498ed706821bdc13491cf874e472e47389db120d46ee0c1805707e608b488f9199889e069a8cbd1bb1d46466418e9196a333466437691caa33308b41f9919904bd471e0298e6d230a3ab48e1c3071d7d46ee8dd84212386471a8e6c9070751471e1f991c723973b748e4c4051d7d471e11686ed0f6e097c00d83eca3870b0c14083f3230a0bac125829d056a3a4c8b18ed70dee470c76c872d0d920b2c47a8897134a26b438c9131106e1f2c76e91c58f6e1faa8e1c329232d47060fc8e6ca37f13fc76f51bb85860a048c28ead23760bac8dec29d056a3a4c8b18ed70dee099c474889b11ee464e8c982cb1cda1cb41948ed8a3770fcc1618281230a3ab4116829d056a3a4c8b18ed70dee099c474889b11ee464c736805304be1ba476c872d05e60b2a8c9c0c105e20b228c2d185232546e647491b793ba23da2d0c29b045a0d948da825b0d521aac2d051b5802e006413d86b305c946ce0be83cca2fb1e4c76c4359869a0d6475148a1914224621acc33706b60d648be51b18a0e016c3778520a35f17742ef8ed1118b141c02d86ef0a45229645288c4a35b276c47a51a391d2277448a45a184f60084172459d8b42194c2ce5185845a0c8c75f8e6d234a461476886ef23460ab412e51a39d7e0c8c7368417234546ae4ca88b6a30b0c8c73683171d4603041928ed90e5a08a475f82eb0da615fc8c291a91d6e118c16788f5112e26b43a881f9108239e420e8edca353104c8d151a79396253a8c2c3231cda01041928ed90afe1b4c2828ebf062e3a8c8d280c10e5a08a4175822d055a097435686ed1dba21043a889ad135e225c44f88f5129e0b3c28a845d08c6177c75b91851cf1469602b91a383f239e28d0c7b707dd464e8cd9192a33f015c8cece6d232b465473c519b80ae39e48ccc053232f39b48cac1f91d7d464e15691911da208b412b825b07e6105c20684190d561b1c3748e791d6e3b7475f8ed902fa177c11587b110821f5c4e1889712260f4c22e846308be3a8c766836705c54646116805b0dde096a8c7c05301e146364d7918b9396237a8c4c6d5008609128c3c74101aa0b9a8c2c18307dd298606783950e22298412f86ab0dd20b941c187a69297252c8c1c1990a29460675f84fd1a3945fe1a1834522fb39d476d80cf22f71cf417251798e9e45de47a89db135945d673683951cea05cc0a18b28a2e719d431a868a827308a4031834f04d104de09b8021027145c63db84150fdd45be7428ebf080239e28b6cb4517061f4c5c4516b80c21bdc1345169819e1cdc174516793a2274c4a1516585de118c67e495d938225728b1ce931d5a0ce475151618c761a2a8afc5d50c6a18928aec28b05063a1a8adc5690b7545662a8854d0c49455e39f82e4a2ab12048a9c83510661b128a8d12d0422453e0f28030a29b14b4297827e8ac71bdc135455d8ac6184c2ae514b8a0e17c43758524a2931cec39c8664a28f278c4bc51458ace160a8a1c52b0b7d450629585baa27f20c443f513d8cee1a2289dc5690b3144e639e82e8a26f235c4cb89f4a26b077c2458466a267150428885d108f725344ee897088f311ec3318478a2631cb43a6512f8dea1cbc3b8512d837a078c108512b871209fa894c1e70415449e31988128c83076405484528bff174c2ff86410bc9449606380cb0cc9448e35f86ab00ae097a890c22906aa1184165511f83060fb288ec22504813c4e789803f007239aa789cf13006a3a0a88dc05101e5) (ReplayFast.packedGroup 6 0x324173845d119a3b441e483c70dae0a7415a840d082e3a4c2ae8eb71cf2089c8d787b102fa0f4c4898897138612943eb48cd80a6165407c48a9a3960eb23ecc14d1ce91f5628387538b2a14922c8c5050dae177c28a458b8b22162c33243c9a30a3ab411683c905d61d4c8e1825a8ea70f248c291eb1d590f2675f83c90e27014c89144858862114a21dc8a911990f2675f84851dba0f1c8c2822d23c239e41e4843b0fb2103475b822b0f6205f43a9889712260f4c2318ea30faa1c4a3ecc22d04ba1f5637187ac8877121476e8ebf07923b6442086d123c239e41e3822d1c8210ec3ea86a10d4a1ec475b840d23ce097476886e30bbe011476b874d135e227c4a789c50a261f6438b8cc70cfa17ea3eac4851dba3afc1e48ed910821b448f08e79078e08b43ea8eb7081a479c12b8ed10bbe01148c187d70afe2714736889f063a26bc8988ea28fab0f242428edd1d7e3b6442086d123c239e41e3822b02fa1d4c44b891307a60f4422e846308be10847518ecd13921b8c3778ed71da214143ea8edb070221dc27449c99d7e0f1c8f08e7902fa08ac3a9889712260f4c2318ea3045a1c4e389825a914b22944e44753890a3b7475f83c91db2210436891e11cf20f1c4d689c30fae17742ef8ed10a0e1bbc29285730ea50f268f08e791d7e121476e83c7045a1ba412d825d063e103475183c91d6e08a423187b102fa0f4c8c98917139623e23eac72b0dea1d3435389ad13b6266221dc4851dba3afc76c88410da2478473c83c7045a10ec76b86e30f2a096c12e8edb081a1cac75b874d04561ec40be89ad112e244c1e984631d461c4e18e91c08877121476e8ebf1db2210473c83c7230a3ab438887a71996103475b822b0f6205f43ea843b1d9a117c27883d3094e4604489443b890a3b743d88ebf10821b448c28ead045a21dc52f87130e7a29d422e84e909da0ba421d81e5019e082253ac17d090a3b743d8822b1d7e210436883c707a6244c44b89c30fae07e42ef8e6d1da20c748c84713890a3b743d8822b1d7e21043688ea30792118c6618a750e2647c252fc22b066e0e041c38ea31d26118c14586f714be47c23eac4851dba1ec41158ebf10821b441e391851d5a08b467b87d50516270c4e28e93112e227c3848913135e0f4c1e8913108be10847518ecd070209e2665c711078e479c665855d1b554786116841723ce09743718ed70aba47826d5cd970e2e36aa8f1c3871d99478620b8ebf078e461475684fd198a363438b8d8490b3216432a8860a3a30e1473a51c98a0e14928d2c0770c491d4e2428edd1d7e3b6442086d10ea5460e28285150fae25444dd89c6a303276c499494b8e5a08a4060857f129512162428ebea2f301c413d48b5916a45d64ee890893370cdc8c28ead045a0d141a18edb1cea033c89c4485890a32f418e86ed045a266c891d1a51cd932f6376822d19791216376822d090a32f620c8258890b1bb48c2822d090a0cc4029899b883209724a5d1790599121620c848487933a8c8c28ead22c60cf41e480711ce912161948e6d1d7e1bb411691a504b90f2675191851d5a08b419b9163067e09ec3848eda878f08b41f98cbd078e11741e4848505d6252c12e801b13363b748c191a1063e3adc8e38ea293370fcc1e4822d1296097402b91c91cf1252e24282eb079232f41e3822d0dd2252c7518ebf08c6478475b448587920fcc8c28ead045a096412b86e900a63b648ba91808793121465e83c708ba0fcc11683c90dda097c00d8057234239e48fc8eb687930ad476b8485197a0f1c1168edd07923adc75f91e1080a3a8c8918e7887930ad476b86cb053a3a4c37b8485050232f41e383f3230a08b41e483c507fe39e402b825f0dd21bbc76c8ed10a0a448c75191630e5a099c35388e913ba266a891c3f32246015c65e83c708ba08b417380c923d22982242ccbd078e08b42428ea323a23adc75f91e188ba0fcc2308ecd08620fac1f487b703063b742028e78a3a312147518cbd078e471e2318ebe890b09241758281197a0f1c18f831d1db23afc736848d090a3adc1fb91e107f20f1473c8edd053a0ad48f18e931dae1bdc13386c911e21d4c453c8a71365121665e83c7090a0a0422e83f3230a3ab411691d1030639e42028edd0f6e0a7415a83eb1d263b5c2108431238d474665e83c7090a0a0422e83f3230a3ab411683e908420a7415a84311d263b5c8e3cecd0dee0d048fa83a6a33f276c4734cbd844e3a4c14e82291d460fcc1168cbd12961ba418f8258997b08b417591c704ad252e8c19181197a3b721e3c3f3230a3ab411683c712960bac12c82570dd2014c76c9175861639b24a5c3f3078e08b44a586e904b20974194919e92970fcc1e391e71da214141168ed923063b743689175230232f475191d104ba00cc02980571cda39e4060857f129646b416751d1878e460c76e9181197a3a8c76c86d107e6461411686ad1d7e0fe420288411d6e39e4898911f135a474444b88f52325479e116805b0dde09728c0ced907e64614756822d2322095c76880531cda16742bf9180a2eb460c76e8ed907e64614756822d0e521cac3968edb1d4632f48c882571da2006402982e51cda16741c1857f22e932f676c83f3230a3ab4116831d1d7e39b41fc84051d6e39e402b818304ba1ab437186ef223e0fbc76b8ed10b3a)) (q (ReplayFast.packedGroup 6 0x3afa1e4c13904890f1e03b827c82730fcc117800d1d0a3afc8b783f508063adc76e84330f6e447a006c3c9053a0032008c2cd00221a9a066c1eb03d200c2006d1851d5a3afc27e83c9050223343898ea31d2646148b182b51dae1bdc0068427112e241c1d38eac801b1c4c751872d1db21ba41168719081a00348cd825e801b1c4c751872f1db61cb476c86a30e323a4c1e482b51dae1bdc8c2916304520a041948ebf1cda03041e3800d1d9a0e2c73a8063027223a4665889b02f6060c44c80cc801b0f241248719081a3a4c15a8ed70dee0034389918522c63a8c1148281045a11848c991bd03f223dc2108e791136060c88f88e90d8209a402e8030878f39b438c840d0e2646148b183c716623ab244fd1c707a51c6675b83c905021c4c8c291630e3223d444b8907119a475475647199d260f2415a8ed70dee1c4c8c291631d46233414083c7238e08a416582c90d420024007826923460f4a213c22911ce23d413480090599033600a803d1cf101964208edc801b03340328eb7001a009c00c8713230a458c7498ea304520f24140822d056a103476b825f0dee1ab4133842107d910964208750819b019475b800d017a0064389918522c63a8c11488cd045a23a444d88f7059a1cb476c86e9081a097a032c0bd0e2646148b18ea30452233403288e9113623dc8e382c880cb02f4533800d13920064389918522c63a4c7518229119a0f2414083c7045a099c13481390842108c0058e751d9a048c1c58edb0e5e0b3447b88f91136227c4db89170ede218c275845d07a6297c3d8825f0dda3b72006ce9307922984389918522c6003475b80cd11f2227c48b88f7113626dc47488f5112e269448389c91d263a8c11488cd07920a041e38ead1c8638fc1338269027210842118427084a002c0328e751d9a048c15a838b1dae3b6c397876f074e218c275845d07a61a5c3d8871b0e3218bc445860f1026260c2c5c9ed139903363898ea30452471c8c9400d817a1c4c8c291631d263a8c11488cd07920a04533800d1db20cc439680c5059a39d447c91f3027100365338ebf0792091c4e480bd004e1c4c8c291631d263a8c11488cd050208b47208ccb04ce09a409c8421001a39d41f483ed019a1174419847f0f5e1edc164838b1dba23e476d889f0e5e267435386cb0dae3b5c768858b0e4a46c2665c3c9048e1c4c7518229045a23a444d88f71a81299e7498a610791272675f8ccb0792272412380270e2646148b18ea3045208b45338d41a326117423091d907d1299e6658e9307920ad476b86f70e2646148b183c71392091c53380271d4608a446682811d5a08b447a88f711f2225c44d889f120e23a44ce82670272108473a83ed018a1ebc3db83311dba1b2c8fd4ccb9d260f2415a8ed70dee2724123824b017a00ac389918522c63a8c11488cd05020f1c1168eb71d7e118c6a082c903d6455447b88f909021ad444d889f105623a448b826900160f4c3d887eb1db92c8e3978eda93933a4c1e489c914c31bdc15a8ed693fb210476c49c9817a1c4c7518229119a46148b189c908ba0b2447b889b11d20f1c67d8e9307920a0409c8e75018a105c8ce49c9a30a1c4c8b189c91cea23348c28ead029a05dc59149c98e263a8c46683c719f6461475680c51cda3afc8b291a91d6d270e1bd807105ca1acc13f499b83d211f2389c8cd07920a048c28ead045a0a7415a8e931dae089c37b871308ba266c4e1873d14c20c7475f8e6d13920ba41c083831d9a39d42788063028609a447389db120e0e924e4ca61063a270c39e89fd07920a7474982d5019e2722530c9c30e7a27f4389845d07920ad476b88cd045a0b9c00c80c914c1270e1e482b5230a270c4fe87370f4d27f675f8713081a3adc22f8ecd082e39e40be83c9048e117415a8ed7053a3a4c37b8227119a0a048c28ead045a0b8c173894f06fe02f406488e91cea05cc736889b00c6050c4fe803d1987226400a49c387920ad48c2871308ba08b44e187a70dd21cdc12f801905cd27163db8edc93870c7c66147138792271415a91850e260c7c3d3471387920ad48c289c513863adc206822d0f4e3afc374871304bd27164e18eb7081a0f2415a8ed7053a3a4c37b8227119a0a048c28ead199639d4031834304d2239c44b8907138a0e0476691239d7e36ae27883a6938b271418e89c899971cf420683c9053a3a4c1e391851d5a08b4067838305ca44e418e846b1cda3b341a08b3182f205645984cc3a30a0f2453ac2b50f4d272673683c7230a3ab473a817302860d0c59849c5919a0f1c8c28ead045a45fc67d49c39386297c1e4829d1d2627142118ecd056a461411691dd1392014c064825f0d561ba417283810f4d297e1e4829d1d26089c1e38419082e3b7473c87b102fa0f4a4e4ce6d1dae23345308057232927164e183c9056a3b5c14e8e930dee089c4668281078e08b41e791b3079a1a5c35087b11cf2002c76e8057083a09ac376825f11ce0c7c18e88971db239b44d691e493870f24140829d1d260ad476b86f7122a226c474894f230a3ab411691df07920a044898897119a46148eb8eac929f089c19b826704d2108c0318ecd06fe39d2466d1851d5a47ac17591851d5a08b475f83071cda014c12f88cd08323b72466c2eb1d7e461475683091db20bbc7518737045a0c1c736805304be) (q (ReplayFast.packedGroup 6 0x115c59880111d7e0034742840309e635f468684611d460c64721c1f71cd90d6e0068e85044a239c47a826711c20cdc1ad8ea322723b6a44dc639113617d26d5c8650edd0fc60068e85044a1aac36386df048a3b5c46d86f7050e276c47383f104ce0d347514d41838e115222bc0110466003474284571d46312617a8ebe88af3afc0068e85061a0c3c7368ed901921cdc22b4b31881e2cc2533c3691db639d437c8a5f80c609b2470c34d08c20b2c164869d001209b23b3c6ff0d890fc6119800d1d0a08943b382e9004e033c1f88e750842018c1354767801a3a14112833706d21d9a466c7931db5115e18c82e6868314bc01840118466003474282251c823ab4008828105060a447498ed708661c0c13e8021004601d41a083e907e20fcc20784110d5a1aec3dc8e791dba350402186d9048a238c39389950a6e45644a98ed1068f14142ef851286833ab40068e8500220a0c7498281086608cc1488ed70e0609f40388e7500ea01dc012802304f20cdc1128e4108ba0d041f683f3081e104473c8ebf1dba010c36c834706023a8c12282df11b6237c36289db13961b7447a89351c863b621a3c22505da030c16488f91396237c12243418d5a1ee41ee862508ae18fc39340119d5a0d04219801108ba297c19b8a671d460d1c8b2800d1d0a1ad438487031db63b5c36788cc868f11747208017004601dc03a8071068e39d43dc87b707ba18944708edc94cf3ab41a0801114be0cdc6d54a5f88ba10cc119800d1d0a297c1a3827704fe0aa43848ed71db61b3c4668ea308d63afc76683010692299a466c233001a3a1411282ed067e1cbc16588f91396237c11f824107e6010c88f8e78868f11742198233001a3a1400b8021004601c41f68e7507e6104475f8edd119a236c46e88df13b627744e588f5121224d41a38ea3067a030c5304347801a3a14180846b1d9a0d1c2788e43074a3b6409e81431cda0c840784a5f88ba10cc1198e410d6a0f9c3dc87b707ba09fc76e801700ee01d403886251cea2384751846b08ea04e47668211068e07fc62448e1801a3a1436c8225067a0bb406182c911f2272c46f823f080e39e40ea81a680230d042198ead04660034742822511c2297c8b1917f1a820ba475191830d6a1ebc3db827f04f23b74011807105521b641f48e751dae0fcc061823f1d7e236c46e89db13ba23d44cc8909059a00443968edb237e3b628c1ca5f046610cc8bf82e91d46350447083f100463afc13f88cd0de61c2446d8edb13b61cbc4da8a670ede3b3443184e8a2ff08cc35986bb04fe008c1f851639d5a0d0452f843311c208cc8b1917f004601c41f88e750d763afc6a088cd11b6276c47a91811d460de45338ecca2c73ab41a08a5f08662384119800d1d0a089435986b50e0635041f58ed722c60fcc3678ea3047e3afc53388db1d9a276c1c288f51cea460606189c8a2ff3ab41a0843311c2458c7519165a2ca3afa008c72f0dea00428b2c00d1d0a0bb42198233119a236c4ed88f51392030c73a912b070a3b6c76691218e5e44828b1cead068210cc4708dab801a3a141bc8ecd1d7e0c04533c8cd09e2299a52fc43311c208cc0108027017a0fa41f8840f0d6a39e475f827f119a236c4ed88f513923a8c06491c0939300347428301044a0b34530872f08c2478c76d48e184660cdc4708021004e09fc35a83f091c30cdc11988e104fe008c03883f11cea1aec19e8a5e91c30cdc359870905d23b6c19f8ea286833ab41198e9311c20cdc1a19163068a0d0473a8edb1d9a033c39e846b05d1238675688e113b6236c75f88cd801a3a14112830113923b7420887b7119a3b6436a823f048245bc0238ed10dd627f62f887ee919b08cc3db88cd0822003474282251c821b943a9823d048245bc36d86cf223e3b4476b84370a0e01642f891590a451d4e372800d1d0a00cc0238043007e3b4473c8e6d0a0e17c43a949c9844a1b64201823e91c33a4c7568233001a3a1411288e7139245fc1f9840f082239e475f8edd00860c0411e88dd11be27744e58909135e36ac4708ea313fa459476d86f90e5e109a8b2c00d1d0a0c048df49fd801a3a1436c8ead06023b644e3c841226123860068e85044a3ab475f8301008608f446f89cb135e1b64470873d0e6e27f489148e19d7e47040068e85044a3ab41808043047a23844dd89c711be272c4d788dd13ba242436c80c905ce0ba41908ed91082448c1c083831d9a39d42788063074a09a409e869d0d3e1d443eb85730bbe03cc02a8ed0a2473b6476d872b0e9936ae0068e85044a3ab41808e79008608f446e89dd12123a4c22e91651b563a8a4e4c8e7001a3a141128421139210c413286931d9a00048c0824111ba27744849122a30300346658e84a2ff3a4c7568233001a3a1471f83e907da1edc76e8ccb001a3a1436c845d044a4594751846b1d9a3afc278840314ce08fa8b2c8f511ce0b2c164869d001209a26d5c46b1b563b32721c45d001a3a1411291db1d4611ac7668ebf09e221042534e3f83062cc26a0c00d1d0a0bac17682e71d45332e1808ebe966339e40fa8ebe94cf23744ee8909074d298611282ed0591297e1748ea2939300347428225084210cc749828304cd23362088435030a0fb244dd1590c4a1c0439348998f3a3b5a44bc6370c491c663ac86c48e27003474286a387ea) (ReplayFast.packedGroup 6 0x3b641b683f11d2508ee1a6800d1d0a0d9c1bc8ead05063a4a07dc34d001a3a14112823b139623e407d8ead05063a4c1c3838508dd08ee1a68281066e004475b800d1d0a089446f88eb133a08ec1e4836d06e60dd47498e751db6018c39786f904da108444f8edd0d32114c76c83f30ea6091244fc22507fa1ec459882448d3300347428225113d0f2611d891711be0d34140800d1d0a089475682831d2610e41c383851db639d423688ff127a26cc1e48ed922461a6476e889f88a60fcc20d91891cf11a664208ebe8793004475b800d1d0a08941e48edd07fa1ec41228005113d0f260068e85044a1d4c1e4423b922e22741a680111d6e003474282250d2e08e411d8e7902fa227a11dc00d1d0a1b6476e86d51db21b6c768834d04761a6434a8337044a01642f8914b0ae6165473680c1059a23f44ca88b701c2253c756836d06e63a4c73a8063002a106c0bd81ac929f0d340068e850506050c8e88e92869b004475b800d1d0a08941a68e9306da0de41c383851d5a3a8c76d8e7505da11b447c89cb11be299a1adc22511be23ac120800104c90d3675f894f1d46004475b800d1d0a0fd417a894f1d46003474289c7069a236c73a89db07160d6c76d4b31800e1a9a4a7c0111d6e0034742836707023ab476d86f9129e239c4ed88db1996004475b800d1d0a299e35189c7801a3a14112823d047e00cc0238043007e1b5436c8ed11cf239b476c8edd0b2a452a4e2c73701920c841734937a2ea237244dc70311352336069866481f70dd4591800d1d0a089419b8373059a030c73a40f781ee006407d4525866e0d942928ea2913701c413f44f58dd61faa1adc72f06b511be76d8e7508db1cbc1ab80c3059910de1b78703054e45e21a6c063069e089421b82690d261a7411f834d084d10de11288e711d2276c4ee88db11ee08fc34a8426886b26ec49b442781860d3c166435b86a21be4213435984660db42218278864f19d42fb4139819e4592008cebf064e10cc74984311d9a0d6c1f18437086a0f54210801104660034742846f08da3a8c09c82eb230a0c3c7368ed901921cdc27a82e4827311b4751800d22de39e475f8e85044a04e446d89db11ce226c1ac8cfb06d6299a44dc319238104e60068e851cf2010c8b782251c8204e2236c00d1d0a39e4021916f1d7e089472082f51136276c46d8139848a04e436c8ed708da3b7244dc8e711ea2382292c00d1d0a0bd4112912105923b6c06183771ce913d61b584f488df0c9c75f835b07aa0f842378e4288eb1a74136446f80a245cc0d6446d8dbe226a1f8c28711310c9e0068e85064e3b641f88457861e3afa1f8cebf1c860c9c76c800d1d0a38fc4668edd0db20d6c22e8011044a115c18c8ebf1d462714420872d08da091446d88df13b6272c47a89af059e1d4405e80c30ae639d40b480f300a20fc2236c3271db2004422b83191d461cb471f88cd1dba3afc4e2800d1d0a1b641ad845d044a000c02182cf1cf223e420789cb11be08fc140845288af0c9c76c8e3f119a3b74119800d1d0a115c019804700863b4473c8507081e447c35687bb1d7e27144208d1110be19fc33e852488af38fc22b89c51d7d115e1938ed9001a3a1471f88cd1dba1b641ad845d044a091446f89cb126a115c751846b1d7e3b3442084f3094d115e46f89cb135e0c9c76c800d1d0a38fc4668edd0db2271c75f434da35a236a193c00d1d0a38fc4668edd0db20d6c22e801104660894237845703d611d40f3846d1d7e3a8c76689c505ea0d34598824511b6276c47a912105923b6c06080c31cda39d4193816906ee03c400b8130966300347428033008e00fc7688e6d0b2a0c9c07c48cd846610443db83ec869b0d4c1a68b311cea01c4749446f9c7e0d6c0088233001a3a1411287bb08ee11bc1f68ebf1d463b341f9840f08220bd473c8edd00861b6412288db13b623d489088cc88af390422b917f2375464e4ca8952a30b0034742830d1d7d45961b482e488af0d6c22e801122ca115a4e2c233001a3a141f98403138a0fb28b2c31b1d460c9c73680c1001a3a1401f82eb22c9115e1ad801104660034742845708d61cdc75f8ecd230a0b9406480cf1cda39d4186879f0f263b7c76d913f06be2194685518586b63afc235801106ca0dac27a8e92a307467c46d44f59db63b340068e850f3a1e7c1db8ed71dbe44fc14384f5189321946714457801a3a147518c49230600cc00b8ea306b611740088233001a3a14112879d0f263b5c76d81390e5e236c4ed88f505960cdc1a88456a307460c05e8ea306b611740088233001a3a141128ebf05ea1e743c98ed71db61b3c39786f5059e23e44e588df133a04e400380430d4e39e43d7840f223d04e60068e850d9e089409c51839d46460c07c8e6ca3070d6c22e801101820034742803f1d7e0bd48b2c2250f3a1e4c76b8edb22ca1cbc16788f91396237c09cc245048204e4686517f8b1e165c3325165801a3a143678898a2c714b42b04d0d850e3a4a598c337069a115e74982a304ed0d6e75f8b3104660d6c1f4818307e307d473c435b88663a4c2188ecd086e10d4210845716620044119800d1d0a390475f8d0d1dba1edc8d08027030639e48b7804307e20d6c44d8ed686b7003474282250d9e1bdc143824506b6276c46d489b8576116c3f587ef0cfa226a686c4311d9a)))) (q (q (ReplayFast.packedGroup 6 0x1ffc25b88688d3b1a0c3ff84cd10d11a663ff84b708dd1a5e4f189e08be3279426885e48ac725ec42389d313c914964bc84f193c62562268c9d312f511d626a81c3225111be341881d11120f1c43489e108af278c4f7442392f2278c46443f18dfa21ea1e7c99711ad0f364f188ce879327b449f43c791120e9e40e8846874b06dc8944241808e09021bac56f22810d36064837d22f5099e04488e713b622aa11cc70d0e16189207dc83100cb201c43e400f845e1c341e340078d7e1acc035827a800b003474280071d5a332c002400b80a203e2002c267000e3ab419b80111d6e0034742822504720dd40058e93000a3b5c14889c711b6276c47a891300ca0f4c0078a61074901961ba80071d5a003474280051dae0a444e388df139626bc46e89dd1212236c4ed89b5122623d40058e9304ce03ec766833700223adc11286a10d3e0b2c751837d1db61dbc1d384b723660f3473c400586ea0034742822500ca001436386e1048a011c7684005800e3ab411c837500ca03ec7668ebf09e2002c7498267066e004475b800d1d0a08941a68e7907e20f240028837094e24cc4ed88f505960e92002c0111d6e0034742822508460f4c00282450db61b647688edd08360f3a211c0111d6e1ebc3d88edd08361faa1e4c2250d2a1a841e443f1800e3ab411c837500ca3afc0058e93027a0cdc0068e85044a24644dd89b111f60f3434a82450066000c01f89c91cda3a8c06480f106fa0c8476d872b1db10f361ba800b1d2608e409e8267000e3ab419b800d1d0a08941658ea306f639d40a18e6d00a2032407880f3064215cc76c86d50e9d0d361ba806504ce03ec766833700223adc0068e85044a010c0be9189048a3b6434986950d2e0f4c48c89bb13721e6c3c78edf1b563b6a032c37500163a4c15480fb1d9a001c7568ebf09e21c0c1178239027a099c19b80111d6e0034742822511b6237c4ed89cb11ea244c49a84a700ca0d3473c817d03f246cc1e98e6d08421ebc350827d0596005c01080251d4603c416b86c4869b3afc133837501f63b340038ead09e2237c4e58935094e019441b88e3132a254c0058e9305521c0c0068e85069a3b7c41f883d1db23b743a9841b079e1fcc3938ed10bba14dc28286db0a250d361ba80fb1d9a001c75688db13b623d40058e9304720cdc0088eb7001a3a143cd8ed9069a0e96751837b0fb1019636e86df00ca3b621adc0c901e109b6028912501e108e60038ead01f63b3427b82388017001c756800d1d0a0a0c0088eb701f63b342118267066e08944e388db13b6239c489826500160f3211cc267000e3ab407d8ecd066e004475b800d1d0a08941368e7504723a4c1c4837b1db63a8c39782cb11ee277448483aa8473108c14183a51216272c11c835a879f1bac2f887f28793091400283d284db001c7568337001a3a141ba8ebf04da242c48389cb13b6237c47a893b138e0a0414182911d263b5c8c087031d4608bc07e8267000e03ec766833702ee07fc0fa81f709a239e4736842100a2032413e80f100ea0b4c1078b0086eb00443898eb684db001c75683370755099e07d8ecd00220fc475b423b8cc60842009c8dd13ba24241d4400781f63b340088eb707e2004475b80071dba1ec40068e850db20ff419b822504da3a8c11d8e9306e20dbc22b8edb1cea030c16888f91396237c48b899d07a6001400982450d4e0be437a8266847709b475180111d6e001c76e87b1001a3a141fe80fb1d9a0cdc1128423079e24644dd88ed11f60dd473a83771db61cbc37c823a86eb030c031847505a109b60088eb7000e3b743d8800d1d0a0ff407d8ecd066e08941b4836506d639d47498edb0846018c37c83cf234609b2003c00d1d0a0dd400386d50d9e099e44c8ed884731a5c349822511d6245c1338239079d0dd634e83751db60f248be437580223adc07d8ecd07e20cdc0068e85044a115c749869d00223adc07d8ecd08461cbc75183691cea018c13688e913ba2454350837488af0d941b88b231d45001e07d8ecd066e004475b800d1d0a089400384570842108c749836506e20dbc1518ea31db639d423286f501863b5c16888f90f3a272c76c88df05f21a6222bc4571db60dc474986f70f2e3b5a22bc69f01f63b3419b80111d6e003474282250df23a4c1b2836f1d4639d423280c305a223e44e5891706eb1a8c1e7400781f63b3419b80111d6e0034742822506ea3b641e48edb000e268c49e88f111fe0d34751836906ca39d47498063084609b21e4c0fb1d9a0cdc0088eb7001a3a14112836b06e20ddc7518e931cea0d34211806311f247cc136400786ea3b6407d8ecd066e004475b800d1d0a001c4ee88dd11ee24541a68ea307920fc622f8ebe87930034742845700223adc07d8ecd06ca3a4c211800d1d0a1a8c11283cd000a09121a6c22508ca0be48ed400781f63b3419b89b70792001c3d08ed6800f003474282251d7e0d34003804700861a9c7688e790f5e1bac20d89fc87931dbc4328ede86eb1e7476b87531d7e0d3607d8ecd00223adc0068e85044a0fd41a682f51d460da41b28e751d26018c21182870ac6460c121434d80223adc0068e8507ea03ec766845f066e089412288db13b6239c47a82cb0a4a3a8c74983690846297c73a423b84da002416840fb801a3a141a6823b1d4603ec17682f91d5a) (ReplayFast.packedGroup 6 0x23724b2c9c112c924064e0890091e72704479460f93a6183a4ccc9d313a1247e4e9891e930f278c4c3496193c625824c4c9ed131124ae4f6892a920727b4481493d927a26fa4cac93d135525d649e897492ab24f44aa48bf932a22fa458c9951161230e4dd88c29323276c4c8499393b626d245cc9db11711a9e4cf86a693232664353498f93421a9a327c9910c9d26364c7864e9317264c32749899316193a4c3c98d0c9d183e4c3860e930b2624307489d930a183a00ac89d002909ae113826aa40706dc105486d8d0621b2893c7fd224d460631f91808b2301142c8489b845e226a236c22908d904e61188138a2f308bc8bc434d84620d328b4c23122d145c63769170a34308cc8d0514d845e45328abc23122ad44e6118913884bf08b412f425d845a097228ec5070a39148e28385228f7b17643de41878bb6061a12cc22d04b1096e116825a84af08b412b427d845e09f213fc22f04fd0b8611882e084f708bc13d4279845e09e213bc22f04ed17ee2ea85fa8beb17542fa45f98baa17e22b8c50b0ae1147e283851e8a43141c29045358a1214d2174c23105d10b8e11882e285cf08c417342e584620b92742c00d1d093ade0088eb687df08cc1f743ed84660fb21f4c23307d10fae11983eaa23f08cc88f52018c76244a665c4d51995239e40088e6938b08c44e24437845e10da8c3c231230d168618b85a0a3ff18ec89e51fd836a07628fdc1c309be08428fcc52d0c4947de2958560a3eb15a42cf51f18e2600c28f6c11d23d7079c26c820ca3d3299c40951e5809202c28f1c4e3185d0fc640283f08fb71f843ed876ea3c3209403247558eaa297a8efc6ff0e4d21863ad87e310c147762958624a3b314342ad45f18fa617c28ebc5b923ab194c34551d193ce259e4cb89668be3174c33984a30be1471e4bf89e689e314a48a2854909e225822f8c847033217c24f0c5250a8d23268b78d251252348c8de8bb913c2232431a8d209193232431d8d1a9193021438b88c8a38718cc3e48cab174e20624bcc6750d11232631981931956470c4bc860d13c623240e651c38c661f2465591c1974e20528dfc111022e00c2655c6330ce632aa8dec63d13c325644f051bb815607643108560a35f1ff440949e1a2de349469189e11a4d46a62b491a38cee16628cec7f9110e207433984a30f9638fc423519b939e203a4f0c9a322e634824d1c7f9110e207431587c91026273c4f1897913c2268a8b3d1670a0524561168914a32b087c5e343c98792140a4b4c4df041d162e2c58968905320a441386c490bf195c331885e92b7274c4ad51838eb6460a469c94911a5461610f8bc2a3071d543625181836e02ac0ec517f912a19e44fe4e75904a139473a49eb902e27344f6868313d621a248bc9cb122d24b6411868309821ffc434445788ae24b28bec823098225ea8bdc1b7077204748bac1770412024404e81e3229d45be44a89b2964f08745935165912244828a5c7fd102d01962718064a2471dfc08f887b0c3e16fa4abcea312ad03ae07580308bc7174c2f151218cf23a62451c015132a228a76fc0ab02ed3b6e31f80ab02f205dc06280f900aa01442ad8ed98c4207624bfc99712fd3a6631e868c9d173b8c74582871d313a8e4f689688d7f08c435f4e9389963902499c6790c7a24ca73cc5d30c5606643e7866d0bc939d6447878110fd390e26e83a49c83098c217490593e6270448245f78baa17da71fc813196b32d44f04dab8d2e2502688c6330ce6174c0c987c90bca33ee5d388129957174c0c98caa9997070c65dc1e7042132e62b48664996f10cc20f4cb593c6273a659c8d1132e279a658c81f0f9612362468846995f195432b847c995b174c655c7c90bc903ee26b80fa985f195c3a94ba7a28e273a4dcc09d012200c2494c9b912522e9c10f8cb0925318f43458929038632dc32b86670cea19e41058cb5197232c425484e3093a1f2465d8b318ff211ba493c42d08ce249c591c9e312592c3e2e9850f0bc11a7640e869c924b27b449247858f0a297a533c6a313992986294898393da260c3074a5f9002201436249fd8c761a224a3c949128d27264f9896f938225ba4e3c82510f91f963f2867d10b524a649489b9985e085c65849b78c56268e33985d30f92211c0fa85e4925324a44d18cb0936719e434749a3843e18f45d3417f885610bc0bf83d2933b188c105497b878a44d2494ccad1962088410f8b0f174e256465d892908a52566449869092a71374894494f912224ee33c868c925306dc65b87fd111612dc4948caf10461a7c4f589ed13be24d465c8673078e1efc3e48cb50baa19d42fbc1a50bed24d633c8933912a1a32494ccb711161a0c0f391290412136408f8cab19661db443689eb13da277c34586670cea19e465a8cb90f920f1a48cc5d90cc924563718258864f175419349138cee1a2a47bc403202523d64e989289197274c46543c9879227aa476c77f0b7123ae417882d0d8923a601380f891cf176441687bc91bf0d5c84e48d79062137444148cf8baa17da2f9c5d50be522de27280bb8f02220205cc0b9002e02ea44fc67910b51e1e3c287870d8922661ea84788fb3207c24488468edf1dcc3bc86c48ea7070c105471383ca044410446d988ae25e235fc73705c91a8e4f689ea8d4319fc3b0885c878f12741e3469f8d06)) (q (ReplayFast.packedGroup 6 0x3f5296bc2d308f14b5631d924ca5a71eec1f6521183824842968c6170d213f1e1fa8fc6930b261440b52cf866a45a419552cd8c76158294dd29b0d214b2e3b5887a94c31a0453052c98f021e92963c6770d1d470631591c10bc94b1631d8690a587170c87849658cd2143c4b252c19316279a95fc7fd253924862f2892108114af63a58848a5771c942ae4dcb8ffa1fe46e552b98c2e1a3240ac81525764ae482c830d1e554aee176830306023cb295cc2f505ee3cfa40ac8151ffe3c3417d8fee902b205478583071fe14ade1768305060241d2948c2f505f2426a40ac2f105de3c3a29ed09f1e960bec832453980ae1bb412f443b8ba614e44bb8981228e260c21d89cf039a14f440a45ff824205da2f3c7ff17d114ee4368a67102d14e62e985ff0bce14ec0e688c70876260c4ec85388a7714ec2a18983139a205237fc7010dfe1892868c6df252140e617a830120cd23de81c90d111ee4332868c3f907fa408a81cd03921a243fa95ac6e90652097a959c7f90ffa2d4a958c7cf0cd248b2957c50f0bc54ab68e383a6a5571f3c5a352a98f9647a640e91e910d14a9e3fc87fd17d94a9626889e51095497e287925ea5470c8435f50d187ea4342950c2d308fd4a7e16d86c4a53b18ac3e4866b245924864bf8920a537185c1055299a24e46de533892c921346dc48452978ffa344293fc6130d111f8e93f85588cff1f8c42c41af8cfe1d842cc41ab835e006c0d552958f92204a90bc629242d4a4e06780309383033c4e052918dba2162947c12f0b814a3640e85f0a5171cf41be82e4a5131e0c3d552878ca61a22942c823098a21a2941c999224d4a0606482e4a4ff013c8e4527d8a16199293dc781227d14e629c8814a4f314342cd52778c2616e2246c7d3091949d628790dea4e7188c108427384e600c2938c05304bd49be37287310d89123640f848ca4db20c423e51bd85be11fa4aac95511c9032e8de80caa4d7221434852698dce1482933c7fd102949960f281250411498e29a8624a4c3273c40949658bc225942c4525f8cd245144b285e0a4bb17845d3cba7101d496e4c4895ea4b318f448949d78fa606642518fd4930b26144eb525783661a7492ac7ff0c1e27c2929c50f1ed1494635a87eaa49f1bac28e524d8e4a1582925c467126324c44f45249818a03c2923c61f0ac1491629585b8812f025c0dc81d88eab1d6c3aa52438ace2622920c6150c46076291fc0550a3d48f6330859e9d2714a4749523b823600c291cc5230dce167a91bc123025200c24a4c071129148d638b914aa32f26448cb523387c61ef2918c7ff241948be37791c8a3c314ac0994bb991224782593c4e30415032e5dc80cb164d48b667d85e4a45706c40e6522980aa1482913d1c71085489634181b10ffe26144fa88668b4f169c4e48866a447031407a5221900e138c441521f89ba48720d3c023034d4876418887ca413207443351d98c1a204a8a4c80307b21ef24bcc63512f1349e3628d258ada1dd42dc4d2193de1a5c8c44d1f8c66467268ec81d0ff2219a44ec5d30ac21574293850d113a451c2f04d1b8d6a1fa2292c5250bc106fe0df9208987b47642f045b5a29216d42b848c98a5216a23f9c04f0a3d032e6908d1d0fe623245dc83bf1a46346c2e18d1f042630f408f817702ea027c07c8713019618842dd4d23877e02b4392817902ee157402a89db818a03e20e2c1c513b534864648bb90cee45cc489868f1a42189c4428d23077e22544498d251a4e19ac3e48cab0ff220744bb914709a21a8c4e789e510ce203c421876b0e221d143d3521b903a210a90cc9c90b4d485e28785e30b0225964b2897ca42b16b44e4886a93c319a428789e10bc5484e4c589f4a42306f4018520f8ff2483640e8868a41708240f384e8a4130f5c0c352078dd614823f9cbb91a461fcc5dc917303263482891cba70bc11fce3f9916f1a49344e2b485b88fe745cc690862d0f9219ac2f28977228e3a8c4e787f30caa195c4d182131a4e30f48f18d13224e221434886150c2e18ec891887b0412346c68f876b01fa14a42d647f38d1e221440987f91126349a3f6c7f30d5a1fb249bd11d126e0eba902c5670b51476e367911ca37706f40c351b58a4a15228d9c98312ed4626339881f0926211a8b5c0c901f1457602d86ef04bd44ce3bf912b904a21ea749c5670b4d330e02c852093db1b8428e49e38096013c2fa49dd80da18924edc1bf0061274e2c085a71d46257a4e8c5052265238611388e0939718fc8dd49c38ffe3a4a4a5c2ff1295090636d8240878f19cc1e349c18462270a213c227084d26fe144915c937708ac8d949b5851a45aa4d5c22923b5268611891b4932f08948c44265844e09924a4c22f22550f4611583d087a708ac1e94269844e09a2166c22905990b2611482c8859f08a416742cb84520b2a168c22905a1144628285108a27141428945158a0a14522f3c5d30bcd08fe112823e848b089412245a98d0216a22f2c5d30bc917862e985e08bd3174c2f448698d0621a2100c685040121ae341886a90cf1a0c433486f8d0621ba2d7c6810b5d16b634085ac8b4f1a042d345ab8d0216aa121c225048508f6112823c9263252449849239292248a4c5c997131526164cb898491a3265c468401593960052457c9cb115d267e4ee8cc2929b27744a648dd93ba) (q (ReplayFast.packedGroup 6 0xc449b44a7d900e29f29b1c28b26c54c1e3fc93068b6b194c2da49e18c522782933c63324cd4e0625b9380a71b133c9c653fd837a0822948c2ed25214fee44593fa909b20744264fe18e7a3f829a5c0c926954c960269324964f070c5934241844a09029b2c63526c914e620e8538a7f7208c25893f6a7f320ac3f253f78ff221a2980c5bf0b7a14cc9804805900a2004475876f10fd225e2ea8896a7eb1f2467dccfb0bc14cf633285b581a216d271fc7f91c7e0e9a4e9c56713a5468e0f38208a0ab1adc35793eb0e4d158e3e985630bc941064f78697108540ce4f78697074d3fae31a86750be53a2e283850b234539ee73d8e8b051a0a4c7f54fe78a0e1b0435786390bea17cc0d287ea9dc7471c3224e95855e096a73dcee320aa0a1481949bf9cf641044df8fe7051e3a522afc5070a1218fc2af533ba67a4cea9f9c01f005606bc07c53f1846a4ca4187933888e311c433253ef8bae14249f1c80727c54fb64158664835f141c28581aea7d7141c28480ab0c7e156a9f4c5c324e94f9e285850911d9410673d8eaf200a0a1482053e585624ef29f1c1bb0c494f8654f850f15514f7e08a856f0b75489e33592270bc94f763b587110f494d9633a85f4909b222434f48458dfa1ce43624645908a191442651b7819e1cf49b2514b8c6646dc8a553db8a4616623eac0550dce1f523bbc77d0eee1b129ecccdf19ba1f246704d359a6a1db469e53d78e060a6c371825b002e09ea9eace0f0eda38029e9cd3f0eda34da9e8c10519394a8e06492a2a79f08cc1188480a79b1ef436249b5844e26d29e5c3d509dd4f2603580b0a78f1acc17253c5803a03e2996c05326594f0e355825aa7830aa43d353bf81920b829dec6e32777014c12d53b988724ede3818278a76b1dac3d353b38dc60adc9d8c04d04b54e76155939c91c7022445888e2a75f1c2413e53ad8426286a9d5c70304f90b560358067071d09ce16a8272a753084c60453a7990a143c63f53a5961a12bc5ae53a3842a2daa25fc4bf19154e862638db0a73f46b4236494b8da6252a9cec70300d609f29cdcd611c221db47015177a26245dc23653998e1209e29cbc19d037d4e560388276a72747242ac5391899e37629c7cd5b02062cda9c6c4bd099a352a9c5c5a5225d4e2602580b4a70f01ac13d538580d609da9c1c70304f531a625e84b7096231a29c0c4cd098231d29bfc06126e912fe25f8dd8a6fb1c2413d435386a6030c166537b8dea1c6a9bcc13d01e54dde21c84ee99ab018c1ae93749863334461884bd19a94dd637c8268a6e7030c484510b842a322a860caf304262c0a847c0cf227141fe670849319a14196457890a8c1b019c099442b8e1245e219dc33b215641941aa90c086770cec885833f20fd0cee19d8349211d10a6215860d08514dc6067837b05c94dbe01c911ca6db01dc03885baa6d71cdc18d8138a6d31b549b3918d0e9d4d9e01f911c92131cbc19f83a912120b329b1c06326c54d961c182e4916b0ea445a80e0a6c71bdc1a191cb8752472c13453618eda21aa9afcac1157e00c29aec7b707d94d6e024816726314d663bd85310b714d5e33d85690eba146c2cc520f910e483a9aac5550dc2013c29149658c5225929a9c3bd0f4d4d4679f8fff0622426a9a7c2e305d2032419a534d809e1b842aa8520a6970c7402980f89fc30dac1724e8f8dce1bac42c4e7b9d1e0a4414582951cf53a3e7f08293050e3a3a7f0cfe11cfd3d36805830d1e994d26804830d1e954d1e37684190fdd4d1600d80f2a6874d0c839901b05da42629a1d34305de0c047fb5343a00a0bd483053418e7a4a0299fd33f20363d5c1819098a67f4cfc7a283011e2d4cfe18683072009447e7a7911f1e094cf699e901905ee3d5299ec2fb05ea3c5299dd0711e660c347fa5329a6764ca479682f91e1d4ca617f9328a6773d6480e82f720e94ce699c82fb061a3fe299ccf3705ea3c6299bc2ff21d54cd600c8027035129fe00b8023035129f653e8a7f14bd4cce143828b1ffd4cc6998933320fa0bec7b2533385fa0c4c7975331a1b241b417f8f50a65f4cbc998902506124052998c301060a4362997d00121520c3c849532d8dd2096a995c6ed04b1248e3e78922a6530c447f849239cf206644c0892308154c9e39e82e29fc30a347f05325855e095a8e0c7cf23814c8e3748258929301440d648578e1225222f3c863254e179a3f0c67d0eb61f8442b53219eba20347ab531f8e4a47da98ec12b024a00c298dc055263303140795317819203ca98ac22f045a0b02989c0570bf54c4602b805b0be94c3e38f877d0f554c3632a865708fd4c2e169832ca61309c43875307910e20744098a6710cd4c1600b80f2a60708e413f53018ade00c297fc5bf0b7a18843308210a5fb014402a85f4a4331db42948567243221ba8dfd2e7237d4bee36e82c0a37f46fc8a7d2e7041e08340e0914ea5f3297c44052f782260464018409f813e024c01852b580a64ad297ac81f108d4bce06281348f0b21f43c2887ea5e31ab41f552ef815a05da976c71b132a2392975c65f0b314ba60f3820c823714cc08d85baa57702b495d52e783c606f410551bb83c646ea972c813196a2132971c71b011226a645889a8a2fb45f422b892ca5c301c413f52df83c6199296ec04901e516ae2b385aaa5b71d8c42e52d98332) (ReplayFast.packedGroup 6 0x4b14347861517fa195443d876b0efe25f4600543f8d0a2074a1f489d8c561f2410b821303b61a1444e94bb0a1e2ff49628893181220743fc92618aea498244ec62b0f9219bc4bb84d10d4627948c48bef2926302440e920f099e486c2f884a9179a032ca3c8bd6901f2274388880f24ba2734a7ec50d1306149c2ad54fb81ae07ea26dc4db227d53e6038827c9c8306cc2648e40a8df02ac4e594130f4251bc76d54f7a83e52d2a7ac6e70dca17caa79c7cb235d53c6671919d198953be6f9919d1b0953b602881a8a84f20743fc9426a9d718cc3fe898489431f2433585d327ea1284409850d0e8a27342cc8565131153a66ff83b9020e3572a73c87d10f61e0427344c38986358aa72c1b30401538e4f88999101d538690786d928a1537e1df81788ac719ac2b147df8fbe4522a6ec5650b3d536e317940aa46b18bc91a541d85a60caa8adc53322b52dce5c28b730a1e2dea0f4c1e9283948e691c859aa787014c064831d27860b926b7cd6f02062cfaa6cc091283e05d23ecc7c90fb1535e26d8868a9ab0464a0f451b8fce146c2fd52958c564a52a69c4d325ad15c68928570a9a302b40bc54cf80e204c24bec50f12fa3a4aa66d4890efe194c32a85b90c3e21ea749c5c31d2551463359450a99719ac3ec54c98cee500c68954c78c7a1a2aa62c0c502f1476644992c68c07180c8ec44f58bea13d446754a38c06528aa61c63d12b1530644992c4a97f02ac1d8946fa83e05e2434c2d32619078634281e1104621a44f7946f1032159c70153a1899a4e824bec97d297552f628794ba928b159c4a254bb8c5619a42f051f9901247e207ac31d01e952e621788110516140aa5bc6e70a3936ae6d58502a5cb1ff497254b5877a51aa76cced90b7152ce29592b0a96319bc24d92bca95f1c5c92e54ad8f0616f292ec62b24b952ae44a8978a93b46c4a4e8520a953201c270948ca94f1d042b854a58b8a45124add1530cc9151e4ad8546a94726648ec5405a80a19124a2c5c50b5124064808944a4f7136c449927a864f18d419354a18c7614ac2ad549f848e11621a0c50906814b6e44a92daa93b1b9c196549ba56201542ad5499899e3582a4bc89312f1525631a92fd28a9524e44980fa8fc714ac31d87e32855524615d845aa91f201c27088828177201c27080baa91b224c05d548b8f061e9aa44c8930d1d521e3b7889310f55216403887aa9071efc7f54563832e158aa40c2ed204551fe40e881f1bb151f63c0838ea8f7159c40c547987aa4b5aa3bc7c9108d4f2e24093cb08fd24c640f866f126151d6412888f25b525f64b7897ca4a31aa49285473847209f2a38c6b70d82202ca10522d8c5648b2a37c68503c2207c2ba546d80ce04c2a35c0ab02f151a65d5808315e9519e0418ed2a45f016c91754658a1e2fd24c6c60f13193a3e747851ca8c7105ca30c05704b9517e1bf9168a8bb060c1f7545b8d52202aa2cc7b91015515e13b827900ea08e2a2ac635064e481c9b2545381aa0ba2321c73705cd16261168231065516162c286430b1151463158caca89f019c0585449903a5122608cc270a1e3042667c7fd0ff2333aa26c6ab0d761fa2a25c80711015126820920ea88f1edca17543fa87e1a722d5c76d020a16aaa22c52f0ac14c7e39b82e2a47718dc98f4cb58dd2097a250ccb5102503d606480f4846f128411b94428817045491d4237846e279448f840aa8871d2c2508644a8831bb412e543f8aea27ba954c7f925514a0e94189e48df71b943f446a7885a10bc1e986fb0d4d419e83d906706023ff2a1ec82510b950ee3c19439824216f251ac7170cd2143c51a4a6794ce483aa1bc0cf072550d60968030926350d424882c5126150d640f9434926324c42344273872609cc1c8543589224af290dc7c90e96486aa19c74b01ba161a13ac2750e1d50c603580b48aeb1a5c8a3866f0c561f242f08575103150be37687ea8aeb15d442153ff858a11a225ac9e303b112be25a84af1b6531a663493ff18f950b624b87cb108d50ae31d91f6a8530fbc22449c79122271aa13c80f196b32d442154258e3e1c8c47554238f0213841c950cfa00e4a44831506b8ffa1fe46e04f999f321f2c3e48d8a9f33363c3e78e0888cb3ea47c882f51f31117e22f907d219e118c86c445f88ca41d422f906a88cb119423090c6a84314242eb8624a83f038c0748030a3fb18e40cf91fc946b18ac51a541d87b6428aa0dcf4b0bbe3c02852c6ab0d661c9a851c1b5030d17fe1dc85fea0ab425484f85df1f8113ce82a84f709e6425484b85792135415682a84fd214a42a42bc90a2a0ab4364869857921a93b663098ed88abf02ac82a855ea7ff12bc9ff52b18ac2156c61ec6e1239122860338049016920662e98669130d149629285468d4f2284353408f8c561f3c95888130312273c0ec91470c4230f2046c08d0002023a408c8110c022062a0cc7832489505e3fc866f0f96125c237541590da448e4e485aa946b448c40c4a33946628d40185413837202640ec4cfb8c5e19a428787cf19f5503625884892819504626c9128a573083410786572571503e403880107d950363fc86690f9211baa05c66f0a1e4fd2a04c20f041a185ca03c6570d1525a60e18968a80b471c2f054038c261a2aa00c68b0c26185c2dd866104114abe33492aea7ff12ac2588c72a6d3))))) (q (q (q (ReplayFast.packedGroup 6 0x334e0eb855701713336061846d021622fc47e4cc98d9e090a61bc26900120b3252ed31b26b6156a52dc8891f39229637087268f631ec45d6821f19bd1ec649994c719ee18f432b86670cee19d46778cf50ba61ec4a618cf9114a1a0c40e926b199a06ec66f8217186e0824a00811d08ea30bc6798cc119a612a42b381df24264d82452c42119ee1ec433a8cf50cee33bc33386570c7a297452d8cf9103a1ffc9358cdf093a085c34c869f096e30dc3e989ef036e0824a0081b9023a332434b820b19e63304a5884e9243224a40f494f719d11f5e4c389ef10dd1ec658e822119bd06e60dc81170411066e0be85df0f62066c45287d69187066c4618514a02710c41f44fcb850a0a3c8214fbba19a3f2c7dd83f720253f2e20083f51f9543368118fd707f64332a9bc023004e04d2a9ac0cf05d154ce26e81e7243a44fc31191b7042154c68c4952f93ca266494a552d809a54ae371825caa53033c17044b58c72068c25a5175836e45d2a30c41d28c14cf602f8035027e022278cc01902693c3678c8f0ca4e74cf4939552781061724006543785c650dc17345f78c7217daa92c4c113d5548e0b380c5016200c4a3681e32145548639f82e686c7098c1b1551f8b7216f42998130aa3b008413d54fd883251029b3c29126cd038605f80e0a6a3018c1a182689e333c649a8830106063d629a8cf191e8e0c349a84f19861e0c441828f3e9e1b3c64a7e8f0d06264d42a7ec30929f93c668038f19060e4072931c23924c5546e41286791122216aa8cc7ff085d545e39f82e29823304460c520b836e482ca875401823e500432986570b7654563108208aa271b7439354bb8f0652eaa88c86d139216baa87c1b7041d5436418887aaa171cbc1aa82caaa13006c00b83ed0d6a09f2680c4391a010b2606182c8aa0f0bf44d54d0388d644e2680c385053a09da67fc199093e3c0a476cd0122e634148b78d090f92541c685889312b21a3c96286130c2a194c32a8cff11da21ec681876b12f9541e8b78d0922e6268c6824cfd895212c48948cfcaa0b180423747418e820b92634c1a5064d12be2578c688b6b19842da5233900648ca957c629255d22860b388a0a82718fca0953fd83c64ff2a29c74128a510ee318843aa433170c90c52578d06495a278c5c309e1274601d89d0aa0715ac3a14d6d882a1edc3f84103820604046b655018f361672a7ec30b1e1d53ee58d808119cd53c602b825ea9df0b4c1d883309f3b20744244ef79dee05547ce54e9963a0204674471d8e421c7207ac05301e9534e30b84488e3b1c74362527d8bae49f2a5dc12112a315a42de48c3918625424adc7250ab117562ea856926b2256a89dc56926b244ec3ae8757123150d60838b80824f049ca1a548f929a269a2a5c0830a954d5e9ac891892b74d5c4ad45178ad24d642958d2512321d7428b913a92331b148a98918a8f314c42df546f8a561282a21c7cf288551961f08186a88739e48a389cf1021414e76b902d050a414aa05d40b13dd2e9e5d385e4a6170ec498551378a621892100d13704011f8695880590ab51f6e412888f0fc21f6c473876ea87f06d40ce81d88d43209444786a0a83b449407c45fb919e17ec31b91b0900b201443e540b964611a2977c6e72391390630985ba936310d44d84cad927a23c24f5c7f913d52fce02b8256946b51945f949cda2de023a0f4c19d03d1271e1d8941c930b0ddca4744af897a12ba407c3d529a5103e4a78615138d0f3e144937e85bb03f41df92ee846f08cc118847883c310e443e408f842e08dc0478dbf036645cc704862b0ba6084c603863d12b2384426681db03c237c44078ce101520efc0bb80fd040223548a38e7908a2363a0f0c217046e023c6df8213180e18f44ac8e11099a1a2c32b865522e6382492c8dfb0cd21a443fe8aaf156207f405583cf1f3226140d0819d29664ac40f083411bae103c657848105ba13ba4c2c0ab03b206d4a37480f8ffa06cc34292350e2e27344c289250a4e14a47208e031ac2128609087830b7d023e11b821722e6084c603863d089e338470492591bf619a44ac8e110ff2023c6f8850f0e2e51e492e408f8cd202ac226808f1b1d08de11b9259101e18ac11b8213042e1a140ed867723b2302440e87f90941203e11b9259101d22763b28813877a0cd2407c213042e17c68b98c02846f084c10b9173046e2ffc6fb862b0c7a25646fe881d0be2361c2268db70d3a27bc8a38697136d0f3e055862b0ba618f434281b30ffa203a11bc89d0c7a45cc10b89590d16194c11b906b079e18ac409940b1469204e31587c920d618f433786850156076c40989cf0aea207431587c90ba641ac3428dc1235e06cc4e694fd27e928d66f98db503b650fa1e7ce0b1b76076c34e84cd036627c44fa8999079e080407e8a351bda48d466e80a9077e05da51ac0fd1dbe4504a744237913a18f44ac9173042e06ec22794bb089a08dca77862f195a18bc51a94f0995b382c8ce8d8a846f19bc05581d9031208dc3158cad253a260426887f911a627946c8944303b6128c06581fb01ae52d211bc66f1c1633746c581db094608dc1d380cb13ce52d446894faa9df37b431594ee8a9314a42e18548a9ff1fe492e54bb913a45cc10b9479889a3e6244ed1730426085c60187c9042e084c0ed889d17be50fc604889312b2) (ReplayFast.packedGroup 6 0x1c2c44041cf83aa073c3125185925e23d421441ed805600bc0f6927ca26722144d9512b843a0e2a36fc6df0fd22efe35a8726881f06645df4219910a08642078f0f08b13a56991932b10b12efe33691c094231dec3d54219a2de032c5088e9509c62efc4428f0f04313a564428a11100e21f469ec6550d1d284669e8889111634ea10cca11111a08645e24a1184262f0a207c885081e18f40658a111112222c49d8d3a9423103c0658a11298634f669e888d1a7d2efe621888d18892ece2be9368942354f42074a0f81b63d42207c7db081e032c446843d843e2f12207c0cb081e1f6c4459194881f103c44280cb087a11443ed888d1116032c10f8bc5178e283c50887548fb74614065443d910a10f47878454887b032c442844f086210f474a888d111655045d98a0f14222f145e3917f226644ac5dd8bbf0ed61f6c5e087cf12fa4b1c5de5541843e032a74ac0cb110a2f0c74a8d3d111226cc69d4e9589c63a52a9fc76d28d154f633c951f910a3a62a5cc21718853a5610c8c429c57547c09b4e298b761e32709c6e124510dc61b8937c91871bd438d89a5233e0d444da48c18df216940858771127a23020cdc5df0da605f40cd874b11850d1e02283469bbb018437b828d04d5370e03481d10161368615c81d308b535ae0268e9499e315ec0ab8b6c99331aec3b44c199c52180e60c8603126638aa301cc190ce6223441b86031b4232646ee8cb113ce25fc73c953c8c0711346e186030f9254f264cce2b0f96180c10b8dc308ea326260cc21f1831180e21086031c2633c2301c2171932127444686031ad63772301c7fd093a22348c484ab13be27944f489251332251c30194b89ad71ff40db83a5282212a46b5839b04c6140c49f8943124a2664301842e9c27370c3fe888d2a7e384c31791af139e451c22891731b4239e4712553f8c7a085c64c81b70ce6223405781d9031248b4a9ed1731c4954ee1b794cea50f18ec943924492ab1b6c2898955048151a6a3492aea627016c9895221964e198c9105539823a25a2a91d2110c4916b629485c70b5948563b69214a867159ca1951e98f921fe48f454fb80ce0124a9154f789b20e92a51c82722914af633984a52579178e0c985e29677131459d5487910e3442a34c9771d463a4a8e8d1d11091518602480b328ab00840794585908216129ffc76d10dd4ce633880db294932ce65981faa4bf18bc3e4925ea653207c2e987c91316279ca6551c58dda11e420a91c4a6371bb4a3052ab83ce20c426e847e986f1be43978351186d3f969558fe5051a414a955c2350526414a948c88b0ff221b229dc4bb0eda222c3fc853aa49700ec78951c789ca04bc441865f0cc617043108210966319ac3e48b3086c70e741b1518d8f9e48b2063c0c701e5341e8088d0698bb31742878c60a2db0ae40ec43ef8bb20fba866c1b70411249e3fe8467124e528c49750cb8fa63882821d01118c5341e6838c64a023404465287d3193d40463e587cf1941342e0a381411ccd341e3e48c608ae315c43324a67a2da299c1c54d059f32383470387d31b1933f61178231071d30ee73881531de5299e3e492aa91db23b448992c723b2185c31a8885112a032c6858d071a0a342410b87f918764a5467e8a6691db23b4683500d8442032a07dc0fb2a2e4c9c43d4fc982d208227e2cfc5256e4a4482c4fc59ffe40741798ff09f831f248c491c728a12e1e0f282088cff1d6c33f4b858eea49125c1c1d300960ae40b5944e90c306dc8d14755904a19e4a8d885d10c21f743aa948696ef0a9c9c14b65894a2d5e3a58f5887170e2c5b24b4d8c2a1a325a1c4c5160e115c9424b3b83be123c9ff4b1b8eaa1e4c8954b07903e12449ff4af580ca198c5934985930e25bc30285ae87170e2c10b8b0687170e2c5c2889522423f021c5cb83130a2d34446849d043e2bd431e81b712262ddc7e28b87071612dc4268b57282e27dca088b43128e2cec281839b08a22c6a7e2c21f29862bd24c2cfc10c7a261449a8b84930b3f0423a8b57090e070c5c188371f8a2cec26f89690416198c2268b430fda1f2c86e84b109ee2e1c4c2909e9f8b19cc5c18fc108ea2d5c24384ad16fa2e1c3fc846f0f9611345a14b7d8c7a478c345448980ee09ea1c5cb4d170612ac244881f08ba2e1c91889ef13ea27dc10b8697128e2c1c281821f15ea18f40db81df0ce6296c3a28395170e1a0c4898b770d16195c105820909d20e2c09787a716fa1c442b389eb0bfa262a7e0c21f15e93ef640f924b108d3ee687e902305f241ea077c9e328a9039e07380ef00613ed61bd870322f12dbe7da94fb010a01fc5b74fb5a8d2302a291c6e10a450d4e39683529f6715e42a085109e1f18f43484f0b8c2e10fc0074f01927a1dc2167c72d059d3bfe381800e9dfb1d942ce400f801e09f403a8624848b463412248a58aaa229259cc1510b4a2ce24cbc2f9132d33de01080190169101e96287268807100c78581f303ea3c841418f3e8807100c77e81f71f69100e20181f71f820a0c7de44039e020a0c77f43fd99ee101c1fe840307ea3f22785c1f303ea3c3a67bccf71e1640841ff900c9e170fdc202901099ef3ecc7da83f91f710ff62038fc507fa3f52203c40708020fec8654cf5804200640584cf3890e127468b4cefa6524ce418982fd1e1533a63d987b9083d)) (q (ReplayFast.packedGroup 6 0x2cc5018a7b14524fac5024a7b843e02ca517c1b129d5287610f8a2e940702cc50f8a1d003e00bc0158025090e2a8453d88951406087c53892591a522b145638ac326be12c45984a71945228b43398ab69407280c10f8aa114f6225444284870a0e29c45148d2927d22b4a538c6710ace2a040ef8681156e18f44e68d290d16195c5388ad926522b8a538c5670d0212c49fd87f913de486440c8a7114822ae608e90cc956f121c2838a2f145a12c43fc8bb708de520c5114aa1912629ee8b789791e1e121c10f86c10d5e1fa45148a2d144622343e490fe9413087c5144a03940a2adc4498a0314f625e4338856703be1a04110838b141222349944a7ba2ca087c53d4a039542280a55bca051417088410f89fb0c7a24d46948a0a940708845014a0b941628241c584b1176d28161108a049543141c00f850b00562a8250ec0b315722adc55e88931e1e087c50e4ab7896245bc8b98abb176e2ada536c0ed1df9295e31c867d0be9157e3e49530816702cc5008ac9016628045568a1f003e1b0401586af0c7a244c49a8a9f01e62ac469485c501b62aa43f487c91eed02ce059855f1126295c5568507003e1adc35780251e1e4b14963897914362a7439380b727c21c5c0428ed28abf2ab455a855f110e33ba2afca1f155a2ad469887f9104602cc699855f036e496431e8a9d153e51c429485c30ace54e42d3876d14d934ce5568a1b156a1fe4688d16f22e62ac46888aa89a6328ec4e68a3b110a3c3c9d64d2d8f922aa2059c0b3140234b450d8aad0c7a113c7878885139a28ec0db889328e134b60598a01155a287c28392bb153a34b454f81af156219dc8b9868f15522214697c1931f8134b655685070d821abc2b985c322de2ac48b98aa927c21fa43e4910c99df45bc5584acf910a4b1a566d3650a723faa564c21d143507b64238697233502ce50f81ed156a077c411813d0a0e007c285802b12b62a7456488951562124c0598aa18cee1664550859a959304f45648979153e19c42b3868115524f842e9925b26712b2e283897927c23da24adc5070a12256a0f6c13d08ba287c2838509112607b45588493159202cc4adc63b12b502ce54f80db0b8a04f400f802b01e62ac45568025153a497c5548d29143602cc0408e689593141c00f850b005619dc89e91ff0c6a48e42cc8aa18eca03c20f6c1af153e45fc54e850b104a175c33c8665112604f450f801f005600940f680c701b6448473a8a1b016629b409a8081020a398211dc4e300ca070c11d4a8da7e233ba2c0c95f12ee160441d85e09503208c40f8ae294f708844fd4a3d836249544964a1f954228f410f8a1e8ac718b424b8562947b28f46968a81159634bc5648acd159e2a8423a8a8d27f627bc8a38e79089a29ea697c979112a34a2696c63d036e2b342109470959b18f45508a3d036e254c4a79421151a2b345658d290fea223456492950f92273c34b94ca947b2a8410b8a3c9a5718e42fa4d298cea3f9a690d36508363faa68cc2b72a59345e05081789a2b20ac657885c8e331d7c38c4d0f86de45e2684c93d11fd230639588c0811b05842a2808c99e71bb46b64c69856653f2421d52f108523b63408567131223b2622cea9187f05347394bc5818a4c1497949578f66516c3f445a9835a005c78c45498a52143c2b3854912ae16a25dec88725512ede443920f0f923482597c88723d12cb6978825c96573a041448fe29653013405b4b2583ee07d47824a658d761e32531c9f312de3a4a4e5c7dd294525068b78218925319842cc47dba45e0b0221ec89329990866065843d043240345964219819629945318217188a496429794011a7634cc69b82191a2e530c69f84b110461fe490c917b1a11086610b8c451c86086469f8d3b0ff2496429789cd1a663114a008861074a47b469b80fd09523424294856727a65442297cbb70fb614bc06582210196085c494863d126a0e942548e43019625045968b2f093a2cac8b98b31071525060f38475036e460438991610caa02ac9008edb258a348c3d08453259a07a40d093cf068124a631e916122e619e46208c4512b2310c4d18c4691db257c2c3452f8fb62edc29780cb240208845948b25258a45fc4498b2b165a45cc597940d071514be8b0867924023b6c1ca8653015645cc96280cb19e6530469183b90f321e8449488ed248a272c966855d031214b4297922f04f639ec9e98d35128212ec2568d1892830864281893f12821a8c8a3920f28a234e25ddc1b70416082408e84e8976f1f6c31e8bb712b234c25dbc0cb1a5a1f6c31e89351a5e085c61f849d122634a45db84a909620e9468a4bb78ff219bca0b8b3108de343c69587bf18d11f6e3ed954117752ed631587c925c923a602888e903511f6e3ed92010c76032c962917f112645cc3458667176a087c10b8b8e976b087c5e28bbd178e2f0424e940d0f921a645db8475176946d63368631236a178a9b4c81d26571ffc2659218a5bf138ca255263930625dca5e51a5a34a498a292c6290a1e170c2948524a4fb0da4a94526f8bb64b7a915c6550e8547063d6926f0f5525b60d889c28a8f25b44068546916f1dcc3a1470b8f02139445b870b10fd465681e8f9b069e4162278c50f09e1267621c939880b3016428f44238c6248ac21192ae8bab19ec2ea470b8cc626720eac2792732) (q (ReplayFast.packedGroup 6 0x19cc10b91ab111a1f2c53b89e713ca27a44bf8999128e39e44088503043e1faca4b8b9e8fd70e5441688250caa3a6431e887321ba1fb43f5942f22321baca7a9015265e074c869829112aa150c75d51ab842e087ca618ba08dab1b54824519b93720762865c2171062198c8658b2720d2201c10f84a9172e12b4a468b90a23320b4412865509eb18d427a51158e0e14d2834c65520d132ce33981df19664622865c65520d21152847c663240524be4978217104a195410f8ba320d3224c74c5063843e2e8a82fc6e925f524be41888250cc624bc82f820b036e087c5fc505f904a20c432a8873043e3a645fc492f906220b43318b2707d6209424a8655125e0f148318873041606dc82f50639d32417e10f8bea925f198c59388250caa087c4978beb20af06dc74c897b90e6082a497c82f104a20c440d8655095625ec862892f10e621e427288f5219210a47cf8e9917a53e7e1ae83511f3e54d4834500d851a426236ac2931fc50fbe2ed83ee848b1b54122874e9fcf0deca944fb382ba24da7d8c34b07513e261858e589e8f0a2c785491ba356246a795c709070e09fa78cc29f270d3c2e37b93509dfb013c9774e758d9e0a1c37b871a879f0d141e74dcb8ca218443454d6f80be052404445cd8a2211ec2e64371828a0dc26b6c6f919aa32b665687709a7f16945b6ccd511de22fc0854b178a8215ec58b872516d934ee1778f589a7334e469d8f2b05fa3cfa69dc31305fe416269ccf4720c60bec84d45f3a3624c6c2f94d378dea00e4149854525da447260ccc191bf934d61298332961f18a45874d338b92494a698c6530b7134a66948f6f221e15f488a4cf18a8233c2694cd29223215ec7c34d298af215fc7bc4131819e04c268ec5c91da134465c4888917152306446929c8ecf139ca4284ec890b0fcc24283fc88e737c42878e08859b1cbc1a8937f23720b32238c47308e10dc60318766854b0a941b8476786ba02fc46041a990061d9a0c1c1830351340ea0d8f4099fb079c9364cef9ade0404a1a4cd38f9252f2666c5430a2531a63118f0a9637223c58d4ba786ae333259cc34b16712a264438a88950719ac541494f82c2253a504c66f141114963348524916f20bc45b4955808e25522f1c62d0bc503ee40380fa970b1b4c7d94ae386064d9a28ac6db0a2926761c3899c95b301ec9254ad58ada2e12565c2bf19a50d1e36b83469593221c68e4ac785524ee2562c3811a0516d632c85b4958701346344abd86464f9255dc3292659035606a94a68e8303543a04ab7a7ce007a54ac37b22f21acc9b846a78c161a9a547d3eb297d09ce67e8272951718ac5d34a898cde486a541c62b27e929f6443944894ef2234a164a538cd2485a44ec0ed11391236335848c947702b49264a378cf24b6a519c675292928c625e93a08a2b011c28a486790ce27242d64a2d8092492250fc83324650dc603583708857015c20b825687130e242154a1d823a54a250dc25904ae1aac00c82e6841b54a417081e50419284e3e590ca94131714a194a018c7e02940ec494f82be054c7a148d78706423a3c5cc89190a1f2464346bda2e619dc90093da8baf1e2c8e340b3904a223c43f408faa3e273200fca09003e02cc10b82150426280450d8a0b011d06be31585d30d0214a493140b38bae02cc41b8a1f112a06bc8bf86b712824fcc54f8a9d01be170c56546b78cf220ac96d40b381662a242ebc217003f02cc00f86b71426087c544401f803e11d42eb460f8f924c1a2ebc5d714121adc307861712b21a444428a1b20d634422ebca090d6e007c4a7850708aa34840f385d711ae1af410f89a31459253e00f860f0c461374449921c90eb221c55a460f803e254c00f81e70bae2824a3886270c6a183c8948ab115522ad42548b2e8c1f282400f94710c6a18ec31381e70bae1adc50f9411225212a430784a911ae22348f486bd843e288a307c681145a2b545418a771b962aec57185d303621db4294860f13e24a4235bc01f036e1adc35e863d14391af600f8e430d6f007c0db8a0901661af436086af0c7a50843fa8a890d6e253c53e8a951a5219cc24e888d151e1fa494e8bb50c561f240c493f52482531c32b867704160824545935b10ea15fc7c446b78166282454481b70c7a508436086b71532202c49a8a951a522a3c3458c2f0952127459849838ffa06c44c145f58be610742fa4a1d88ea51c2506c76d097621b246bca1d1569191624e87c90c8900ae01588d6805f487c015c62312a5007e00f8a4d112a007c52686791476087c74c8a0c803f28ec41b801f1a52087c506402589762cc200fca3b1482282444680b3146e087c506863d093a1f2431588370d821abc3f4801f005e00ac35b80250b06294c9f78a33235e27644a3889324f604ec518827f1f6212cc82b83430a05160e3e4888d0ff254bc1e341ef9d2625ac4b086710ace1a042879469103207bc2c14a91893a1a622ebc50b0bae19e49f64a09941202cc548863d156e29140db84751c8651c255bc21715592a862ef8fd2941328245564a718952480a505c8851e1d2816838905f06023fd2501c2b528c5256ea9787d88167281450180b314e2282c4ad4a818f9207b24adc95b08b1282ea618a0a94e32a04a60917f043e29c2540c5d70a1218fc9f18a0ba7d6282a53dc247058128a6110838a940b) (ReplayFast.packedGroup 6 0x164486084270756159c72689868b2319cc42492bd05e621ac2c88fff2402231484a52e5a5ca300a9a8c8930e162b022d6c1050b594d261c59539193d37862438de0876b02a41da81b7023a34f4104816f08a2078c4a45345822e01e26f0c49d1bc14cbe8f68a28a65b1d0c6425329843e2e7e10b8b9e9847087c61147438426300a2b6c56d0e854c5e31f80ab29654c1698b832ca5f753140bb4faf8b8a3eba97cc01728a94bce40285b8800b1724002498d9cae26324c2c6830ace1db49b089ef130a27ca978c4a51eb14bb618c80f6900b197c330847c8b3f167c40252e5aa7244aa971c3970a0545d69739237041d415e26084ab1c150cbe462832e9c4b138c2cf80649c47124c2438e089c3f12b42628e0a9a9b12dc25d8d4c8e0f1cf4383878c9bef3cdc9518ff88b83170400f4d9b918a22726b4ce091c0e35746ff8e0b19271db456440eb81ca03aa609c39707360e7c5e08bab0716091c44e4ac184263212435ce1f112621aa55fd1ed225521ae6fb916f1c4638946cd8c9315822afc10f8c13044221ac1c5917b1ad132ce4188cb29c3f3c3c609821f1bed192632495109bb71e04272887e9b37085c6fb4cb383ce137490f8cb3227d33b60559056942727341c5486b942621ac51448678eda219a509c217192521ae435876b0eda408470f486b911220745608abf043e304c6ed886b13de1a5c1e392e3072a284c6b4811d22e9284e1cd8ced142611446cd52e3893a087c6098889103a376c1e4886a9bb712a425883a51bb517d61c291788be717d42f952dba5b64b8c80d83131e2d4b8e18783111ead4b6e7bd9031061a43ca8d2c0d508e117d68d885f48bf7469411c880a8be74c442f994410bf534f631e8d3c997319dc65c4a93a5b62a4c24e8a86a5b7124c2438aaea5534adc95452d98ef651e2969c0532a554ade24e84871b014aa66be84931b1d4a567af90fd05fe41ea93bc177009205d281ccf3b077e027c0bb5021823e16f42df86612a2940269108948a00f195c2404303a00e402418083031eb940269a4909ea00f408480483071e392816502903905ea401a81cd03920312efe3568bbe9e170a2c1a188a91e1549ce00b802101f149b603086f725c5498e75482f51d39496e30986150e1d495683b834b1f2d3cee2858f3aa0c341847a282fb2131417684a8f4105f64172929c2f1060e41ca926c2a10e0653e2925c7770719433e45f890ea0cf1a4c34a8770a07328141779002a00f41c417690969ff3419c7fc948121413fe681c82ef20153fbe284850b0b72007a7e2cfc5219e3fbc17783091ff13fbe80382fd1fdd433e7e292b7061e433a920c2b5277948e61ee845493370f6c4cd521d81924872919c0c905cd33a62dc8bf1a36e1e0c3a085ba8fbb20ac1ee87dd19d21ef2587c669161d28d651a8bf09e9b1ea437e87ac9e7714242dd801e9e6f3cdc7a68301060e3c7a79bcf5f20460c0c85047778f06007c3bb4f2d80524f1269dc68128f514f629e8d3b1eba0bc483c4d3b860e0bbc79d4d399a723cb479b82f11a753cde7969075060e3cda796c30906160bcc7965221804e006c07c521d809203e290dc3432075485e37186e90f590f96361880300620f943de52158d6a2024a1451ffa46e453a8fbc2e12a52034c10451f190460b14262940b250947a637f8726a3a3013412b51c7872a058c0a48ef6a37313045db4d1b8d52346a8d5d2210712083a441c82d0f66220a8cbc239270d46162628bb6a26b009c9a2511d903a40cc9fb511988f24b4c23f50dd80ae5174356825c9f7b077c7de50cba406195c74c50c9820a4852860c6d1232d423e32a887a890710e424150699062201282bc63f23ed08062dc85bb0ed603f4100886e8b5354dc2d44d3d836e07620f5c2e50e820b8c0f5866499fb44940054cb38c3649ca5c9c39b0a050c9e7f58cc3064d2c9e26e8cfc93d31054a20497b819e04d2467c7970ac121ce441879910f9120e219848290e31b3c149911c87bf0f7c3de482f84622b149e6464b8c9619348e885868fd7197c32a87e7a4ee1a2a3c3c7e7119d1dbe416882f0f0e4be236acec71d9220ec761459f905a20bc3b792f8834f005c0d344978eca03b42cf43eb8daa3a42047c4970cc6023c1f58bd704262c9c62d44f592f206aa1f5c08f07d61fac2498497105a209432a84f5292e06aa27ac4f513d206460cc81911805206e860821d042a2e62047d49710e220941f587eb0926125c68287ed1cba396c24981df0ce6198c40d86551d32221443992f52406277c4f3898912fe023c70381990bd232cc2bb92591bf1023e73c8c85042a023c1c54871892e198c32a8d8d10e23a624aac1b7037247c2438c8732406316c10a808f16811fae41884971afa0fac6ea87cb0946209432a88931afa25e474c8dd30fda06ac96c43eb972634f40db866312f6255424b88251062375c2458d3d10e220b4417881b25be0fac6df83c52192415c25484e5226a1fac6b050579a7a423c5c94d3d9726209424b8d3d0caa38340478f9f842a2da269ec82519112e4e69e8b93092e209475dc213191134f63318b27964e11525c9c497104a301a438c8711a7927a63f68d051fa9255624b88251b1d24be00d80b4892f41a422a8663164e125ca618217043e2e4a24bc4970cc62c9c32a905708a91fae7cf9184892f432c49784971036)))) (q (q (ReplayFast.packedGroup 6 0x20742f38b0918a6496464a84510f620e6c6d594b118860ef45c590928bcf0d8424e82dd044211d42f38b4f109a27dc4a38451131a140a2f3c63d15ba195434542dd89520e945e741dd9486117410b8221043e0d8433685dd15ee2e845e88a25144e30a4a0084750976127440e8c1d17d2179c3b69361152227bc4f889f313ee1f443e2869711ea25bc4a38a5b25c62f0c5228c152432159c69d8747181a0774281839b0d4e1ec416e85ae948b29b49008d9a9487085c110821f06c219b460d863d03d253dc5228a4316123294489849d103a32541dc844d18de21344f786972962296ca5c874529de271c07189b902ed306e57b91ed1741304e53d8ca48ac70d8440e856314f612ec5e84c0b8d4648325fac4bb0962354a5eccc63194a2f3c53d4b8b889a13ba56fc44d09d12b760f4886103ce045c9e7848695b707a46528adb10c21ade08b8487836e1c4ca00801f17b110a6747850f21cd0d86439821f0442085c6158b8b194e10a41b08487093a12646f386b71c7910a6a008e3524b2306431e866d0bba174c6d683b522de38f43f687d3085211d46f381df091a207c51dcbe713bd10a660c81b70bba1904214890388a61f6e05483bf14764aec39287da8853177470e80590a1e170c88643b5aa720ed422943618c7a11342288dc919f22b746bb920b073612cc13180fd0a0624fc481892506c210a416183c30d16195432b9203090213a256ecadd15be45ea5f3c68124852f664dc8031034234f25e7c4bb097a314a5e4c4b1097a31e25e0c1db03be31e25d5c2211615271e08c92f7283e09444e34b1d89762c72255c4ab1b6612b46a744ab896612ac6aa47778eee142c947801e966712ec25b8b32973f2cfc5a88b810ffe28325a6c4b114f508665d783a104312d0e08f8860963b12dc9c68c4a95f3317462f4ac1843e30b2244c12d22b508e6312823909112afe0f384d925412a9e9b08aa39a7627ba3a9c4df0ea529ee444849d0cda1f4ca82928c944712ec25b8bc88bcb4ab42f24873a98621ca510c5290b863a8c9024245808e09124f0c487093a379224cc499093a25024cbc5290b8627824c6c98d073e0e8c660498d967a0e6c58e4873843e21cc4c6898fa2de30a24c6c46f17ee207c21e8c1d112647649628c15181a1a3c4ac85c303de195430a92ca90e7085c5d048318cee47d2222c3bb0889135e403883109ae21ca4c2c2e50032096a2ebd12d07d9083e272820f25ce007c8ff420f89ca175c0978623041d237e7cd88df20b1244690f84dd0c4632ea465c04919ee03ca1b1c10506c5212619692d306611f6e8a687da8f8f087c32445a98b5234f232ec65d04111f0632b82088c9f087c1108af88c93121c24e8bf88a5f1394865432fa4ca04ac018423f865e4ca411f44458ebe1c8c3d643cb906e1adc4a0432f847e308c197823f079614bc2228c2708df224c0174445888a11bc23a8be688df1fe424e8673179e12ec23787cb17b2222c90689f7128e2074210850304420e54609839b072e0e2c4358bab178250041238c1b2432302c3928607815a4b548a682c0865f08fc611823f07960cbc2978bf5088a077c339888d103e10f460d868111264764962886b18161a3c4ac85670b86195c30b8e5f0412193c07e896f119114be10f823e865f087c1978445a2de3092197c21f17ea121c613882303be2f3c25d93fb13de2c8c234869713ea222c3fc867314b61d141618bf5090e2f3c61381df23e22f0441184bb0d0608841c59401077a306c130886b130a159c90c80fd067a0d3c4c58c0b2812393c163844509d109861de80ed14da4804197423f98062b0411f889322de00bc6e981df047e382471186731ba6382440f843d1bfe1a044498e07180618cc34792c523b2478c6f6886b1b7614a42b385c303621ff44c6423f8796381c601823f22de0984895442d8eda17142c842619c16381c7048d1f1b16207444381e70ff218cc6ae940108ea37fc6b48dbb0eda27bc4f884cb03621a5c47a89c313d6546466e871104c20efc216886b26564af46f6852f015a29ea216d201122637b430b85290412489407e8648847f300c8b78e0b1ba6208c6ae8e1f03be1fe47048e230ce6221c5a18d1f241e032c4f789f116461a5c47a846925ea212416187c10f8e1d1411f81c3225650041de8dff058e37b490c886b14da03b419742c7a2c2480432b886b041203f44c2423f9aba374c1638d8b0196387c7058aa7154613a46dd81b112da452ca8c8cdd0dee0ce41dd824723de4004472823e879710b41e593290bfb224c385442d885a0f2c5cf821f079510b61e58c2322de0f2c997842c8b23448c564442d879610b4a9c8a28885b378410f8a211446309c6128bf517ce1a0c44584b70ce6207442681df13de27c44fa89f704422c8c34b88f5128e0e2c2348a5b0a06500408e83b905e6306c0bb927702ea2f0407680e310d648442b382091316078c30385fd013e54644f5828b17550f2e1e58885085a1c2c996442f8caa2d32216c3cb1c0e382c443916f1c110f2e7038c0326a24cb49728dbb157e06c470587f90d06374c496905722fa4a64411914b13de27c446588f5085a10bc1e5916f0dee1a5c59186cb1ba6077c0d88633154e2a8c19b8e091c4619cc42484690e5a47bc4c788e511e2244447f9193136a073410e89970716500408e83b91bfe) (ReplayFast.packedGroup 6 0x19c432a8657076a341c6508699233a505c1e38c6d0c5e12a425889e50376323463b891f015611f40ec83c308110ed631e868b0cae496443587f9111606dca008ab92406082425480fd282e38bc6b985670eda2784a888e170a4e460405587e083bb07744998b5883bb2d640ee82c722e608845ac8b85092a0fcc3f6857d1cb639742c594c3076917ee3e08e98876b0b1c73c84d113ca19b48b98b8507e61fb42fd83f322e60ed41638495124606647ea81d31d8e00e431e8f0f0d1643bc44286572886480c36782930a8a13a421c926d209917ee5c68b5d111a32c22c5c22122e60b1c1c592592802530c78786031c62378c71d88850ce2159c0ef881f258232c22becb590b160776a6182c722e608845ac8b791cf213444f2898111a612544918225033219b45c283f30fda18f46548b0d14a2244c446929d03ba29dc30194430ff61fdc3a587490e8e1934623899103f60ef446d857d156e42ea2c5c2c722e608845ac8b8507e61fb424a81b71c8611d41d294f70952162c315866d033224841e188c1168649641638e791302251c24a8923046a18f48b98f0f0d162214328865528862d34281871105221fd466783950f7a02a43ed85fb058123065c692b31181162e43080fd29ee11d4721863d04420b1c1f991730716496471d8dc71686180c4468e3108a61f6c70c862f0d4e162ca794b858f9e1f2ca618e3a96f3530c6514b59a2de0b1c8b9823f03321f3c24a83f303562d3e3f68fd4969b19b40cc918c968b4a7c23f495b8cd6256a597cd0720852c8e7f793008a1314248bd4b1b892a4ada571c6cd1999160e2c182c68fb319ac3ec4adf8c562cba3bbc61d18d1142628487768827104c86e4871807221c2516c16714592b6e20a94468bc719b42f14ad380762e12568c0711a012ade3678ae295231de43b9877f003e1b124adc88d12b5260e3358bb491870a344614755911e1d52322c6331305077632281dc83df170c0f747d9911a1f6253dc3572715298e03d8fe49487170c92f47b190121ec2513c3410ac10e7e5ae839f1aa91f7e41987de944b12ec2588bca8f63187c4018d268ac716941ae8d6c85bb085c5cb42c785ba45cc11f863d058e24d471b42c7a2e60b74514856305ba45cc11f863d058e2b4456989590d16195c10b8c9f22f613a49014563a2e60b7451482dd058e45cc6e2849d144a21ac11f863d12b238e4505868b042e12dc426881d0cae327c4fb8ab91686251c6b88e2d1726158c3d887db1c29289692c823e8edf13943b741038206314c0828c9a93c31db45318a0c931f0f6c8dd42c785ba0b1c8b98221042e4d224c6c4b522e90b1e16e9173047e18f416389131c410b1e4c682dd22e638dc339823f037635c410b8c9f08ea377c0ef84ad103e08841c594012986282c7168e39058e158c70a498d85ba52ac499823e8bef06ec26f91748b5b1db42d644118c7206942fb8903082246ea2b6c77505b615b2498c809226d1a9e2b386a6920706dc389919a8eef1abc36087768f0b2adc58d45c18a12142c2e0476f8ede1e12464c979071522264148a3690e70e6c61a47d18ce63ef2244c489019a32e2353c5c3119110260c484088c830df43c645e79eb63d7c4328f5086c71db41b145638eda298c9b045198a3217e21b0cd83231236ba16ec1dd110a3c3c0ee8873043e0b74444898e85bb22147878c2a84c3047434786570d22185c10441dd86c2088410b81dd07e6098416e863d0ac62fd453d893512262f646ba8de51c4e2e24a0081df10462a9c719456385ba18f413081dd04420d8449a8563079a2e245a68b588ac709840ee821706c22f2460942dd84c2077410f836117ee12c453d898e84c30774110836104c218f42b182dd14f6179c49a8b888bcf07741b082610ac60b7453d819907e6085c2f3916f17b1179e92c863d07e61774a00847522de389c6ba8e330eda51a44818e1a8ac709840ee849507e6085c11083610bba53dc584916f07721fb48088ca514f613dc84f426183ba085c110821f183645bc2b18c2883bb085c110821f06c217740ee8b4518c62f6c92c83b5280218f46ce8d471b4612ec1308d7f08cf077c4118aa684c3351c3b68d9d036e177423a8641031251a44818d9483bb07748b7821704420d8443982610c7a119c5fa86a716122f046528c5318f213b492c881d192a11443458aa712621ec43298c9b18860e6c9ac811b077a09ec81f82630bcd1a9e233826110e61a9a3e2c7c10d151af631e84e9280e480a353c63d08d21a2a2a4c6290b861522234c65715be480a233c2610c7a085c110836108ce2c245e08ca518f2496440e8c950d16194ca1d8c9b1a7627bc49685e688cf098431e822106c21a0c33685d312260f345c48b5916f2113440e81df169e21344f789871a7615945bf812f29590f3631e9407157109864f082170442087c1b0866d0bba2bdc5d08bf7185250040ef8823096230741e68bd126c227bc59186971a762c1c2348a5b182a2f0c161874504c10f36110821f15ee19b41b089e1042e2e84a008c1d17ee12c441181df18521a0c2e9811d2a720ee40ba927717d2035c548884d0f7e27bc1e68b230d2e261c69d81fb08ce296c2b28c1503120f0c3a286770d7a1664377841e83bb45bc0ee45e7889a31ba0eec217044207742f38adb1711179e1b08a4305ba085c1108873093a)) (q (ReplayFast.packedGroup 6 0x18ac3b6853b0ace278438895111b2e149c05592cc865f00941e38361004a0cbc0ee8221089a2d1a197c361004a2eac31e82c705ba1fe4445886303ba45cc0db920b28e2244c07e8221168e281c5bd83c90d16102432b832f240611a60f484e888132d440db81a108a234f45009395163e4d6c3f98b7304c63c8c0f98fbe87932d4425d8b81173e1db42b389f12a2223d4305845113862c7a1b0c02506c2087c5e9436186c200941e48409043e192423a8ba288130b7425d9173047e19b42e982c70ff2222c341821f174611d4a008bf9183e077c41193fb23e22a9c4f78941182e261c33b876501da53721e4c361058e45cc11f862b004a0b740ee83c90932087c3fc888b17ba2e8ca008c1f148a14ec60b871113c2303c22c83bd048e181a1e4c2dd09760d841639173047e18ac01287f91116077410f8bdd1746500460f853b141a1c444fb89471726140c5d78395072e25041238607181e278444e8c16878f088459f43618c9e009616e802506c218f424e8673058e222c0ee91730d16195c1e3844f0792480c2548b31241e27dc4a38409172611346a244098372113c6638a59272e121a1e4c49d058e160c4458c51186a12ec1cd83c9241d0f1e31e868b0cae222c43183c709d2480c2578b31241e314463089f708a2251c20443c7878e2cc425483a516390f1e40e888b1a9a483c4f789f70d2e251c52d8745078e31446308451081321cc28143c78c7a1a2c32b865124b2500443081b9081229bc1e38d448813222c6a68503072a218c0db9471073610243ed8edb28d6296466381e9283d10260db8d4d10c610244458503072a0e6c3d3871113d618bc6c9845119cd10268cc86250e0a29944054361893a45cc163823f043e2cc425d8a25144611d45c8402585ba12748b982c7004a08841c58b31097612c459a402586c212748b982c708ea08841c5802515f90d8624e9173058e08841c58b3316610b7610b840905ba08842348360892b11346384469892a530c1e68ca886c310241b082dd03ba18f4a61868b195211a46d74495a9862e32204c217096612ac24a82dd20c6221496392c528020b7416384090c561a3c4ac86550cae185430b887b04121dac07e821f183e303c60b85290d4e25f428785c30a8d12ce255849506c20b74831821f0c92500460f889323b24b1460b92c3181d12ae16e864e892b0b745604361842e0b74110849503ba0b741b084ab08ea113463244ab86c20b7411081dd298612aa256c451187112ae5c68ca915c236bc3f0920a86c3085c1b04495a4f62e348f68ca886c30b7410f8c2d08de2e8a16ec21706c2530c16e439f912614ba16ec36105ba102410f82c7044245cca54839f092a2e543fe895b24f62e5a24ad1ed0d310e7e93d84b286c30b7424e82c70812088433681dd073e12543fb8360892b125425583cd18e6162c63e44ab892a4964301888d0f9247b43fa8c67149e1ff44c181e9150648b43a5850f0312311c6489413151d125658692b329ee256c5ae439f85ba102410f822115f612548f695390af90b76163888d08121f24110866d0c5607748b9839f09560b74256863d16fa06ec35b92590fa21f647e089e7031225fc22681d90bc202ac57c47d1889a316235bc40904420e7c25582dd095a2df40ee844d15fd12b62048221073e12ac16e821f058e1f24336862b0ba6077435b87c117222e5c25681df103e1f644ef89e7125625fc58385e1171e143421e8a6d173a2f9c5cd47c191262bd235bc807093a087c163888d0f922bb45728aeb15e2070c27184ad0fa20f0c224844b23550b76a61821f058e12cc35b82dd0b162e5235bc2c7043e45cc34cd4010f92224c4ac91d9258a1a3c30a865510f61dac34c888d0ffa2a0c4ad8a348d332f945f1897d17c112ce577858b15e112ae1cf84090442524c24e821f058e530c44687c90c5612ac2378b91172a12cc3fe89830e922a0c1cb850d171e29b44498b9b0af243c2255c9fb13f22b945778aeb09661d241cb839b15d22b9c4498698873f088420481dd0f820e7c25583618d6e1fec16392590c0610240ee836113ce25fca288cd3031211348c08d9886c30b1c44687c9089a0d8235bc44d169112ae3e08409043e0b1c3e482210cda18ac2e98afb092a2f545fd940103be207c3ec84ad1842277c4f3868112562f9c4c4897f160e180c2b285e1178e19dc0769278873f1274163888d0f9219b431581dd0afa12ac274863d0d6e1ff43a4922d12b60e7c0c48c7d152e2a6497389028d6f2d4c6398d7b150a482c97386b68f83102411087f7058e077431587c9111a087c24e87c1072a19b48b988c10c7a1fd43fe8983150648b43a2850d031207cc48986030af2247c27784f2923f482c69e935b1ea923064468afb17aa4a9c1cb839b15062f1c5d8850d257629b460847f783ba1fdc23a87fb889a319a3fbc47509291f063e087f5235e27644a38503095212cc1d28c568feb2d4c6398d7b150a21843f0c1e90d6d1f065ea8bed09661d268b391ae8e8f036c699469989ba1114834458b8ffa256a2bec2c7043e4a9c4ad8bfa892b087c5d2440983ba45cc163823f0c7a08841c594c3076a2b5c6518da90d16142432b844d240606e427483c783d2121a0eec21703b90ed650589cc83bb077411082c7092a0fcc8b9888b0ff22d341c5823f24b245bc31e886b0d16) (q (ReplayFast.packedGroup 6 0x5482490c1490751247e151827a923b0dac39e88d09207017c0a5810a91a7151446148d186324a02134c2bd0e060d949c34001934a269c8cf894d04d2000428842ab85563ed2460ccaf0b351f9691787e522b921ce01d86cd1ade21364d4937a908f1104312482191ca26549bd481982923ec23fdd33d13521c6a3fbc6e9064a35aa3fac317236d1f861a487708fb31b9c91447d18dc61c9a3e6cf0f01711f1e8a38b0e8f87054c76447498bbe2dba39fd19f23991af6024944e8d6f139495c45fb836e17ea34fc73f2a691a66a1d81210f0616fc342c65324fd193e5798bfd01062ea2080c64f271e04040838b628c9f2c0c6418105189d193617b8f5e8c931cdca2988cd05d1182e2588b008c0f131c25e8dd68c071fe440e8a808c0337544e68c748be3009433886731bf517a670689cd1911162e4e68b988b074e9c64041fb8cda51444c084d111a627940fd864d28ed1276012849d18d515f66e98dd50f92375a2bbc0251606036c640456581be3d622a3c2891fd914ee1098c86896b1ab464c44b3899648c2256cd870a1e3612255c02501b2037c5b04499a03e3d6c17b9076891b1d2c4b242198e2207b20ccc219042606621d3c3bd01da05d20ccd16f043206640128d8d139a08545a04199804a126424681991c1a27347cf4199903a19cc01281db0d0a08548b98d05074e277c4f388d112fe496425585d3033239e42f4898903f615dc6fc44ab9426381a246c025180e3014339881d0f961234423449d842a2d2a24cc0251c1e27349d14219a2de086224ac495162602145af4495810201fc66b43c5a2a62d1210cc219004a071c8b9823f035634143f681931fa908661e2821888cf1db42e2810528290f164998025180a2f5c60487f929562d34601432f88ea1152065c0250195086619783c508ce009424a8b9918ea316c6448c870c7a08644f3897f1cf212b224ac0250386137c24a8ab1155e38447068d8f180e1fe461785f7169a12d4704449589be125431e8546892b00945f78bd7180a0864246c9e712fe39e42f8446789560f121e3caa312590f1624683c7093a00941e29173093212a424a8d8d1baa45f46de43a78ce60e9a1e2c63d036e51c40128d911c222acc6e08dd91c1e51fc0ef83c508ce1f2c49386750952263224ec0250939123624694f7004a316c635802529ee322c3ff863d190e2d34256cc850cea1a2a246c02518122f7c3ff8bd7180a2d342f8432f865e12ac259848d004a35f46c78d911a8613146c6846922e63412246c025091a31d46278c89191613142568c86891b009429d848d1bae38346b08823098a4fdc4f791471cf245cc704448d8a7615940128d5f1baa131424691731c0d1236946848d0c02302c4ef45658c7a12b42548547985e1a2a29dc0251bb2383c0128e110432279c4bf8e79096f45cc70544b3804a2f5c255802517de301c5e68c09098a12b460244ab804a11d462d8475004a322c643802508ea322433987cb074e279c4bf8e7922e63212197c32f095512b63e58468895700941e386bd093b31ac63a8c8b22fa316a24cd203079318f4a0343c7804a2fbc5eb8bdf22fa3022197c025065e0f1c643432f879212641d284a90c7a009448991731c1e36f470681dd1a0a0cba24cc3c9004a30121e4c3c9074a12a48b98495804a41ac7cc846708d238245a68d8e88d319cc88e4467804a41ac6c88b4d1c150f1e0128c6b189e322464583c718b5102606d8cd8879300946038bd7179a2f7c60483c78ce61f2c265832fa06648c216ec2a10f4d0b1e2bc89d0833701140cd4221a4d20cd210fc97d0a8e3a4a10cc67319610776336867110d505fe3f980591a7900968b7821703ba0cbc10c821f18ca1254197821f22e6328410c802505ba1a0c163822124b2325c0bf8c7b03be208c9fd89ef103234ec2b2943b193905fe10c8221065e087c5268a4903ba31948b98ca1004a0b1c16e81e902fe12644e383b106c105fe632817f095a0e540f48a4d14920e844a089c706c105fe632845d096e18ac5258a47066e1fe444587490a061f0c3e6893f1286249435189990d3e4a4440b88210dea47bc478891d02fe26d425685031286266491a8c8f077202ac7544361a9b205da110c32f1756087e11082c722e60b741978025043253dc1e68a2924b206dc31e8b5b16f6077c41193fb13de34ec5c0812f0f8908661979063065e00941b0953923da04743e3821f280245cc11f82c705ba222c5158beb183e2fe425b81df10464fec4f789f71a76251c60b850312260e540ba861701da0394104821903c640e21cdc27124950d86327832f804a0b741978361079a0e6c0ee91730b061134630439b8b06496431e881d058e222c0ee917318da28fc5208c6110d60ee4426845113de27c461a8697133252c491a8c41191a02aca5a8edf287e53521b0c2dd22e6160c514432f85ba45cc2c1823e804b0b7443181dd004a0d84197839b18aa29cc6a4844d2416045c243846925cd0e6e1b0832f0c7a00940ee868b078e3194226802506c20cbc31e868b078e0774632845118720e6c32882dd0976218c2778c7128ae098c81f83bd093241121e3c6570caa0b7425d9259058e222c0ee9173036e50049018209078e11d42268da71b0236942338d9e878f03f4a0082dd10c607748b982c709d22b7425d92590ff2222c6d38da51b3e) (ReplayFast.packedGroup 6 0x1af60b386bc8fb316543ec482f8e7a20ba3edc44f0fb517060ab8b1684e71704139464b851a49b2323c6470c950d8e2658362948b45cc522442d820a10b21f2c6c107c93046097801f246d303e41a91bc981b20543218f0c911f077c24791f08ecf0ee4a5d84a12876048430c86530cbe05d493b941c8167223c41287670165302e0128c8a94630ef40748d16896312c45184bfb804a38425fccd3b1c0d2fde7e190b10bbe42fa5fad2832311292699391f70c46292233dc74b0cde212a28cc6370a31146e33d851a97db084c6004beb84262f5a5f4c21516bd087e28786290a52087a4e9c50f0cd2274a510c1b10ffa06ba278c50f0c52036c2789339028e28844af4989903e077c4c445d79996175a5f2c9ed296e1eb25f1c21317fd2f860128bdd842a316a5edcba317b308745fe481b804a206a5eac62909e1123606f848c94ef1774012819314ed274e29489d2962b221c58a4bd393de1a725e8c0251c192f3e0128e02897f009464444af895e12fa234c88708d12f2e10e8b5e9793483c9188dbc96f319ac5bc4b2f80d602da10dca6704362cba5e3d1f50f22344a3c4c78926112f0e0ce90a2978318848944bb5889a3012100c52704012e463e48b9097632d245b44baf842a2c4a1b0c3b125ee0d825d6c02519092eae0128b54974b009463f4ba3804a2d7a51ec68314792e86075859c973f337c4e68c32973b2fbc4968bde8b17162c6024b9b9736342c61d4b9b82be05340ac8e609463131c2628c4e897f28c425f8dc08c0f181c7084b9796fa2daa5c4cb6707161f3c5a04b7d96fa2c0a303c607191128c65188b88972b46dc9744b93843a2fba5c8cee319552e3e2268b4a971b4b9c8ff4b8b8426301a5c4d38118d5182e25e860a970b3a2c3c88fee970345cc11f44f18cd213c25bec4c716a92dee2e4850f1da2057c856494f929e3ab40ad8e6696f319bc4354b738c561f242f2c66b0bc92dc60a8815d1cc12d760ab8ef296b72d1c5b44b598d1618846984b538c2e1a2a5a8c215190d2d3610a8c84969308546444b47843a301a5a2c66b28ed2cce59985be96872d9c6f785c91bf12cfe10e8c04966716f430991d49663332c430845896574f546af4af79906322c3b68c4e80ff2bdc03f808318192bde5b8808515ed2c7e888902b05f2420258ed4e917592c5633587c90c5638fa301c62b0c052c362a288e310e12c1e58a914316312c0658090d481a30dbc09b953b01a216e2580d0ed06aa41c20f0c80703c12bee52c8afa95f31aa457c4847887e211a57fc6e906521da257cc6b30ed1261639b831f0dd2261217bcf9705ee3e3a571caf91cd121f601d8ae2905b009458940d38bb220b4069887c95032bfc0ad8a8090f301340bc40d390f2034a0c2c18507d12bfe7aa81531d7d2bee8748ebf0a86437a57cce9f05ee3a02577caf915de2bea57ec06d0ab12be657c8ef495f73e6c0a2909695d71cdc575931e95f33cfc0a88f5495e3006c1f44aef82ba050c7d24aed88e20e4a575c82b03d52ba67818f530bbe3d72573c2f11f2d1f463e88ea915cb3cfc0ab909695c3406c7ab82f720e5289680a906d05ee3d424adca2512b640f256ec3111ebd2b5e3d9942e93070c749df48df9306237a4b2c9651ffe3aa41499098958f11d44954ac18e1254749454ab995a243624ecd4fd00b6276255bcd0914f522a61a288a9079d2abe064831d231d11ae235901281a7199423880d322712636622898d028e3e6a551d071266e3d5254cc14b152f009459b49dd816e01a603489dc951f2b2c6e186fe93f727ec8ca4a85809a5102078c2eb01e12a0e5b480831be124a632b8928944b256c5128ffe945728ac77a81471cd12a060b08e6894ef06445eb4a738cae48f2131cd5904c636da2b2c74b0ac929be74f8ec305fe39a2532c07112f5296e80f82f920ed296652c90e10a8a3af252cc53f0a823b02520ca4121e5295e7408ec305f23a7a422c84521d52946836901505f24362515c14102a639ca1f5ca2b07d5293e7d48ef506223e3a526c3111ea1292e13b827900424f1a524c87b2a1a545a523d13f2a2e21fa520d01b05f241ca515ca2b050e0a347404a3f99de315251acf8f05f23e5a515d01b1d820a148244a29a1d640641888f54908b41c417c9018904f209c86888448be718d42f949f9a89a346c3c6488b93f23444446888b171928961428ea8944705f400a49c78042006405b47d18fa2271a509ca0d02e90b8e17582e2941b0c749a04a078e0a1e323bfc77f003e1de43b98a5f105e167a1a3d1a7068d27ee4fd8f9706723e4a4fdc33d24351f460b181551ea91bf637e87d093f32dac5b4888716cd27de46b873d28a638a2320c73d0e1219024f5c04d27911e9615a87a48cb7344c309913c8c37186c32d887a89c31384a25492b819e24aa4ecd31b13b127864bc922e93b310649a38a5708b5271e734815d0019270e2a090e4928347cc4a0413385163a42037c06f026526a68d68c3693230f3c1a291ce931b057c61f4983a4aa0cfc19e8faa93034b143f9497f860a43ca4b2c9651d020a5480d496585220a3c760495b96560a3c1418e90928f059487549438db6011c288948f1ce925061a29374927f0de456345218a6e1482439c54310e520862a286cf104221c2495c37b299d249e29b85411c26438a492c6f9195a4dfa491c23122a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbac76d49c185d6270209cc2eb0271002e175800a869b0bac1a64a6185d646424d0c2eb230d258e17589a092bf0bac8ab43298652032a192c3250195092612480ca84a30944065425f85d6097a18ec31d01950c8e19180ca86430c84065431f863e032a18bc31701950c6e18d80ca86330c6406542d785ae032a16dc2db0195091e12380ca84b30bac12c425b85d6096a12bc2eb04ad0f0617583c085c30bac17047598eb2032a1dec3bd01950eee1dd80ca87670ecc06547658eca032a1d8c3b101951da6175876881f30bac07c42e785d60b9a172c2eb05c90cd619a80ca8497092c065475f8ebe032a12ac2550195094e12980ca86570cac06542d385a6032a071c0e3019503a607480ca85b30b64065466989522b7a076c0ed019507262e1850f0cd2174c5ea914512be258c53084d103924aba1c6d437071918262e284670c1243225c3cb87006117e620b84190bf1323e7c28f7b101a3e1a58ecb1d060e0bbc7324b1d9cce0bec74e407f80fe2c72646c2fd20b5238e4718c8d060e0c247b68f850bbe3c1a646cbf70626340a4d4d19f1351238e82a8ae906163f4c87185df21f5090e8759019060a425a102c8e30485007e00f8204878b007c1e24127803e049a2b6c01f0ad9039e00f80e698fb007c98e4341803e0d025c6c01f17190d8600f8360904f007c4134923803e248a63dc01f2a451ec600f87b08edf007c3b74889803e22222fbc01f0bed104600f84108913007c24440eb803e03aa63cc01f1c4920be00f882e8b3f007c2cf41a9803e06a238cc01f0e3131de00f9182813f007c04f4c73803e4702205c01f081531c600f92108eab007c3aa4c6f803e53ea38ec01f0e3931b600f913a8a2f007c28b4919803e2462634c01f26ad175600f85d498cf007ca124c65803e507a0e2c01f0389033600f80cc98c7007c8df4c61803e453a414c01f105126e600f89b894bf007c52f48eb803e23aa62ec01f22a52e8600f9150970b007c8aa46c5803e1b12018c01f00612df644292c494fb19ac53e4add894a11a2514ca2920620bd48444a29861e0bf47fb476394521d8c18783131e2925fe56e901b12fe426256ecadd06020c3c85e4adda0620c248024ab585de39f2558c01f17412ab61bc827a955312940cc48138666204c0658b7d05c92a7e06583331fc23c3254ec4bf0e96130e0128c80896312c42618c8a94f30c8c8c848759ff60c3479c464d90ea0bd43264875a0460bec78f47ef8fde408c78f8313206d1fbe3f78add21f91fbe187830d1f0d1d8e817830d1ee51b0e3b180ca8c8f191c47646b1900e08bc11984e303861122016ca7922e608b4016801d046606b435883fc8b1308c41168589102a032a196c32d1f8a032a358c6c30d621fba0cac7ff03291b0632a92ea8d5f007c11892928a1700946a145079056545a1e8c30d1fed007e8b9802522de2ac400f8d2d1559007e36086af22de1fa400f85070a162a7443a8fef0f062a7c33b8b851d160f4487f90910eca1e4c06582ef218521d643a801e953b007c54e8875887a21d45564a9d803e10f47f7876b18ba2ab45548ab5153a317e56486d919a5317600f8fef1e7615cc28386af29421f8c9ad878f0f2a34a2626c53f1d9d0cc669c833101952a36190916a8ad7374c6e6850f1b9d0cce1998a8d019512ee2b591d30b3112e625c8c4d1aaa12f46a844b9897612e49c844bb98fa12ec63a4955899a2b7a102c955040a46fa62ccfb918b240dc17e8ffc98b30bd4187908c98af00946ea4a79804a29e252ac02514a931563cf897898a70094619448b804a0664662848b19a1298e53190531a1a3a12628c28d1e11312e38b8e6e988f0bf47c64c45988a3bbc1898f90988b0c3c1868efa9887033c3a091570cc931068ae859d0f5a1c8c938435b9e1a0d6c7e247cb89461f2a61fc1db29c906562658466831706540c5801494fb1f2453e409b813651121e2d153019a00c423e83e707890dd61ba92dc98771fe43e494e3241d19b63368cab0f92207c24992a4965b122c3e78fd495e32bc45964c39891606620d7c1b10ffa1f240d74c298052007411682310b1203cc3b2832c8a8f20fc77443ed98520fb47e585468c1f18ac3074c378ff2221c94e4c358c764ac2616c7f9290d30ae2678ade98530fb474682831d350fb675a8fcb201509e613c82770d6a008c1f648438ff2207444387c91085309e251819887f740541fd90c4923714ac97945918eda1642320c64126da4df21e8c5992546166a070c0e112360f42611c30b212d24be011892e932f07c45a2456d8e3215b461140f785d603da482c47516951976a3493dd132d0d8e1b18905183d0d0605591810c7e06dc389845103420674226865d068130969828334868300c41a093448cbb4e5432e94569847092c3624c218916375a3e5c7cb08d1307e3ff84cb27fd30760128dd509262f4260dc02520fd305e0128dcd092637c260ac0251bf6124c6e74c1383ea53825e3d49f083d08868d88220972b014c7e24b7d87723c32015c4dd00552dce01284a5091e375a015c02b172a4aaa4c4c67313112926a998a48843f170c10f460b8c162df24c8c677178d0ffe144899083370ffc0cd4b3b90462cea4e9c5c313a52c5e4438b728be719d42f94873852a21ca41ac6c926f515b641a856c95830df45604a6586f629924f5c29f13d5) (ReplayFast.packedGroup 6 0x12bc14080cf0fd645cc3f687bd07d2006c07991c905be086e10d8d0485d7185430f91d685bf3d9c8559027220a33e4884425fa1ce43c47af8cf11d9106ee06e812f0242113c40d40f58e321b1439187a681bb0b4c02d8369025e0dec1bf81210f0608c406e825f138a03d43af87b103761c6416f83d908b50b7e6ba8b59089106ee29893590e1e194c3cd868e81eb1d7c3d8843d0c7a06ec224844d10760fbc38c91dd177e4a2444280f50915097e067833504be206a06ec05b06d20484067878301ba116419a825f8c7a244c345935b2236194c76c40dd85a6016c1b4812f06f60dfc09087830d861d943af89c501ba1e6c943872726b2194c34740dd887a12bc22c80dd01eb26fc0e9840281bb009460d8cd9141e2c4a02dc369019e1e0c28b805b01ea1e9c12f85b90ca6196416f80dd16a60bac244c6150d150bae312863d08b1037616f80dd06d21e0c067805b01ea1e9c28b837b06fe04b411887b105d6094435781c507ae1122175d52b23ce346400d94a10e4e48540dd845a85bf1e0c1b4805b019e03d453a425f8c26188430c852b056a47a206ec3690f06033c02d80f50f4e145c1bd837f05d61acc56a80dc81eb190c18f405b8f060da428b837f024204b406782d305be03d4244805b0ed2225449d882b0cf252ac42d861322e24bca02dc78306d2145c3d3805b0ca64d64a0c80dd856a1c9a02dc2d30f060da43d38ca90f522254067812d024203d4244837f0ad2197c4028adb00b61abc4cd825e80b7015c02d931311c652841c5886b0fa203742cd85c91c2e126c6f6459b9ee60c247a145698f061f9a28bc6e90e71097e12f8cb10e7112261188d130cee20c42b486190a621ba42cd892300b6122207ac23100a603d406686770baa145c4628c6c8d0b16fc34285bc8b9715e42a085ca9af70314038803084cf018413383ce9aef03342404b7196e2471c0064d758c2a534a5b8d1c716e135ce2e1910e9ae3127c2478ab09a5b34b467e4d6d993e05d2696c67d1a5935ae99d83671ec106160e1818484f3110c13c45cd8a7e0104366857b0b992d7e1c58b5f0a1e2d822f5c5eb0fd933e60ae803f0db6009449b4c8d82a20514733498f8296263a5aecef702c62d725cac43304f101960478064926301c4981483b9262176c90a439190760e42529ca1f08a520ee21c838e833f067c01847c79d26274c4b5883b0f8d19762b38a530e8a1972558c0251af9129e01284a6931f471c77b813f1e8521e63cc8791172a0cc243bc87710f242a4177907c90f30c246464877a1b241b41799092878b1cf417243a785663512075c98f037e13a2072c3c5074e03941df8a6101d621dc7e48abb125121de07283c5077e29842cc859c81d703941df8a61078a08b40e081bd156203ac2ccc7f702e103961e2859901ca05d22ccc22d078a1cec63881750b32082455d8a61125116660ba80e50b311cee029804d02e51ce637187a68b334ff481c44bb856e05da1e2c6770789125e39e878c878b29141e2849700361ce40f185db023e04741168a6104b6167425d86a90dc605a43d387ad0b32318a39cc6e904b61d9224bc111022e08b401880eb00b6167424b879f0d1d125e116811701d6044443c8030878b0efc6b88a750222045c1168d6d0e7235c424b8661148a0efc08f811d022e08b468083c50b3a2ac467c81bd0d52082c2ccc8770f19125e24b8d010b311ce608881170e761ce46b54d718eca0efc6b892b510f232c26b8c111022e08b46b6c24d1ad1107620e8cf3237535ae937822d006203ac02d859a9ad300c46aac417081a46ea6a9c6cd0a86192a1c6c4df17190bae175838c997b0bac65e4c4385d648ca54fc2eb153d141e175850680570bac01544b585d612d2620c2eb188530361758c0c878b0bac620435b85d60d6a065c3c50195353e96b80ca985330a40654d4da59e032a2b6c56d0195039e07380ca892f125c0654c25984a032a5e3cbc70195088611080ca95f30bac57c4a319462032a6a4c2eb24451d9e175876694930bac524436186c2032a560c2eb1581291e1758a469a8f0bac90e4aeb85d62baa6a2c2eb2761350e17593ba94970bac52547e585d61f925f9c2eb17e534e617594f092470bac49148e985d623a21d3c3a70195222644480ca957f2afc0654a45948a032a35fc2eb0d7d212642480ca888b11140654d3585d650724edc2eb13b534ce17591d09a5b0bac8044d2985d64882693c2eb1e59348e17592729a3f0bac9204bf185d62fc2674c2eb19d133f61758cfc84db0bac1364acd85d62b320f5c2eb03d5345e17591f6945b0bac516420d85d60832688c2eb277d3436175927c9a170bac7f34d099a6a032a54ac2eb152928761758a1c8c870bac3214a1b85d6286a215c2eb08551c6638c80ca922b0bac48a4a6d94da032a683c2eb1d29340e1758d6a9a030bac8ae4cf985d649c207dc2eb01f5339e1759532999f0baca904ccd85d6545a663c2eb2a511d061758740913b22740654cc5a616032a434c86901953306a6b80ca901f203c0654a37946e032a65cd475019532d6a4e80ca99630bac65a427384e6032a632cc65019532b617593d699530bac9d94ca785d64ef2652c2eb2681328e175932699430bac7f04c9f85d646da64ed3530195326e175924899330bac9924c9785d64c8a29cc2eb0a7132561758d229923)) (q (ReplayFast.packedGroup 6 0x35c495483bd0d8622542e587ac811f0094a618893011e2f5c4bc8d8b0356064c7eb8d71146e4aa2421c829004a45bc8b98d8f1b1a34144e68c5b2a7247b41e68d7915622fd45eb4829804a2d0240ac0cf0d7d0e6e1cd8c5c902704f407b480181ca03da318d1bb0061072631881c88fb7221c61d4603910e180a35cd34f06590e6e35c839a8eff00ec6a94765877e5342358c66b10851a8e3588c788cd308bc6bd432b902a0caa11bc4d3046e317423e8c0f07c61b12119c2330f6e1b12322c675175918ce118877e81a720040694611857e2a3a2f2c63f0fb515a6a5b922f247e07b222bc12f08ad151e2878d728a3b1ba437187a2892352dc917923f0a3a1aac40944578f061a1219acc77105221720f6cf0d0669040e0818b7f1612041c59e41cd80e205da094c655200d03c633483a481cf29c456f40e5804a039c0948b6701ca073407881c7185a2e020e6c129004a039c8b78b68825303c410980f1038e2e0407281290ff203c431986770d0600948b785d30bba07b4644819322c21a3ca0085470e7222145e7852908ae36fc0d88645145e231c4bb81cd0a86178a22bd53908ea35844478dd683db04a40728c2d01e104a633b80e5004a03c40e391d922de2f4440e8a45094a04a464391610d1e45cca00889d110a08fc70086290a52174c0c985e503da15f451e8dbd2a72357c59d84c508ae4d820f6d40123da11d459592251b7904a610980f081cb00948ec812901ca383a094d1d922de2fea072c02501ce47640728a4516d5039601280f1038e476433b80e519c6458434791731be6221411f87172385039601280e723b22dac56791d9077e03c407281258426302a072c4a501e2071c8b980e5047e064c5c881fb0e8a035c78640f1804a47648b780f124b230246038c0522e6300c2528b1481e349640738a4515e5039e8ec916f0ad249648b989130c2e009410e8c09180a301c60180f10eca039c5368bee81cf285c8b98c03176e12a4262820b28124b9c5e68a730252039a078d17322de476492c8025043a300c603866b258e30143e48c090ff220749008bfd110a244c31380f117de12445a281ed13be1c5c3518ba9173a112c0cc40f1a2de47642b49259004a087460392c7180a480448986170c26184409e867703ce468ca0880fd18821b5409294c9132221e40784a6d8cd244a251fcdf31be237bca708dec942300946f5483d907a2fea507d2631cfd26866e08bdf1b7a30b46df4997827a1256012849487371ad435483b707350d6e1ad89a0931f0094252849f1b1d24be40a879f0665216e012885a913b00946f7486787e6309a41ec025184e364239cc0251be1193e09e864f147d15a609e85688dab30245e68c0117fa221c40e87f910cd193e67793d08a8f29b4462889c892b125432744ad89a62262242c6d5090a151c7764485907a210477544459bfa17246f9421ba2de086a207c86b0b9237b2197cdfb0b9237c216dc1ab1682362c6c38d85095a29dc2e48fd8843745cc012843d04363c3c0d5823f0fda341439c832f03223f747ea82db09462f4216dc2310ff2221c6038b2d093e35046eb845b081e0b6c50f83bb088a1c4450886c4865f363c6c68a77110e3f7210dc49d00b6086c30986170c7a3494932832f05d1086e21e8025093645cc68287ed093a016c2d189130d16194c32b821b0f3e1e6459985b9019e188410592ed090a345c17283c109aa1aac22a916d1a721d8c0ad8f851eba22261878f1c890b244c2d1805b004a12748b987ed1a0a10f424d821b25da1a2c32b86530f3216e4310820b166604ac9228885062e0eec242805927122a0432d845308ea309c954448589521fb439c84851b1e362c6c68c130331086e0ac80c925464b74079911b00aa34f411f821b02ca057c76e415982b23d2c0b28f7682b3056c0ac90ba90b7309c62d45858b92143c2c28b0e9077265ca28449da2de009402d843d22e6127459b8b6b16d22c0c1c58c2b16cd127602d881b0c7a1a2c32b86551e1e22148b9916f004a10f45a6910b16922d443158adf095212c425c847d251a085462d8c4f07aa132c24e483180ce1aba413c6531c811d763ca868e8eb71e5434847399c22382c4eb8d908e1f11346c6465b9be237ec2398b6919c22a0c68e4643990e2eb4a218c5a8bab450c4978b22893717545a042eb85d6126a2eacb691116309a24dc00d16e2126a10dcbf721663acc10d90ba8b971b0c51b88270f5115a6489863d1035091639585790489126e6468e70891707a401844898b7a11ee3cc869087df092419a435b87aa2012002c0830009016e3c1805b166506ee0dd90b885d7263c5ae42df88b60f5422c40dd85be0bac06e8e7e85d70c141848e8085bf3ac474483011d85086e2e5847b15a506ee1879002825b335c2e48cd881bb0c3c754405b8f0653240dd80dd02420da402d812f06f604b440d80f7019e0b7c321873703d21abc22881a122de45cc3b486e50606009420193d8837704841b4805b01ba0b7c39b8783025e06ec3ad875d0dca1b9c07b83031fd6086a16fcf0d06b603dc02a91a8837706ec44a94c901ee1da478641bb8cb61ea407ad16f0ed1037616b836906f61e0c11880dd037603d4298871f26b21c3c329848883770b4c09781bb01ba016c1b4837f02421e0c16f845110350b7e17594c904621ad43568889087a) (q (ReplayFast.packedGroup 6 0x2ba40f2836506ce12ac3ce84db111626cc5b9832f07aa32bc4fe412d81ca2c4c096917f19c10f861b2836b07720ecc07284ab076e21d47aa84a5091e127c04083e10f3a3dc47bc8f751e2a2b6c79243e183ca0d941b3836b076e2bcc1f08cd113223382579ce111bb226461ea8d1490eb0f247aa43e187660f843f7891310ca13ee4c8882887c30ecc3ce84db1eea21946b5437781ca0ee41d984ab06d20ecc99d837709320dcc1f0887510ca13ec07283b9076e2ba4a54837108b12ba65b58dfd088a17149438e0495b735ac1438c4887930f241d944e191162daa26dcf811e3e0a1c79443c989c2136c5748b7286e3530c0f2c371151e0f240f24ab58f0604bc2df4a77809a02e4058863b15f929b696280b883cb06dc10483732405048e0f281230411252e07285c5101700946fc4565a1f643947ae894b20f10dc653b8adb07720ecc2b286e906e21474400836b0d1e4c34536437195b615943748dcb14ee2ba435686a907720ecc1db879908a61164405840d100218f400794c7195e29b41b483708acb039453b8ae907720ecc55a879f100224bc3b1891306d2159253bc3b708b2293c1db845309d60d9c53b8367076624bc7874ae995b60edc44a867f08a5123666e8cd719c233649ec848c95b72ad44498ab515b60d941b4836706d6293c5678a8f07720ecc1db88952a1e0dc45748259298e10346574ae981ca543c44a87631226159612a814f03fe15921b8c4af16e641147d090d921b63d441b890d495c3185430f855b23bd2b6e55a8acf149e0ccc1d983b704b6015c6a28a8f112634f456d8a6d89d629b256dca8f159e293c19983b3076e096453bc40d0252531a52fc63f144d080e53b85d70406223a45bc8eb116e297c43d4acf8f3e2ad67878a8e95531e7c7874a8f876e1162541c293050e3a5a53bc30f05ea08d43d882931d4d293e0728a4e94eb350c6a28e6884070a341014a7395d22dba538ccf10af63b1c73b85df10d51d2600690df1f9e1d248774a5b94b6210a536c4af266129462528bd0949b194c915491392262934189830f1e2129365269014949f0ee407b83b28baf3fa4818828d1d11061610885d70309291606480f894833bcc77a82ef1de128f635c873d0e620cb250cc025020128560128af2918f019c01845818cde1602445c8632266222a2b2c0f7118e2c2c2b28b0493ff00944ff403d807a00940c68a19142a267a51bca371c8e392c1848e44946f28dc7c48e50946f0c1c1898e54946b009460142f1a0ba0bc4183906e945f41741778f30944b289479c45079e6a141c7ab4a259e920bbc7ad4875944a3cbc17a8f108933126443a82fb05ea3c6a514ca0f060228a220fc41f07fa0202514cab51cfd285e0d28d2a93bf1e642de4999829e056c40449919e360c3c7ad4913a04a3d9418690d88c9f193c6778b0a919b15142a08f6a91033b8476082fd1d4901e6309861700f106f60de8a5088cb119451a830f1101211642288cd05fa0c3c7fa48cda10e0bd481748c7894a2c2a447ce7d05fa3a22440cc4708c921fe7b982fb210d0bde17b880890f31ba402b825a9007200c79a83132111200e17e82fb1ef510be440842f10fd0b6e57082db05f6200a421d08b21f20bd481a48299f0643e4186903490133bc477782f51de9200e17a8f16811f19e404743d18e8211c41e847b19452290225ac4b50df519367ad8f1b06023d222e5c7370dd21da2285c6dd0f55141e1778f4487c3193479e43d18e82333446682e085b70f4479a4255988a293a101c2fd1fbd06f60de82fd05ea40920decff3061e41f2047c50710b9020601280810b96316a040c08f004a0b6c012808f0102142c0de8d8901ca361c6c68d8f085a36444498065040617ec22a4203804a06f46c4808f01ca361c040850b1b1a363c2168d91112604f406d85c52a6e080c9548bc51ea9080e593940f243d06f60128d8d011e04f421e83e11086095446381c3037a080c103821b223220a21f0c843004a10f46c88d8d0102142c46388291996244c6bc4255804a10f46c88d8d0102142c047813d005a210c10d88c71b1e20a44438aa9122635e444784d50c2a200c40487b110f24c3423c87190d120f843cc8c7d04aa0cb2489cd8d1b1e221c25989f1133245cc6c68d8f110e362c682862b235d231e012808f05b704f4072889522fe52ac16d488f804a210c21e8d8d111e13548b78828911f00940478bdd004a10f40728d8d011e04f443c85b722be11d4414889522fe0b6e8908e8f05b521e623a8025011e04f421e80e51b1a21e4414889522fe227ca559121249e0b6a414cd911b1e221c4144879811e04f410d802501ca361c040850b0caa197c92285b91b0a184c2e48689160222549544081810222140478025108608745eb8893112a53dc414484397c2023a414d2a903310206012808f0102115c5ee4081a58a00946c480e51b0e023c6c280811d3219d42788d8a8b9708540474081804a36146c4808f01ca361c06d8bd701022f544bc8d8a811f00942e58c5b011e2214414916f01ca45cca008f0f258a361c6c58d890fda34140d58a771b0a170c7ed408f804a210c6c8808f18b6530c5f5408f804a210c6c8846f011d210e421850b105200948b78d8f0b96316c8b994011b1636246c6876d0c1d172e0128beb105200941da8d8c811f20a4016808f0332) (ReplayFast.packedGroup 6 0x9b44c78d051eba0364178426d861211440c041cf8f261e7c43d41a7a2ca0606015881a805b14e4016832b0e6e1b94489806990aa214420d8e9909e900b60168dcb00d201440c087330eae34d407c85ef1e1e4cd20c0c41b0dca244c37281810d8a1ed46e587611a59060648a884f0ec221546e58cfc80d321446e58181122a01a20c0c8510dca1aec399875719fa17bc3f4406980d200b620d802c80d3214437287690b2e163c6e580510d8a1ed43d9912504da19940c08031083617ac0d38069039e01cc0bb491588364942489c0e50ed1193e64f817682070404081864e916f1b8c45b4865a5522c6c4324905853a412a000c6f700021c6a480c3bf02da2af4530855c9113200424c4103911a040a24cc33303da01fc1e488890f321264464c89301ca1d041d99173004a49142de8335065e2d0c222840f0f922b7466384a907c10ece44980e5004a0eca1f0c741093a2f0467443b3866a12ac1bb83e1076617142528d590eda3d6a463c741019e327c7154889879203940f6830905760094255888914a22f445ab8df891134b6c3f79321101a222464744b99ac2357c4438d62896312e401284b0918b0f8c91c420384061ec2460c07f2591223e63891a28e0b1c14a2c488b80920314463487f818e4d6c866487982da0c2243ac06b16ed19f655b846c81df19f4077486589463082431c0391619210e30a924690530ab41844823897e00945c547498192039407c471d943e1b1233fc0d925e1136e33c84da8c172a8c43f831305fa3cca2f0c3bd0f59043e08785e11d990036087800d0bc344042a19106821f043c76585452205043e2a08c4c821b0434004810e8b171aac6a1456594823e5417d8f9a8a0f141c92990608a0748bc90088c489bf35b43d344d79d420bfc735449fa8fe208c6eb449b8a66033224ac78319390c5618a89010a05112615c83088347054c0ad8e84833f068c0cf442f851e24da0e5c165129d066e0e5819a8813009470343ef81d20fba1e0c8d7158e215a1dcc40916250edea63868f103622142c5426384c633621d9c5c501ca37ea1c0c38119490dc62108ddc86d7357c6ea84c51c1d0d9e14e931a861301fc1e043018b4a0d746b34243845a08c419641bb848606ec1848301205d0bc613a8b0305e20cd613a833486b709d440d4335903618f449a836684eb0dac1b8863d04ea24d41ad427586e20cd45b5836b16aa2e3c13a437186d62d5419a8a1507660eda1b5c36b066a13848b980e5079645fc44a84ab01ee2d7c7478f6e86d70cd45b5917307162da45b380f1185a285219ad17307162d9c1b88b69066a1f247218a151956451c4e7802f110a449c482433596aa45cc1c58b670c562da43e4833486b70d6c5b3436796d22dac5b3836b06ce2d2c1dc80f112aa2c0a1dbc3b7077345cc1c543b789c22da46978b66876722548b784e116d228545b38d2f11910dc644889b286d745cc1ad8b4b16d22d541c5862b0f920cd41b3c44d09350d6e5aa8b6922e60e2c31587c923722dac19ac38b0ba6207c33981df01ca224c21e8b6116c62f9c4bb85e1258a2d7a178c2132986285213ac88b10c630e45a0425f912250f20f2c2f1145d02c616a80b0825b1eb437e87a880ff0edc1d9812d03ca1e743cf8acf045a325c3c9807f139631dc13a893a80ff097c03f81e5025a1ba456783b30ed21cdc305425f80fe07940968acf076e2aec1d98c9714c21d843058b7306ce0d6c1ea88c080ff0edc1d9812d03ca1e743fb86e9159e21e455d8c970f3e0ee419a80e5089a1efc530855d04be2b343a4836b14e2438475e880d00fd0dae5308a7314e90cd61db83b3025a29840f2879d0fee157455d8c97077210647638f5d21de43940728cf083cb0cd40f283b7076604b41b58a1b089a0dc419a436b866a0dc419a844d09ae0ecc09683b704b202040f2836b093e14744428198866b0cd454743c9912a216219ac3b903ca0da44b4881a83cb10bc1e4878103ca1e5c3be8799076e0ecc0968a61045a0ee4414855d092a182c33c8d07139619fc19a442f87921e6478743c9879215941db83b3025a0dc43d1844d12290f261e48565076e0ecc0968a61045a0ee440d8495105227f431d8657149a1e8c28e855b08b210bc48a871d15c2188426f836f07b21122414ca61195229da24ac0b9092a200453743c98aca04b41d983b70792079430588590832341a305c3b3093e2dcc25680808acb0ee41d988010c161e841db83b3025a29841dc8aa30aca29dc2ae8a8114b22e8a2b2c3b30c16224c0f2812d076e2984566889507720cdc65e8565089a34cc5408a668c170ecc35b83b31126225430581e4824f049c591480980a6352235bc49f0101182e2568b728bcf210c52d82fd061e3fea27dc60b274a2e5a26dc85d1056333a096ca4f02590bd652b888f061e0bd475342758c2a184c13a44998f3e1d8a247cde90b8a37aa217c6b723f60792096c3b3025a1e7c497836904aa1d8c3cc83b901ca225402d802509560f842d284fa87c337d45b28e0286ef38145b585c51bf904b6012837701ca0ee41d984ab025a0ccc404879309324cec34285a513322d8a096c36b06ce10bc1f0836706d60ee41d980e509562ba42f383b901ca0dac1f08ae906ce0ecc255812d0fde244c4328829061e3c6a096c3b707720f841d984a5025a127c04080e506d6)))) (q (q (ReplayFast.packedGroup 6 0x9043d3838926fa1c249d7899d06fa1e043bb843321b22e8423c845f1861090602081cd008a004c072813d00ba01dc03a8ec321e6426c14a90eb044e407419685eb10c5089e8d8922f1086225a0e6c013008e39641b885510a9a073442393aa839b039402280550dc247244bc87a1008207340094223851e407468f831d174e41d2022c0410026011c072804521e61b84070807f16ee1e8400b8979239103861988fb502e501163888013008e01147d483890f4e0ef45308a95066501160208ec321d615147ac80350026011c09e80fd00be05cc1de8a61203a0ccc14986cf1582022442690f88083004c02380e5027a01ac020807f02da0ef40b582a516ee09ec7ac8fa921f243cc87586a90b4a340c19989630b9a438c8b991c880830114009806b045e011c072813d21d61e9c381934d27064e74871842104463d640f683310af601040268517195234645568fb505ae1b1413983f307ae3ea43d7817b01c2431a111c01300d6011c02287a727060cdc9ce870321d643e484d80e5027a059c7d485a5011a0e4455690d909ee07fc1d590cf02190236654833c808b426c009806b045e011c072838926fa4ebc7d48337070e0df43c1878121b241d4198832d00a60e3487584f703fe011412b84ad18ea103422f404583fe13dc09e83ab190632046458907121a170c8d688d904462e94164916f22c219140c9845d0c0e2c5c6434013808e039409e904b011a3b0c00990e3269a43cc022909b0f4e089c0b38fa926c63c2c53084f7065a0e0486c422781ca004c871804503da45cc917404581ca412c0468ec30026438c9a690f3008e01fc0b683bd02d629847d490eb203a0ccc1438741008a1e6487c85bd0b4a0d7465f404592f22602009d04b011a3b0c023801321e601140b683bd1eb243ac2bd853f128607cc80e842b1fa50116879808d1d86011c072909b051601147d481671eb243ac2bd802519b1011614586cd0dee3d1c47889950e3614fc8754013a096023476180e5027a011480e822721360cb40f6828302ce3ea46a3834300260902113d0eb011a3b0c072807f02da05ac3cb8f591f5243e42bd8b3306010116825808d1d86089c072813d195234641de909b04d63d640b3831d1f5227ec83a80c300c614142068417218e3f4c0be80451146243c01283aa84d73464875850d0af609ac690886a86730d1445a83a900122504485426b9586105c55090fa811b011c09e808d05120a14146909b203a43cc1de8abd197a29847ac90eb21f6438c2bd86d713a10236023826b011a14dc19c90e306e243cc2a290ea86e303948d88e1313da25e43d081ec86731504875426b807600e401b90e3203a3f4c3779462811b0184023813d011222cc4ca808d21e61dfc73a864b21c6407436591e7083243ea046c13d00c20224458890f116625d402380e521d609ac2e8808d13c21b8c871857b1eb2350c55e934b213641d419c83a884d71e543d090f904ce426a046c13d00c20224455919f04d6023484d826721f21e544bc408da03a04f40308089115a2374455919f04d602341b886c726dd09ae02387a10f2e43e478786f908b210841354371a03a04f40308089115a237407281ed011a03a412091c921c5023609e8061011222c4487909b065a07b413390f9194a0cdc01283ac808f02340128046867b351c196420589ee4362046c205011a039409e82b5053a43cc825877f21c61d948d8408d877e426c09e808d063a41d41598ec305020ad414e90f320961bdc030833923950236046820585663b0a046c205056a0efc09e808d21e6426c7858904811b02347d44221867a0882102c2b5077e426c072813d072e241487982810dee1dfc4da90e311e246c468089950a6e106438d86cb21f5011e1df909b0502039409e901d040a43cc3678371126e011c01c804321c63b0c7e980ad22e601621b8c20521e60efc19681ed0192426c0728d4701f2023476182c100aa3ea41a690e310e643e2102c3bf065a07b4064901d21360a04072813d0e461c9491490e30db6011c49b8d4700163b0c0468fa900be08143ca90f921d60d2c2a08221875a41946b742059fa6011c36d80e5027a3c3c51990eb03221504102408d877e426c14080e5027a17bc1d7890b2316023480e81ed04824d6c8718ec310e243cc3928e12811b17bc1df909b027a0a041d7890b23e622bc04680e526960efc1f780e50eca08848718f5921d605e42bd82b71bd214fc879408d877e0a040728331065a4d6c1238ec321d60ad4879808d038e0a7422a8371209517be1df80e50bde0cc4196805313b517be1df909b0502039409e8c9f21f217bc82588a91d86351c0f682b709bd17be64f83bf278117ae01c90eb21e61e9c2a286cf0c960d348254597889a4e721e7d04b068a1cfc1e7456585120a548258fb521e509b644987a8834f1e0465140698cf2097c4488825113e01a435084ab01ee162467f87550101060628587688057009401588010302069c136927b004a159421e88c70b2d159607284aa84db49ec21e8137020229045738564834f00ac0d380250bd506060c0830908a209b22f5c4a5176109b613688010056069c012898f01ca10f493d88c70956165e0808ef48b1f03942e5426d900209b44148c55066509b6184880104da14e6156833284db069c13680e5096909b640081a7004a) (ReplayFast.packedGroup 6 0x7f427d888311cd00f61408007007a3b0c045807d21361594198407d800e00f4761808b050208d4009807d086e412c184831720ea0d4403f8f590026068c54b407d807a3b0c003808b1eb200d4140801321e60a34825836f0b42343c56880e120ea1aa486c90c708f2117c114872f0182518c1aa8b3505a229a47e9807d0443288c47c408b8502004c045909b031b0c24191408b80a6031414080131cb20a5414490f320961b8c9698071275619a43818a03088210fc0df872722b224a4079403d800e0a0401e804321360314116888b011643cc02380608117004c140804d289e06d403380b50c7e3964145904b15a251cc97388470a561832030c00700260134a27822d111606d403380b50c7e1dac72c86e325a6153c2aa86ff033a189452e89290d82428ca8187b90d89010e43c8322807b3d64003803d170601060f98fd2807b3d640098281009a513c03380b50c7e396484d83310d5e06d401e904b051643cc2aa90e30b3a09aa01ec37b232d00e602a8d48800f00f480e876b002643ac01c8ec300ce001c0308b83057201042248fd321e6010c36786f523b623944ca871b0a6e14fc05a804f21c501863b5803d00723b0c003909b065a1e9c8758013057e0aac825834502ca2c441bf82051625001e80e800721360cb4148828321e60aac8254007850240740098e59170601048798287209608bc1b78d0f272a001c38684390866211c63781d7066602e4532891b2a6901060098acb24d61e8487e4039a03a010401c90eb21e61b3c69b40398082063484d90eb007a407421b904b050a00e4045907480730a1401c89a900c2236c0e3823d07e65242045c2bb21d6004c18c8f5902ae20b2020c18d21360104009808785760c22030c35126fe23bc458872f00c2022c04385c7124901060c6909b203a00e4875803d0ed6004c87986cf0dea0a4c2a2871b134e23744a68cc907e60c24110907511a60102110d0f3002639640678369027234343a086ab0d7622243d18e2b03ce310442987f10bba17b443e90e2831b063401e8395065a004c110904b1256342c23a89c08443063401e839503da407414790eb02c600e400982670a82438c02a8c9a831b0e54196901d051e43ac0b1803d044243cc1e790eb02c60e541bd803f0692063486c4221851e20820c6c37b002624ac44d822109c60cd201fc013152d00f680e8fa9007a00fc84d832d069606347618039051e43ac2d282231032242c483918b1326419c9b74223a13643ac7d4814901921dac72c82232096099c2b185450a821ca487990e305ce0b9449385930b1a2bb2111d09b21d63ea42d281490ed6004c111895101ed088e9e08b188443426c27b893f21b1063601e803f065a426c7d4876b002643ac0a885a5044225440c642218192004c96e403fa1d608847d4803d063241d423688ff127a0d5c397803f1d86169453d90f300fe1dc443a86f92095088601f8ec30026112201fc03d1f52004c01f80f71f521dac00990eb12a2052c2d2818d804a2d8a01fc31920ea0d5c009807f153243aa01ed01d03da0ccc1188fa91eb21dac87581450b4a0884761803d21e6173401f90e28217175458c403f809e004c72c82b91b86175458c828700fe412c8cb8553286100f61108ec300263ea47ac90eb028a27fc2d28231007e02fc112876b057a09a4825806306ba042c45e91a7002a00f4871859d0af62dd428a85d5031a012c7e9403d807a4d52110cfa921d616947ac8145017e1dac11090f3044e088c29b80e5007a27b2113cfa91eb243ac0a2801321c61674678857b22862dd2111d0eb1cb2088c140828520960d9438193b727061e843bb8441002e25e48ac852284473ea42d2876b0026062c82582a7160d088636786f5052615143fd41cd80c60d745b6418b80c60d7469f417b844e438a070c40d1729011e653831c808b1f24335940480830a8c825403d8f4225e2009c0e500260104761804521c600f4875854101c2426c03f8b770aba011c0b48f590af600946f440478026011c01e80e1213601fc9be90f904f61acc022804116ee15748798ec321c643ac2a0813d1f524b642d285cd1aca3d641ab88d120e903860208ec3008a438c8758541007a00ec2828013045e011c09e839501c23ea40b9805f039a4e0c0c5833721fa1ea41c3837d21b241d419684f90452030c65383ab18ca242c0bd8014839b3b0c02f839521c643ac2a0803b21e615743d3829526fa35bc19b838706fa1e0445590d920ea33ac45c80c3044212f4084418b80be1e5487c85a5044635bc45989750b9d03861ca803d0082004c117804707121e9c3d4870301c24e0c9d58fb5110a17d4062811d065a43643718ca725a6014c27b8c6501960f5c22f8600807b004c0388041007a05da03bc295051e43cc653901c807b0104761804521c643ac2a0801300e23ea403b8047027a0e5403f83bd007a22143d0879921e6157487c85bf0b4a17346728d651bd60a4c1af8314807b0ef40208ec3008a438c8758541002601c47d4805d0a0a039409e89791e1e29fc6918fd31eb215ec05f886b0ba227444b989710d36062c01e404580823b0c009804701ca04f402281cd21e6090403f83bd14f205a480e8fa921d600e414986cf00be151404488b3132a1c6c3798d2304f509060e690f3008a01540208ec3002608bc023909b052a)) (q (ReplayFast.packedGroup 6 0x19d43f688e700ee040c26e84e307d101de1598e7280cb10f444980e501aa034c33a87ed0c66239c013846a808f01040038035007a004c21e889301ca000407b82ad0662327c0d38ce702063bd41858f9a808300d402082ad112600d43d28041800e00d4009889300820eec3d4404181ca03dc02081ec805700d4449802b0f460aec3d4402b912625e403d8007006a00f4009843d01ca1dcc0158065066603dc0234065a45e01941dd879701ee182c57d855d17461ce444e888d091d01963d6833105422f144fd898d152d00ae449897900f600d401e80e500ca4d2c917802b0776091c3d687d10fda299c3928ba3138643ba032c773000e00f4009843d1126039402380f700c3327c0d3825519ce040a023c07b000e00d401e8013087a224c07283bb184a1eb40f686b900aa1c945e28911131a040c5d18fa30a823e92015c02b034d010e79082ff20750106449861b007a10f41998499148e0f4433a944d149204e40818254806b224c01f843d002600f401a8043112604dc08180411ce652243298655008e3e4c144828d050a3e6c7d38f8f06121e5c1f8822d062e22da023d4890caa00d421e8137002600f408180411ce603940218893008e3e9c9db93832926521401092f922721e5c19840478caa0a541498f9b1f1e0c240f0831701c2075409484e68087314c0128bae808300d421e94c119ee1834072889314da232c77a81d303e63e2a01fc78100fe1ea201ac893006a17ec11d8458806b17f421e889301ca2f1401f8309298611643518065006a342201fc43d01ca17f45e2833103da25ec033803508b234f420b8452806b224ca4988d725bd004e21e8893002600d401f88c100fe02ec6ed852f0486319c22c403f81ca2f147af803f0082010c4bd80670f85010e1989295077501060728bc51ebe054c7648067026a4b1467b40358026224c7d685fb0476116401a803f804a09d201ac0e5006a42841dd80f71ebe1fbc09f82af1d9100d60a890f0802710f44498007026e28647d6400780fe224c3c087a88003001c00090f90026009419a843d0f0200d201ec67904bd00d6003801304ea04dc0808fa8801303140798bc500a60e0c1964007807e001c7ac815b21d5001e009800700123ea40a384491d85002600390eb02c228b47614007800243e40038ec321d6053c7d483bb0f324b14450400782c243aa000c0010012001c009803505360c2201ac001001243ac01e80070ed6004c3d387a919520a846538ec314c23d64a8085c121c5000601e904b006a426c01f80011d8622a41028041209600d484d803f068a0024003801300860cc40298c9a80870dfc54b404180023b0c8258035007e43ac004803d1f52158c0c5872f000602fc83a82231eb1000682580010566001a01fc9472135000601a909b068a43ac004803d000e004c53090e3007e05740a881631eb23ea47618a751012228465386c70ae614dc00090f2807f001c0048a6121c643ac01a909b007a1dac3d385171952096c76180330a82099a01ac00900260c241568006801343ac0048f5902b600d4761803d000e004c159882c806b00247ac90eb007a001c03d8035007e412c020909b04ce0ce429b85410ae646c48714041800e0c5c0209074807f00fc0048f59007a001c3b580130086426c18b829b086e0dbc687907516224e54386835501a243640e1804709c61db45904047a1d643cc01e80070ed6004c58c85cd1a2605ea021c03f001200f4003876b00260e54198837b00860d2455c404385ba2c4201fc0091eb243ac01e80070ed6004c7d480bf0b4a05140e6904b007e3b0c02f8ba720ea0c5c84d834b1242433c481403f845a013414f810a801343ac01e800706460c7484d907500123ea40a893728013001c191831d0ed6002476187a7000e0adc0304009800e0c8c84d831d20ea0cfc39790eb00a600f40b1803f12120ea400180091216241c45791ad13520224165904b0a8a0e1433490f308be0a8496983d72499010601e800706460b340608f58807b0a040208047002600f47d4800700863d640a08309062e01f483a40478082001c03b8047062e41d2023c00700820a0401e8fa9008e3b0c7ac813f002601f61ab807f152d01de14080130611011e009818c808300f47d48281000e004c84d8041008e3b0c02f8149052a01dc4ff90f3063a21243718a0320ea10347e98229018611b486380370441011e003804100a6426c01e8fa9050208b43b5801300fa27ac825828b21e6011c05890eb0baa2ce203ec0070082004c55781d70502004c003804100a6370c84d803d0ed6396483a807d21e60a2c825806b232e0e44a39407d83a63f4c0eb82810026001c02080531b8653f487d803d1f5239643718ca70c2211b445291e911f2438c29b83468083001c7ac828100fa518c020407d800e00f47d4909b1eb2050c03e8ec301162b0c87d804d06620a0400986a90dc6094c8799363209601ac4f58aad2862074c86c851909ee2e22045cac31eb20a040098d450856298469988e30716146c255407d807a3ea484d8f5902860cc41a58281000e004c02f8295051200d4879904b0dc61c0c49f8a0300fa096c12c83a1002e4eac226835a80fb3f4c140803d1f523d6405f8007045a1dac0098a9705a60b5c362807d081a10cc578407da1b2004c4ff90c7045605f44cf88bb0212) (q (ReplayFast.packedGroup 6 0x6c62e981b12366178a0e6c1d303be03948b785f1087a0094017881f039a38046fc81f322e61022101cb3f04e907ce2e185670ba618a42878be70b0107368b981cd03a6207c0ef80e5112600948b7802f03e62bd46db41f381ca17c421e8893298608fc2e98cd312ee2f9c57a8db8839b074c249881f03be03948b785f1087a224c012802f292e0734a61823f0ba61f246698977228e13445f389cf13ca300410e9267109619ec13a87110e8a17820e6c43d01ca224c4358df50f921a040e68f0f17fd07c68528bbf0e061b8c36241e19d9e3b042308ea483a700940e9802f03c209d42378dd728022ee4a8d889118ae45944bc92c71ba236c43df8bef047e28846e741e183a6078426e83a501ca224c6598679168d07866eb867911223a645c941d383a611bc5d58c57004a00bc072843d1126373c6e8897901b6290c6e941d58106039a0e9c46f106e00bc01294011ba21a0462b917329861f0411f857d17de36c40e6c19303621ff421d402f804a37bc8b78df103aa37cc0f081cd005e2ff40e98ba315361f2c56f8d851bda19d420841e1805e2ff45058ba503a62e8c4e68dee83ab00bca618bfc805f07541098c7f22de17740c9802f1be6073451f402f8326174c0728de903a62e8c1098c7f280228442b3868122de37c444e8cab12ee26246e68475005e36d444292be839b073426284cb0405074e0e98df303e207cc44e888703c237c20f9c89d03a637cc3fc91731bda085463f81f31be208745fe80f10abe37320f8c88522e637b40e98df30d06085463f81cd01ca22546f48df1113a20743fc81f11b6a08144f7928508ea3732102d1470d2e20ec2ba41f1a2e637b444e8df10f92074c6f9881d0d06073426584b3147e11a44f781f10ae9080e6e684751b6907ce4998bd883c344845ec41d3842a31fc09e8a9b01ca10f46f48a11091e19c406d81d31bda174c0348df1043a2ff47218dcd182e077c40f80070e8a23b2034c67904be32e43c2806883a7224c33a81e0839b45bc6ab81d3110a073463f81f317fa09845e541f3910a073463f8df10a5e37cc4438dee83a7355c0e68c7f0bfa073463f81d329ee305c6e68df11be60664226818b1b6a37b42608bb71bdd074e0e68c7f17b22e8c0e9826083c33a645ec41cd9bde07341da8be883af046c06641d3839a31fc44e8bfd17b647b46e681d303ab45cc6f641d3910a34bc8b78df0839b084c5fe41a7877e039e01281d3162608740128ba90c7a039c49a8ce081cf00940d381cd004a2ea40738cd701ca33640d3818b19ba337c3fc94da81cf00945d481a722fe338466f94c722e6195c66e81d501ce30ca0eac025175e074e8b780e5004a33840d38cd922e607340128cdd19c220743418cdf27b22e7c3fc81d303be33440788c2d1751074e3159260839b221c66f41a7804a069c66b80e519b2338c66f8a55112610f466d81d30eaa33840ea83b90399075652a802519c6074c3aa81a719ae039466c843d19b6170c44994c3175225e466e848d03260ef432e41d3804a338ca61845a839b290c4bc8cdc834f0094a608ce2831b14dc2b98428831719d4a63417ba12e3aa42a0909482c73af42bf8e6882bb012402681ec82b700ac81e82911fc5054650293430a8a28a457d414984662e120a3d0e71d921504878414389b20b4c1cd8abe827f3004a348c02801f176435a800f137d040e0f6833102f232a426f40e1820603840004135828604fc09a4143828e24bc4148142828f22543a088c9102a16f20a1c047112a0394198892f0a2e1da456a91b1159a513429e802502830cbc5a187c9081d04fe02387910f3e1d1444a889301ca22140128377095617c409f85cb144a4e6c2528f9d1e7e279c1cc89671ab228246ad413f8f221e7c44a8893125e193440a8aef094a4e6a09ac895076504ce23288450b4a179a085c1b71a2d040e0818c231ea9040e189859a81c342e41838f7281ab162c62140d383ce136423f40d1a4b61a2a060c20307d502fe571814b05ed02c629887888117022c1fd8fcc8117022c7db83f7201d022e2008fc680ef26c42534065a2e6531ca76402d804a2aaa005c0e50e8a3cdc7fc8df7019200b4032807701f2002c6a3805507da4d9402d87ab0aba1dac0128cd719b233744e98cda811307a44dc407781ca3fe439b86dd01e901960168f371ff2271439b82310192039403b86dd0e0601f4362806507c6114a03bcff9005a2b043d5402d9e6e3fe44e28737046203246fb80e5005a01dc1a682710a1601f63b486c500161f7203bc9c50e6e08c49878d4720be11443b486c527f223a43ee402d9e6e3fe4016834d00ed00b66fb930f010200b47fc87371e6e039403e82331e6e3fe44e28081005a039403e87370ed211dc44f407d9a8e417a03bc2a90f5501960408c97005b23dc0168fba80c342d41779082808f009417840418082011c14a8132808f011c144904f0f2a4122023cec90f2a3b02020d0a1207a3aa43ca900c80574ccc84c82832035004e7628ebf1cd21cac5d94007912610f4009803d006a001c0208047005607b41998061077500ae02380410056001c01a803d002610f444980e501ee2f141dd8c25147a012448881031ce5011e02087790ee600ac0038035007a004c21e889301ca08b402383bb0496091c1248a910b3e23ac2ec806506622f1489a80c70ae2) (ReplayFast.packedGroup 6 0x25e43a2843d01ca45bc34880090c4e009411f823d04824ea44438b8a8483302c44384be847b00244e685e91816160c3c5881d008a07d4913422b84562734627423b8476059c34888270d1d08ee787897901ca1f8ca30422b804a12e2112c97901ca1eb43d182250de21f8c115833302da03dc1dd88ca8457089c44483bb0f99089e03f83bd1e1e0efc4e383c4844b25e4072898084474b6c1f58223061e2a0a111c3eb25b6175c1898c511cc508861179457038a08e210fc2f5108a15143d8420389da12c443b42019d720fd476041fd815600ba0edc309062d05460a881cd8aba00ba0cac0251ba1063612380e680c353040d84009804a45bc004402d83fa0732004c009141600b40048bd100c2219c3874061a98600260168c05032a00243e0853a80132f44030818d0012357c707881d01ca084c4058c8708ea45cc62b836b01a610220cac02d180a2f44030818d001222144bc8409032a2cac072880b0f8e06ce962802e832b2bd429d40d383be2a9a016c0e501a600b422c40d382fe2d9c5e88dbd005a45cc204880b01a64b144428c050c5a174c0308009015a06547078b2b103a4b542939224832b2f446de880b2982034a016cdbd17a205fc5b38009005a45cc92c84091016034c0ca8c8706821794229419581a601840c680091abe076c08384c9187e235469d94c1103a383a069c061031a00246af802f00d24da47074061887a07cc64380091abe383c26780d3032a00bc0ed8061112a2f444338d8d043e301431e91730d16102432985d30c52080c40e81b324ae1ffc100421f83e614ea069c1f301a6321a0cac1f3032a321a0f9c17f28022d9a0cac19501ca05fc5b38213180a33b498b8a3119221e84787419583fa19d40f9418583ce13541ea847c82ff0874602863d24d60854643821d180a06dc31e80091abe00b40bf81f7030a383c072893510162f4460e886708ea468c6c68dbd031607a40ca84b3081206344f78c7d12c2451c0d08585140200ba0c2ce4322ca30720bfc21d180a18f40bf89351c1905fe10a8c87043a30140db863d027a00246af92591016036ca618e0f033220740c5817f258a11443e294c701ce194c32b839d240612a4304818d248a14ac3cc8a5d1e7d05fe204880b043a301410a8c87027a00bc5a1817f24e900260048893004a06145b38b510e1600220c2c02500120614a618c04830b0094004853b09ca0474a0440098012061444a802522422cfa0c2c00922fe00bc072880b112a01fc0238f0f12f22f9434c8409030a06360128e00830b143c2e193e90a8e197485684ff043d00260048c5717a2207c0128e0f03be06140c6888501ca202c1108b67280254e48b98e011b7a0f1c2044221830a00941108e010f0604bc5994221831a03944058009004a307444281991c1e1a0c5e8867318ae077c40f85671296395c4c589f5043a24b46028203889a36f20c6c185004a383c3418bd10ce6002462b81df183a207c963880b0406115c1308e0109c2252c72b8567130e25ac10e8c050bf64b1407e818c840706140128009183a115c1308e01066a252c878418d8d4e00ba0c2c00918ae00947078c87098e2f440c6888510ce084c6028185042a0cd20c2c0e51016002462b81df103e45cc20494c70ca650ec7008d3b13de1c3c5e44009804a080c012800901a722140304009804a49ec0728df900121e0c70080d3112a2f4410188671b1a383c40e876b030a36f41098bb481a70094069818d990e01861098f0f18090026004802501ca37e41ca8223044220ac33c83cb22fe217406f800b005e1f945668e07031a143c030934b1edd088601282208447009444a822197a2080c93d88671b1a383c40e80e51bf2076c1098215180a0cd431e91730d16381c3299439089a38046de8d3b17a5080e0698c8680130024012927b1c1e034c1019173190e37e470381db042a084c19a8c05076e3c3c3298679110a50e45e888671c0220746c68d3b089a27bc34e8dbc8013009400482031bf2034c6438213180a0edc787867917a229443a587910001080e33b802501a607ce64381cd84260eda069c02509b20e948f682028013039401287831c020b4c3b5927b1c1e37e400491ed190e034c2e1802f07962f4440e81851b7a134c407930d1b1a27f44428866830b076c01287ff099a21bc4f7917317f1034e01291ed190e076c2b3867100fe49ec707868301a6203c6de87ff099a0f2c5e88e53103a1f5a069c02500fe36341e58bd10946425a004c0250f061df403f82d3005a2d9c10a8c8703ce13640698d4f1066317438c832d06620024129818480d3224c4bc843d01ca224c0d8802f00d245bc7878959047e1854347865510f61dac0f98bed11263c3c0728be312b21854449868f0caa21ec3b58f0f039a51a410fc193180907ce6438c8119061e2c4be4069887a03940d8802f03a628e46438c810aee320c6428069148632220e9c215008d073644989cd12b2087c30a868f0ed6423a0d8c02503a600bc449843d03620734a618979047e07cc6008d2f1c0107ce24980e5047e4b0c6fc8d2f17fd073621e80e5112600948b7802f1bf62f3c8b985290b86382423994c3180e064c10e91b50cba09d404281a6836310f40728893004a45bc01781cd1c1a37ec5e7862f0d0214a48b98e0908e6087c3b592df1b7e1ff40d894c3180d))))) (q (q (q (ReplayFast.packedGroup 6 0x43c3d58731006610f435685d90116025c258930d195e4a8c24e825907c605cc42b812e812f195c94d408b800a1a3a019c07f2511003e3bd925a801b120423f83e309dd0016072804528561e7c002800f112a1e4401986530cbe19842b7808b0dd21da418f809701a20a7429885bf285600bc07291b115f6225421e800d0292120c43241498b1209440df8150801b4e541c28ab508fe12bc006409781160394022942b0f3e001400788950dd21da418f802f23622bec019856f0cc2197c2c487910e32060c123824910ca2e140a48a1f07ce0c9c22a81ad006218f404b4183a85600bc07291b115f6225421e85f3037e0784128818283c30974a7e8b2318fa049c8a493cb09ce12c400641bfa8c6006c12e94fd081a06fc8518bc682a300c40388b22811701143cf80050656022c0bc821a811701143cf812f0066194c32c80050656016c32f86490ade0394a15800f05ca009400488950f2200bc3a2843d011614c42df81e1272a11443458635296e08fc0a8850f04bd078632f818502f21272097c9bf0582039a045c0330ca61e7c002832b00b6011433087910d16184c30b863d0b7e08dc160844b25c100ce3cf80050b1222543c88045285600bc21e80e526b216e42de8621025e1d7c38c80330cc61ed43dd8c5d064e52dc57d886501160cac02d8d4c8117094420b8187024e31f425884ed001900ce9ac879f000a16243c885bd025e1c642dc85330c3e184c44a8045285600bc21e80e500660c7c8d88afb011617cc0c1840d08321ef20c1c8650fda294a045c2470492219404580cd07c60f9c23f812718fa13ba0aac71728cd04c61ee8d7681171ef46bb812926221fb2019c7910b7a04bc3af85b90a661864310861326b200243cf80050b1222544428045285600bc21e80e50656009402d9169019e078407382c1126210cc21c844b019611f4040883d0066079c09881511986022c4339499097d0546012942b005e05440aa41318a1a04c457d818304023a1a0f0c28122f226fa0c1c7170a7e039c75b8e8505820fd4498844b010105567898ed31cd63aac7688e830e2e1c547d94151804a50ac0178ad90262054438b87150a8a42b47b4902902aa24da0a8d42b005e0cac0128ad90262016c21e85a31ed640ac857911302aa0a3c1ff8047075e24dc8289401120e1a4c34a937713261f8408741318a82150c85b8f71205a055436d842e825f0394022942b0f3e001400788950ed21ba4373823d02a1003e01787370eb20cac28391b115f62c742a181e4800b22543c8879f008a50ac07287d9000a003c0a8805315fe1cd44ed85bc801f016c95140058f2200142dc86530d1610f4022879f112a0ca4133812f0e321e4400285b90cbe08ec062832128561f64017874501ca18d431e925b0df601c400780512236060ca0081211aee4ddc058c4b1021d003e31a863d24b604c430a8009112a2214a15843d196e1164058800f008e50044e69377004a1e2c19d8c4e801f18f431a8895005e10f4072800e826302040d583fd08661152097c791000a16e4330865f0ca610f4022879f0652099c11d83210ebe50ac01787d915f61ad434586150c2e18d431e823702621ad422581e1170a04ba11bc0e7137e17d48bc820b0942206a0f0c6b5118a0f64097c459058201c413f812f070a12bc0874131912a1fb443288c50f790016022879f0652099c11d83210ebe1d64a1587d90f221d1430985310e32501c2d985310a66186430f86210c26225413380c52856001416081e101d2102c090827f22e61fac09883e483c3188430980c5112a00bc21e80e5008e446c9b281d9001f0094004823f16f6097a002c009285600bc07280e7001e26fc38b85f5047250ec11b8047010600140f08269804a373a133c22f262a26fc073423b8f222cca0fcc13107be0f9422a41318fda106c1198186808b0394022804902621e7c3c881f303f24d6c89a8c29164507e640081f382ce2cca098c04504760124072875f10021a44025c0f90c264f7a022c74501ca01140fc86c30ebe012c4bc8efd0fc600bc0988f0f01720eec195802512f2011c21e80e5093a07cc11f874704bd04c6072804b12f23bf40228f0f056629da025d17300961e7c3c881f90ebe1b0c02280e50fc600940048047009a2ccc03380b5048e3e643f6815880971e7c2c4879103f21d7c3618045087a0394195802500b645cc59987e300ce45a4098847503e6086c83582670c7a06dca6381e90ca231f4498804b0146100c0734267805e22143a2823f04be536c5ad425f9bfa1ac46fd41f981ca45bc8b984b503f21a4434786130ca634942dc87690dd2002a0fcc79f0f222ccc0fc86e9065608f602d881483f345bc072879f0ed21cdc1d3832a808b011437483a7008a1ba411e80250012225444289cd0012500421e80e5181612fc3fc885b048e039c8b984bf190219bc00487e3175a160c3c594af005d011611e879f0b1222543c8888528021d1421e80e50656009402d825f0ebe00248b989cd0bd23bf43f18c0b175a160c627878b048229f440e802f0c5201141a4922703f23d0212fc73705ca205400c8027164508f611e86e90dca1d7c005868502d61eaa005c79300164cfc181880d00110966072831f04b21da211ec97901ca1f8c11e42598d8619e457542418ff21f24335881d2082482211ed4011e1e) (ReplayFast.packedGroup 6 0x16f42dd86210a66046c3cc8209066205d424e400f809a009c006865326b219d433c822d000a10f40338127056e0abc04b87a7001e0cc43ba824b048e033c46b86c504361fb40659401143e13ba093c00d02360024442804d022a00bc33a86790cce10f407280e7016a1c5c01289cd28021e2c2c18c0b29fe191208dc04d022a001408d8f0f016d046e15b82af0f590456072800d0cea48bc329852b0c7649143ad8558804f03940068675245e194c013914126b65282013c0e5001a194c33c843d005e009c9ad85bd0b761dac309811528021a440048885139a130c60584bf18be191208ac0e5004e0acc4654027805e003407280530cf2199c21e8027280204544ed81690012046c44289cd0986302c25f86450a1e1fe43e4925d10b61c5c0c6411b800a1eb415a812c822b009c00686530b7a16ec309847b02ed033637180cc821f3c3c3cc8176804f003407280530cea194c0799135018a16ec3098621004e076420b8948819b091c8f44027801a194c2dd86210cae082440d400d81ca00340878127004d025e03f948a804f025c0138005019a1e9c1dd810f008e08d4a6380e70012458401789970172068c62540cd821e0034002811b02560454072800d0b6a1dec3ba810f012e235c066821a8237001424e81158d1e1e64198410f812e009c002843d01ca178464e8885112a1dac0688008819b08b41298251019a2462068d40122e645844e6802f0986302c25f8c5f175902c636c8ac8812f00340728097022a034404b800d004e001400783bf02d62984a15868b005e184c0258d250271025e0068027000a0394404800f06120abca158005004e00340728809001e0c241578dcb00fe00bc8d8804b198e1d0423883e080972bec30588030a7e151426b8ed4801f1e9c64f8330801b003402588010096011c0068027000a003c3d38783016208b419882eb146e2fc43a08471009a18842998ba10939012e006800f01ca05d439d804b0d150036058800d10c2332c22c80b1001a079ca008027000a003c3d3877b0eea08b4072824b048e092448c821b0ade03cc198400d804e001400787a70eea02c411680970496092400685bb093631a2006d1610162009c002800f0f4e1dec11680970ada092c62e8249048e1dd43c187ad112a10f407286610ade16c40068025141a043c3f68d05143e13bc23e83e720720564023410f845a0c9c56b823322be20140e284ee812f009c002800f0f4e1dec3ba8783016208b421e80e5012e14ac31d91410ab248bc37791e70d8a1f7c1ee84ef1009025e0138005001e1e9c3d680b1021e531c4428895087a1e0c01281770ef61dd411680971652094c08d8c5d0d8a1984509800c821f00bc007802701ca011c087813101ce1c5ca93880a8263011c01780050f4e1e0c072807901cd043e00280e5009a33dc079849d066101e60418eaf2a4e0e741d18d58801f02c411a8005087a03941ca807f021e05240c1800f077a0c5c1dd85f300f22cc434793cb0cc2277a03cc02f008e039c04180090e2e0a6447989d500121a3c4428811004a3412007c02701ca043c8d8802f02e60c241578afb05360014058807f0292060c0a8822d131e093c126800f0f3216f409a87410c15003e34486850c26003c03c877517e204c43624183912a21720b9c151087a02c403f814901ca043c8d8802f1b96009c0029401077e05cc00c804d15f600240738717100632843a085bc82e708b412d82570d5607ac9e5866103ad05460a48dcb01ca014c69a83228293197c2dd89df24fd02c60588b330f321a3a087c9fd0f32450a058c027000a10f43d387830ef602c4198940313ed02c601380050f4e1e0c21e80e5130602c407b9401040502c601380050f4e1e0c3d68885087a03940879161005e46c42f9800901ce1c5c05888cb280213b425889cd21ae440c85384fd0b0502c600287a70f061eb444a843d15f60524a0084ed0161052607380e5008e549c60a410f848e009c00287ad112a221421e88650331009e0729161004e043c2b78149008e054415b82b105d6014c07941518dc61c9c37e87010b7d052601391610dc64b6439383bf0975043e2de85bb0f2a49fa013c75d004e043c0a480cf0d16531c3098d2505ca54d424e821b08ea091c22c41498292001404583308293043c072812780a64c62087d1610e22001421e80e52802022c3d48885112a45cc00489cd0986302c012878b175a160c33894fe81a3014c07c4097801220f43fc808101ca17cc411823f03224a72045c7a10d1d009e00280e500fe1e0c02d8331004e450c295863b28de2972013c05b0f0601fc1168027008b0e3c15081f0804f0394002807f00b60cc43c1822d00a6049c013812101e5002e5078a291d020bb474f4005800a1e3c3cd8032800b0014005879300671a4434786131a61002e00280450f56002c0458653006604bc9b684391e5500ce04586790cae19543288045000a00cc04b800b0f561dec398942b005e03944bc94b715f610f4374825915fe1b143b480d109da13a443294012292094420e804718fa0baa068cb851e1e231204bc22f045a04ba005c0050d1e025c00287ab0ef60114a15802f01ca25e4a5b8afb0cf2002c5498b730e31002e33c86570caa025c00287ab0ef600cc9e7930d0e3231cc951858f0015025e0728045285600144bc94b7005e)) (q (ReplayFast.packedGroup 6 0x14dc09e800f00f60034002843d01ca004402c80a31196039c0f683330e2e0e5403f821b1e1e531c44287990ca616e4293844d20d6205c4ea88f312ba0a5c2a585c904c5028e05180cd8776309202cc00f001a0014400844903d9004629b813d28c202e45ff81ed0b920452007c125005e03343bd9173001e016c012843d01ca0044309863d17e227dc004823f079601643888097008e50040198075004d025e11f8009023601d45a34059819a003c008861317e2016c21e877b13ee0f2c00480590c2e1dac006800501ca04bc3d688850d0e034424e83c1234501d65bc87c90ff2221c0704011824a00bc0669173001e016c012800d000a10f407280110c4214cc2db8075123a1e643cb86891276195c04b83bd0776011c24e80e726fa3c3c1088a6309520cbc222810f801218bc38b87db047d025e0178a9f25b61d8c00c85450a7e147c75e8e83061a39aa03ac0cd002216dc29986190c3e1884092802f0eea1dac8b9800f00b600940068005087a07b435c8ca5079601d44428795001204bc31793030472332c225883d1a0a113c983882280eb003c02d80cd000a00340f68ca50eea1ae41e580c9002216dc3108125005e45cc012843d01ca1a243d686550cae1c4403a8047093a446c69e8cbb0952002411f862f02361f6c5a34075800a003c02d80cd001a07b465287750d720f2c2db85330c4245cc0128231087a5004632810f00ea266c1ed84a9030e062411f80cb004d01d627a946508a900463488005001a01640f680cd001e2fc404b80e92802004402d843d0ef627dc1e582d90eea45cc1188795025e01d409687ed0de21c72096c44b07aa190432c8805088e088203ac4ef10ae09fc2dd80750cb220143828624812f0014006805903da03343bd800f00b6039410d92f90d221e54097827f08964df202cc011019a003c5f8805b087a1dec4fb83cb024a45cc012800501ca1e641de83bb00f2196c04b8484802303340078bf100b610f43bd89f707960b640929173004a003400280e50ad2493c02c84910f320eec20f80471e1e265c0088485065d04960669173001a0014072852b0c76528495888cf00aa07b2066c12d019a458401740cd801e04b40989173004a033424e94c7047e0024023805b000a10f4072811b0ff22d1c5bc81250f92221c25480e125fe1c4438b87a701ce0eec1f08cc68263016c002889503061a14415869e825b003c066849d0436011c8b980250462001421e86530cae19e42dc85bd248a184c3108533019e00bc0bf820b095204ac0928b46825734f4a1f81a100610496317823f0f92046c3ed8add0e221c5c3d383bb01cd046e10e8c08822b1d8c1dd40e1a4ba2a2c287819317fd03360668653248a00bc2dc86130cf2199ca009173004a001421e80e50d22002444289cd0bd2130c60586450b061e2c66987f909a249744f2871115123272066c7e70cbe0014007805b0fce1d041de87a9110a32743888009280245cc012843d01ca060c8b094c7139a17a411f8c0b0b061e2c5bc94fe81970024a708033824a3022007d173001a001419980e5001e48fc02a852b1869003e0068005065a5284017800f112a1e843cc80330fda346c10f83f3294200bc0068005065a01fc19980e5077a0eec023807900124be4073827b0e2e05545318e7b1d0e09147704033801a0014196800f0f422254a50802f01ca00cc1de83bb008e01e400480e7004a1c5c77281411dad01e602381d5005d00cea50802f001a001401982f4801f01e48b7800e80f301e4a50802f001a0014199832d01ca20dc065884505ea03dc2a283bf0dbe1ec2065c079294200bc0068005065a0ef41dd804701ce020c04bc0e7106e00bc00486df0e2e2bec770883f1dcd01e6a50802f001a001419683c9001e121401983bd077607540234033801a0014199832d111221140b485450a822ccc3cb8b1e801f5284006800506660cb40728025001e50047878027971612fa007c0f70776196a006c00501ca003433c8675245e009c08a802f001e01e40198047012e032c06683bb01ce020c0708485004a196a070c0e5001a19d408a802f0066011c0078097000a48bc01380cb019a0eec07395270cf2195c32a8cf30902038460a8afa81c3025c00280e5001a19d49178027022a00bc0078033019603341dd86ed0ca64d6439340cd86120ac402540cb812e00cc15681da812f00cc0238079001e0454013800d0ca64d6433a86790caa1944116800505d60cc43d687a9242e033c10d849d11ae327c128812b25a231f406580cd083a18544174033801e009ca6f8079022a001409683bd00f2003c08a802f004e03940068675245e001401981710f2e1fd40254079801e04540178027001a19e4333843d01ca2214004862f00f250040bc89cd077e0ef460584bf0c8a039c54e87c90e2e509a03cc00d0012003c08a802f004e194c9ac800501ca011c04b833100b6086c070824704a6039c393871700f103860e580e0812f011c00686570ca61e642dc8621012e082c254811b055a039a093c74b17fd046e08a802f001a0024317800f0cea19e421e80e52a4e1c5c0128c1910d61f6c6fd40978f4201fc0238115005e0034004862f001e009c0728675245e19e4002843d093a012c1dd80e72a4e1c5c0128c1910d635646fd84c3099e1f6a007c027001a195c3298005001e) (q (ReplayFast.packedGroup 6 0x3dec3968f570786018c038805d1e4e510412e834f084e3dfc35688fd080a22fc88f8109086207fc7b14063817a020202ec0571e0a006c7ab84051efe4d743db91a1086227648e24037862e0c8c79a80031df2030c1928f7b017a479c7b586d30a0a1cb41148f57008e00dc793805d069e018c21388f923e6469c03b8e6f028200ec00d8057002a3c140c7840507ee144c7bf8f4f01064d74210826480ef0c8c01b8f2700ba02f47ab8a851efe10146d08f0480070c8c7b88323017a479c09283251ef63dac36983171e6a1cb42bc874f135a26bc8d691a715a639bc026806700ee02d4167853700061442092c16b01ff3dc42ae8e6f119a00ba05ec323017a3c9c1de8036817b0fcc1de805d8102094418b83231e6a0c947bd872d045a0524737805d00ee04fc21382cf1df202f40338d6928d901de191831702623cd202ec32301020c5c79a83251ef63d5c0a8812c806f0c241918f5703b63cd41928f7b006e3d8c230815911f610d402e8f4f00e205542538251106e210455891c51efd01c67a78f5707e601c47bf84051e0a10cca3186ad223d01c61f989e90866542202ecf7b1e6a3d5c7b184610786049423c8ab107f20fdc7bf83671e0900de184832303b63cd41928f7b0e5a3d5c116804706da01747a7846300ee00dc7bf88f92636541c1678f05017a03fc1fb8ef9010201c4a9d82510c6101761b6830904f20fcc1288154806f245c114872d1eae01dc7bf931b1e0a0fdc0be89bb07a610843529385272a09dc7378ef900ba00dc0618014824b3d5c23183f302b223ec21a812482b3542c1a98f7d07123be20aac30906463d5c0ed8f35064a3dec4f48f7f10821b440aa8f6308c2129c49c88a722610556184836d06b2110c38493951efa45dc77c4151827e118c2068f4e82930c24191804702c23dc20a0c30906463d5c0ed8f35064a3dec12e94410d5a1b1c7bf8841010244c420283f9135a447c7a7919f235a10cc21084311e4e23847b1413f91f610d47ab83f3024b049425341319eae11742318f4f08262c92096c72d1eae0cdc4d5842708c23be41b98f62822b1cb47ab804d11fe229c08a8a8504ba3dfc3638424822b3d5c08a8125908210647bf411587e623ec21a88ff114e1cb47ab8751094e1b442318f7f082a3d3a081c63b005d03864fe802e80ef0fe4368884100ee1d32068c0251905027e83790710a8214fc74f907319521e6c051406d9a4e162202cc02517fd004600886130d220024008806d000a016405580a9005e14d488a80e70d521c0438b809f0f4e05b41de8d0325b5027e008806d000a016405585350152027444a823101ca2a343cf898515f205d46a680cf027611d407040598022184c34586570caa45cc449889500da188403d800501621c4c3e280fd02d601640178535222a1c043d3874501a101660b5806d0c3e1884118854f014214b435784970f4e1cdc35f87190ebe07e2008c23101ca004402c92a31a8e059c0b6826d0f52027c04a8c6527fa02c204fc05900224a8c0b687a70f5209b40b38049019208c4058888f27fa0ba404f90a48163002444289cd000a02c2053c009110a273400289b927fa02c202dcaf700190166008807b04620014072916f22e6016c02c87450f3e1e6c77e817501fa019c0679169027611d4053802f01a202a4070c08908a5034611f8893110a002400280e501a200943fc80e10a92097a070cdf529b62f3a068cc190a9203360128e04814f18ec2ac40598022001402c83bd02ea07b40ae87a700ce033c68c86af1aaa04ea02cc0090022016c44289cd112645cc00280e5020605ac1df87a101ce029c35582e300b22184058c00d004a2bda053cd0325b61c5c017863b01424e4a02cd17301ca0b941718019266a271c31d85590a064724375805880b74b14787805b0f521e8c1df83bd138e4294172405b9e1e4b148b780e50e6e016c35f8181077e271a02dc7371e1e001418d81750f56019c0679535027611d4007401180221cf43b58231000a039402d879111261e64006815d140e05d408b86af18c6033c46b85db234a1a1c63d405b801245cc8b780110e7a1dac03d800501ca4b1434882271e1e00bc30b817500ce033c64f88d70276254c23a91290f1a27e45628f4d0e8a0c7c20f8189004a08fc12f89a1084604fa008c73d0ed608c400292a30192234402481672272223c00687ad1e1e3d343c69493001f0afc22c400d801245cc8b780e5110a224c4e684c318162eb425f8683103a2b2410289ee800b039421e8005001a003c0088047004a016c1de81ed02ce07cc3b5916f0012029c2dd86530d1e221406840a7801245cca0086130a561a4401788850bd227342618c0b175a1e2c0588b0e80b700440238005001a003c051805b01ca351c3a081ed19d205ac309848881470cb40b6833280b30b7c20f4011802200bc295813d001e003400280e5014607b419980591e1e531c3cc8d30814718ec2958a5d06e90166008802f027a003c006800501ca45cc02c8cf525ba07b405187970f424a1a051c005001a039409e800f22e6016467a92dd03da08c4008802f0c7614ac2ac87e3009e1baca2782250f32175202cc011005e18ec295813d001e003400280e50e4a029c2ac87e30dd622240664011804a002429b813d0022071c00780b9001a0014072805928c20eec0f640118c5e) (ReplayFast.packedGroup 6 0x3b40718a5f196a018a00fc04500ee00d40738051278604c4121800f110a329c42492fb02ee03b4035801f0062102c0398009139a0344037863f25620694a09406f898600bc65a93e9175a18e42fc406b8c7a50fa028c06b06590116073803500ee0114196805100d704fc4b2405180a200d403b8045198a038c07680e70486003c4428167015614240178009139a1c5c03584c321d212542e180d080d74d343ca8711048614241968885139a130c035806f06f213cc8b9864280df020444289cd098602ac017862f01220e4c25484532846302c3fc8bbd19f612fc5d68639033e03ba035c7950b2e0e4c226889309d5011601a805101c603b4073813100ee090c0078885063a01ac3ca88490a120d8400489cd00de059c055804480df130c2ff943f23fa034431d8491175a4fa4017406b806a01dc121800f0a1204b2028c03501ce04c403b8243001e00040288ca704ae298403580ab005e01c4179809f0192022406a406b80a22984653806280a301dc073803502621d241964035801e0144024803501ca21fa032c717001100d6028804700ee00d4072935b00ca01ac05e909680d705940a78f9a80cb0094002804700fe1e640808fab042a2bda028c0e7008e003c032801900aa014405881b7000a01ac004806f005e01e438b898d0f423b02058ca01005e020c00487171d821e8407f406581ce003c02380e5000a03dc06380f3018a2634866807f0f420c8c0128065020239ca007c07701ca003c02380e7103602e407b92f9006a02c400c8029018a263402f807f0f420c8c0e1827707d502c60048895008e03cc88d805526ca01ac01780250e2e025a035c55d01861e84084406582c2406414990e88083030c084402383760c142a09016801f039400780e7022a04c409280e300ee090c4428023025a1e9c6388c6300821af402f820927fa002404a865722e600dc01780650e2e3f44561823f21c2177c87b404180822b440bb402381ca003c07381150262049403b82430e224b4c011817700d6045c6aa8c6480d7221444a889322e600244e68bad0986302c25f866f0c05008e007879501ca4d2c073811502620494071807704861af401186170c3a188c0e28c711dfe0e3c015402381ca003c9a581150f2a1af446f80e7026201dc1218149016e0b54011802b912602c2011c02f0d7a4b4c0738c61041206c4254841910be45cc0128d61021e358a007c00f01ce039408a8131024a038c03b824312ca00ac09686bd00d631c402f400f81ca045403b832d01ce04c409280e3048604fc01181c5001d008e07380e5022a01dc1218131024a0cb409f81410d7a1e540a480b7004622548b9801129da1b7c1c9841f086211620a4c711110a02542ab805f0012273444a889322e61a2c5d684bf1816199c301414181c601ac597939d0e0609ec632854f0e42155c0e282d70bb606a4312413f92b63ed40bb413180ee0574029896512b60cb47da9276824b01dc0728115024a348c12180f913b603241968dcb194e04b402f86170c42188c97d855913b904b69da800c824b298402a8a4506590456073807702da0ef40b4807f0f321e846938d231a52018c53c805507d603e459182770872032463181bd08ca04cc0ff80d0821b48048b9949a8173479405c920125f100ae015815b2091042684b81611d5103fe0bd80c382ca057c75f40b58e06256c073407795761e6c3cf80b500ee059c4b280e680ef02d4062879f0f362aec023807702ca058472890991d52012435e8067114218fc073815b045e0744a3991970bee478442340778f3e01dc84b40bd829a3e9205ac8850f221e6c3cf80b500ef01dc07340b5a12e3e6c84c814f008e05dc05a80bd064102d67cd814f008e42742d2905911be44bc4de88bf0076043203bc79b0f222aec1ca8965016a0a44874816500ee011a05ac3950f362aec4b2802b0f22406480f901b1fc60594035804702ce3e3c1a580b507420c8433e8ff0816b1e4455d901f20323e3c2d280470f36406c0618ff1016a0c82061cf8f008e221489789bd117e04344e681ff202a10e413e92d91c0102d655d8f8f254627141bc91ed202a07fc3b38c8280ef2aec0b680e70056059c09e829121ea43a47d390490b4a01ac03b80b5268602f60728d46816b0d2c1d58321120e4e7c839407786960e8427b832121ae41cc21c846d0e5e09f447f86f31e0101c684b90990a7e4252031c55d15f600ba02fd3fd170d017674c8b5a807727340044037a2e6140a00ac00301ae298487082fb0626420488887f726d605c2001c0030612298400a816d157615740178afb007601742a0911105fa00dc840405d80062984184801502da15740178afb1576445c17e8037210900ee0018309002a05b455d8881006f01fc9e14015800600547378c991eae07d420b8f04802b000c7ab801517e62c9200ac40d002a3dec0018a611ed63d3c20b84191e0a066c7bf4015802a3cd403f8984802b3d5c0018a610586200c3fb80fe80070c8c19283171e6a3dec39680bd23ce3dac0018ef9006e0ec400a8e6f009a09747b886a90af23c647938115084d005618b83231e6a000c77c80c3017a479c7b5850504520c947bd8f5700be00ec02e8f4f08c60b3c47c88fb002a10d40be8f0526363dfc42083f9094d017619180031df2017c01b813d062e3cd406180bd064a)))) (q (q (ReplayFast.packedGroup 6 0x17201cc025006f5304034402b804a2d6a010c0251691006e10984be803318fc017401580fe51f2009c2530ebe0cb2008c009004a00cc44387f9179e301c0e48dfa8017009463540038016000c03f802a80173c3c0108003077a3c3c005916f004a00442528eba80231294603400b8016000c4bc80e500fe0ef40038011258a45bc3478025001208ac009930d086204a2009c0070fe612c4276906d21a60b142b5400b877e039c001807f077a524c40380fb00162dcc003816d0d1e004c32a9485039e1e5c0208000801701fc05987930079000e1de83bf00161e7c00a800310f2001c554916f0d1e2dcc16f812880070054005879f0f3a000c1df80e7077a0b6c009d2c500250056005807f077a2054951801102e1002e00183bf01ce01fc1de800b00321e8401b801b077e0ef403f800b02d2344400a8ccb08b100de54a8a4b1996070c68b401b8022088a00cc00b00060efc07383bd003205a40b58139152a00dc1114019877a01fc0058a490032005466580208033345c10681c309d10056430810a8017000c1df80e7077a0ccc0518169000e0bd4422800b18b2140400a802f010a15143d88797204204cc7878c00802b4b14005c003077a0ccc0b4846501460bd41df80e700fe1e643d090210bce04cc3d880c100460a4c1ab835f1fe610e40728d2304ed000e1df80e7077a002c06b8abd1202000c009c065005d002e1de83bf001634cc35b800680170ef41df8a61045a039c03f801302d6001c0058419081a002400c8a1d027211d422c8341005e429438b801500060c4c88b85411dc100661de816b000e00643d0808b10b204a45b9400b877a004c08b83bf045a1e4c3cf800b0036121c009816b077a001c010847522de2dca010c3bf08b1004e2cc822d077a0efc20c81711a8a013465486ab0042017c0288013165100861de83bf14c208b403f801700420704172888f0412217c5b980070002025402080550c1614fc01740198aba012c01740138c42185c5308ca90ab1002e28e825a800f002c00c800700262af40314013800e018c005808700260064005807f0f420efc46880378d561acc2034013806e004a011c0251ab5004e009800105f2002c00382f5004641ec3d080628047221403781b28027001c80b801300163a043d090190a8206ca00cc019006e0ccc000800b00fe008c003859d00c61e84002806b12f2023c78780428033001c00580190f3a018a00cc00700c600e400582b10f420c24003859d0dc6096c00c800100462b3400281a71e1e136c021c1b3010a016451a874b27d22f3a01cc00b0046001c000805500720ac4184813d00021b4c163860a8073000401c80430046002c020828d00a501567a982ff20dd014e29c80e6808341cc17f8f568073002c003806300fe32b2011c023006f002c3ce80128047002c734800106223a0400381631d7a2b3400982b10dc6096c2ce805710d639dc2ef8cbd1d8d004e03180078016008c00080390612010402a8041001600e418480230a7200dc020800b00720c2414080470046014c3a080e5000e00140358013110a01c431d85610e0e1e8a038c0050e82391c03891b1002e006424c897b12be0b849278ef50cea19940f38a1880a70da45154037807200da009c0471ebe1e843cc80131eae3d542a28053005e491453240559cd20c441568e8080a7052c0ab8ef48083039407b8039801603940118039077e298419980e502e245cc0678a9501ce124411187a1258900e61df8055001e4b148b9851e806f054c0234023801601fc3cf80e50f3a00e462a94b725de005c31d9163123d002e01b8023001601542ca807701ed002e020803701ca002c0298077a5f603e2005c0370046018c3cd80e51e1e1b746938077005e002c39b8769127601e438f80b480f31b7407287370ed2271406492a30f36544c491807d113e1154119826f09a635d2005c17b00162814037854105da405a03bc02300c61e6c96240238046010602080468047039401b802300ee1ea43d38725001d01de03b864f065901de011803700ee3254530407780c64aec6534023800200dc017802300a646c40bd82f30e9201bc74f4023805e00dc06e81bb00461514709897e80470374000802302f501be837854120e100de0bc8047006e057c5728046806f036473440138026018c01b812e8073004c03183eb01ca2782009c1a701ce018c1dd80e5007200bc8d880710032015403780010ec62a7c96d8545002501c68d89269240e222201cc06307760394023807100722a02038c06307760394023807f00e203dc917807700f21d8c12a814b028a39a203cd2ef00321afa03bc0bf267501c61dd923b0c6e026c03b853700fe25e462a8799000204d4038407790020eea038cebf208e43b487488350d922694461919f20e233544bd8fa480df039462a94b68027004c740406b8f3a1e840d3804712f2039407383bb05621c94444802f249e20043b181570a823d4a022c1ed28be0caa01ac16f1736011a00fc0251ab1003e01a800f01ca0452007c035001e01dc12180e70262011400f8167012201440b38243001a1dac3d3889301ca029c04680e280a306dc02f401f806a039c03b800f00a2007c03591fd00de03b4917806280d700d4073807700a2007c035806f94c2018a035c03501ce04c403b8051003e01149e18243001e) (ReplayFast.packedGroup 6 0x12a017c02f187a019a023c179008d02760ba8046813705dc023406380c6011a030c061008d02660fe8046812b0ec402340938242011a048c11d008d023e0498046811b059c023408b822e011a044c119008d021e08f8046810b0444023407d81c6011a03cc0e9008d01de048804680eb027402340718226011a001c003008d01be0f180ea80d745bc25a40698a6e147a017c561005d019e2ad802e80c702840174061815a00ba02dc099005d0166052802e80af00945f74055804a36c2025c02518e9010e0128c0080830094604403d804a376201dc025150d00e60128ab2805b0094535402b8b86197200bc037098500360128c0104260342005c00d004a002c00b800517d9005e00580170c7a49ac01d400b8016003400280d0802f0014023800b001a00b2005c00d0016001400b84750329005e026800d000a002c3e080cd098a00948b98009176e37fa006c025005600248b7801b0072003444288871e1e015c604400da2de00e400d80090b46002c19b802510ce02040068017008e041410e844d0da9005e015800d005e170c294916f0072006c004856700160cdc001801701fa041c01e9173008205d431e80d7148608fa01ec5a3004a302c57b80530ff2169a00bc02b0b8645bc01c801b00120094353859112d6451c66984b6801b45bc01c801b10ce02040048017001a00f44e68c0a801b00ac8b780390036219c0408017258a00242b386710d02002c012876d00a6324c4f789f3040a25bc02185af0c0a261c0ef800d08ea45cc6e94043a2de006c01c876d10ce020400b92c50c76002c07e800d0083070c3e2403d804a2acc005833708ea45cc6ec8e0b068234bc6044017805645bc01c863b003600242b985a300160094023810501b6171421680171f4a124c6ec8ccb2215005e0128ab300160cdc09b9537178a070c7aa8e4923f2124c2528dd909aa061444c8c5d12f60b64390801700ce289a019c025006500de109805880570094072916f003600ac4498dfd0012324c4f791470d2e00dc8b9886a806f009407288931bfa014c004888522de26dc00d402b81ca00ac023916f0036000c012897910d600dc3d687ab0e8a1dac96280691bfa00244438240806f1c4496280e512f221ac787916f0036009401780691bfa01d4004402b81ca00ac00d88952242087402c402b806e0094072802b1bfa002c23a91731b9e00248c2886a806f039401e402b81ca002c3e0803c8017009401b83370082010c2d18055008e039431e8025126a006c0058db71b8210b4004400b866e0104005920b0086168c02a804701ca00940158dfd00a6307c1b189f301ce25bc2d6802f015e11448b985a880570394020863d001624d42f8801b066e010c2d1805524162f140db8047004a159c06d85c50056062c705805b12d62584025858710723d5202dc5c5126a006c08289450a4e392400486250f92255c7bb404b81b625848a38697294a143c01792c5001222144db402b80a6012c4e48c1e80170cdc02080430b46015402380e5026e002c19b80410086168c02a81d280170cdc27781050016130c0158fae80ab18f40128f0f298600248b7868b110a0ed400d86550cae219c040805b0c7a06dc0dc8bbb0e264f3c044812a8087015401794c100aa00bc8bf801b004a00146dc80cd099645cc021405580aa018400280cc80c314dc012806880bb02a40234055804a00146dc84cb0082062c31e89350036009400280439bfe2b7c0044041804a010401c8005008601547024043808200e40728025008637f402ad16f0036221c004404380aa010401c88850086015e0d980250b860874023800312f2382c0c9865c80870104442802500a61db40218057005e07bc4bc8dba80af2df402040438eda01040298885265600bc8bf801b12f2010a02ac041007200140728885004a2f7c60480591802014c99581b280a72074026404b8b8a16aa020c04100960094030916f1b823024029801a80970134012804b000a36e46008053a2e6002494b823e8097012c026d16f0035012e8b9876d00870024307823e808345bc40d801b0012009401d800b17324a5c8b98bac807b0854261402d842a0342015c4cb0992302a013c4a5000d008633c80250059006e01c8bfb004a00243fc8005179e00840158c07004e22144bc8e090326006c4bc8e0901ca37ec13092c51ac254fc01740278042009401c80e51bf600145e785670be22fec341803d004e45cc8f695391c12375c24f8dbf0ba60102013c02500722fec00487f9000a2f3c010802b004d00f6012803917f600243fc8005179e00840158c07003600946b0803917f600243fc8005179e00840158c0701ca37ec8b98e09032654fc0179161007a12a42658c2f1b7d00f601c8bfb004a03946fd802122e638240028bcf1ac200243fc802b180e064ca9f802f273621b44f789f1228e23d42f1850d2576039c4b68dbf08ea375c24f80d28057000c0728dfb0ace001431e8f0f298e22142f48657079a480c866939b095203f4a8885270a5200bc055810d28d500860108675298e00aa010c047004200f44428025007203946fd8005179e17c45fd80090ff238242e98b470ace1a0c01294c70cae480c25484671ac21d4ca7b8dbf1bae127c020c92d03be484a01ec025008e00f433a8e09036600940728dfb000a13c45e7403d804a)) (q (ReplayFast.packedGroup 6 0x35c013807d00f2001400180230136290c09d810300e600ba003c003008d0006003800122de006c013807d00f2025404d808901ca024c0078493005600548b980110019005631e94c7287e195432b93cf0061004600a801a801b124c015917300260094787800d0d1d003e06b91730026003c78786910d1e08fc30a81030caa01a40a38011295249eca73400f8012006c06b8885001e114411f81fb162a064c00f4007800245bc00d80e50026001c00c80d70052194c8b98017011a002411f802d0d2249ac0fd8193003a0184007401d80f645cc01e8005003900b60049173047e01ec0128613020616ec01e8a43003a084c6414029a2e600943478885001208fc0fd8193076d006600c868f22de006c003917300290066027916f0036124c015800722e6004c012800d998221a425481f5019608fa003c001009245bc00d8f0f298e017403b86550cae003c027849300fa00ac9e7848a800345bc00d80e522e6004c006804f000e000c036809d011201c400094c700ea195c0188bc303d2103460640018012013c00b823f01be1d2c3e4800100d63d72006d16f003645cc04a8047001a040c04c8691002b004c4498009047e268c019400d812a011c03d809d00e2022407e8589009603948b98013002a00343288657003218f403a805d0062039c0da9397033a2f0ca39840d080500668b9802500321d0c3224019804a0064109801d804a2ffc04f80428033320c2a48c80801b45cc0098025298e08fc0068549006e320200ac03d00d201e4023400d801a004e0728013002a00ec01a801900f2035c016801d000645bc1218009003631c4014809123d6082402f809b0056195c0478493001e1a3a014c005001600946a58d59004600a45218bcd020649ac94b40358026005400c8003013a0cc40f6804704a23554418402d8032021403e800301390056009801d002a013200ed1730032002c0128d5d154a0254048809b00de08fa00ac0090026039400c800b004a0054973940901fa0244043808b010a00b46ac8023006201e4001804700f6152403140158026000c3a284a914fa18ac3e4801301ca19cc8b9803b0016009400a809b008e0244043820701ae1f546a58d591ac6008c4a987fd148600ac08181cd103e124c9358218802b1d142548a7d00260394005802500f6005404e80fd0122021c1038d591ac6008c4a98549005602643368bcc802b004c04693fd00320c8403c807d0076002c00e8031045e00b400a8038803b023c03b8458803345bc027800700360394001917300da002400c8745003a0274a048d23009212a4028805f047e185c53e926b0d222e4400fc893008100768b780e522e6000c004801900d6006c027800700160094048808d102a35743e4853c803301b48b7801b009e001c000815d0e96007c4358b8d041e1f2425484691831004e01d802501ca004c31e818b126a006c01a94f700fe00ac00e881f08a2006407380090c5e1c5c01f8885112641ac2af8e0b2a4a36ea01fcf0f002500d6009818b0076002c0128d4b1aba0024014c025001618f449a801b0ffa3c3c44288930abe358c078802a802745cc0058025006a08fc00480e5004a45bc00d87c90026013c06c821d10262ffc7ae874b00d60002009c045047e174c07281dd001200140128837002600ac0ef881f043a01645ff8043110e171406d88ed18121d1401f4013808a01fc26c82d310d2004c01480e0808b01fc07281dd047e0024442889500360164015804500a60b4c0094053912a006c44988850ba603940028025009e036410e804117fe010c02985c50e96191a022c009110a08fc44a801b00b200ac0f384d9181e039403f801d00760094022821d102603d4093867e808b050c22c402981ca01fc00e876f0036039403f801d047e0024012809702361c5c44380e700b2050c015401d805200749bc85888077013402a8057007600242269173047e011402cc7c90ba619cc0728005004a077c10e881f2312010c51d8bfe80af1134012888500aa00ec05d800922de006c443811a80ab002c012804d106e01543e084b880ab0134004844d004a002c5e691731aba34bc022c475005500d610e8bcc803306dc0918019008a50fc0ec81a126f2304401a4045836e048c02c805b26f22e3402f80311aaa0112027d16f094a006a011c00b0045007e005801e80970254049809c807b013c034403b812225a2015c067000a0654072826900ae000c8b980a3032600ec01581b28077015c0518193007600f444a8009186e006a01dd4970096028402b81c7047e002401d80e5000a224c3e0875504d206543488055003606bc081404b8096084c02b40a180ae071c11f8009156206ac3e7819722de21945a74067843a015e02b80a5007a019c005821501420e7c02540a580ae02940c580a2814b029400d89a3001102964998056814700946e940a1804a3542033d4c70cf2006c78788850c7a019c01d80031126011c04d80c5004a002c43380271aa22ac403c8089287e00c2033d25900ce2ac404c807504d2531c8b9867900d2006c43280251ba61f4c28787ed21c9019e033809900ea01eca6391730cee374c1348069013e00140ca409fa7d207dc5ea406f80ee01d40db809100bd019e03b80750076019c0db805f013e02440188f0f033a4b9c449806e813f021402f4067842e) (q (ReplayFast.packedGroup 3 0x128c001868c800b0004040800509460132002c0031e1e00048b787ed003602040d589d7047d000e000888511260662000c009000a006c00188930002004c0129173042a442c4d18c848007000c0d94005800619e444a80e08007000410a80050026000c0128b990c6a19d450b81a50f0e1144073800101060394640852101b6172497e89e31cd900160008013004a001c642800501ca320c2788c80800f08540004003843a0006009800b004a45cc0728001189e35646ae80210036000c0058025000a008c00487c904262f3402e809901ce01942924003804a002c0098001189e03946ac8021003645cc6ae8009000e) (ReplayFast.packedGroup 0 0x8b7801b000a19d431a80010102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35945 : (runProg 6 (evenMask 217) (s35945,get4 s35945 0) p35945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h96 h104 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3037 107),Z7426,(R u1 Z3 1)⟩,⟨Z750,(R Z4012 u96 96),Z750,Z750⟩,⟨Z1324,(R Z5014 u96 96),Z1324,Z1324⟩,⟨(R u43 Z2213 43),(R (R Z5771 u96 96) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z159,(R Z3262 u111 111),Z7613,Z159⟩,⟨Z989,Z4488,Z989,Z989⟩,⟨(R Z1517 u94 94),(R Z5269 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z308,Z3531,(R Z7797 u104 104),Z308⟩,⟨Z1106,Z4773,Z1106,Z1106⟩,⟨(R u16 Z1641 16),Z5423,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2604 113),Z6905,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3715,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1189,Z4887,Z1189,Z1189⟩,⟨Z1964,Z5606,Z1964,Z1964⟩,⟨(R u120 Z2822 120),Z7030,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u45 Z3119 45),(R Z7459 u94 94),(R u65 Z24 65)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4098,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1360,Z5041,Z1360,Z1360⟩,⟨(R u107 Z2239 107),(R Z5825 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z180,Z3324,(R Z7659 u94 94),Z180⟩,⟨Z1019,(R Z4564 u96 96),Z1019,Z1019⟩,⟨Z1537,Z5301,Z1537,Z1537⟩,⟨(R u49 Z2499 49),Z6811,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z336,Z3569,Z336,Z336⟩,⟨Z1131,Z4798,Z1131,Z1131⟩,⟨Z1780,(R Z5467 u96 96),Z1780,Z1780⟩,⟨(R u120 Z2666 120),(R Z6950 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z499,Z3773,Z499,Z499⟩,⟨Z1212,(R Z4934 u124 124),Z1212,Z1212⟩,⟨(R Z1995 u104 104),Z5631,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2884 120),(R Z7137 u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3176,Z7507,(R u1 Z42 1)⟩,⟨Z906,Z4232,Z906,Z906⟩,⟨(R u92 Z1395 92),Z5216,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2297 45),(R Z6006 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3390,Z7685,(R u1 Z200 1)⟩,⟨Z1038,Z4628,Z1038,Z1038⟩,⟨Z1585,(R Z5337 u124 124),Z1585,Z1585⟩,⟨(R u113 Z2518 113),(R Z6851 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3615,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1153,(R Z4828 u96 96),Z1153,Z1153⟩,⟨Z1850,Z5510,Z1850,Z1850⟩,⟨(R u113 Z2726 113),Z6975,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3830,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1248 u96 96),Z4960,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R Z2048 u111 111),(R Z5671 u96 96),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2947,(R Z7229 u94 94),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3210 u94 94),Z7573,(R u1 Z91 1)⟩,⟨Z936,Z4338,Z936,Z936⟩,⟨Z1468,Z5241,Z1468,Z1468⟩,⟨(R u109 Z2326 109),Z6713,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z270,Z3493,(R Z7777 u94 94),Z270⟩,⟨Z1089,Z4730,Z1089,Z1089⟩,⟨Z1616,(R Z5380 u96 96),Z1616,Z1616⟩,⟨(R u113 Z2551 113),Z6874,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3672,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1169,(R Z4860 u96 96),Z1169,Z1169⟩,⟨(R Z1888 u104 104),(R Z5549 u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2774 120),(R Z7010 u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u45 Z634 45),Z3874,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1292,Z4993,Z1292,Z1292⟩,⟨Z2176,Z5741,Z2176,Z2176⟩,⟨Z2989,Z7399,Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3045 107),Z7432,(R u1 Z8 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4044,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1330 u28 28),(R Z5020 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2222 43),(R Z5777 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z164,Z3268,Z7623,Z164⟩,⟨Z995,(R Z4516 u96 96),Z995,Z995⟩,⟨Z1523,(R Z5275 u96 96),Z1523,Z1523⟩,⟨(R u112 (R (R Z2482 u104 104) u111 111) 112),Z6789,(R u112 (R (R Z2482 u104 104) u111 111) 112),(R u112 (R (R Z2482 u104 104) u111 111) 112)⟩⟩,⟨⟨Z321,Z3546,(R Z7806 u104 104),Z321⟩,⟨Z1110,(R Z4781 u124 124),Z1110,Z1110⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5429,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),Z6932,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨Z1193,(R Z4901 u124 124),Z1193,Z1193⟩,⟨Z1969,(R Z5610 u96 96),Z1969,Z1969⟩,⟨Z2832,Z7036,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z3139 109),(R Z7468 u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4112 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1381 u28 28),(R Z5054 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2244 43),(R Z5836 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z184,Z3339,Z7663,Z184⟩,⟨(R u92 Z1024 92),(R Z4568 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1572,Z5312,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R Z6820 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3575,Z343,Z343⟩,⟨Z1140,Z4805,Z1140,Z1140⟩,⟨(R u43 Z1789 43),Z5473,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,Z6958,Z2681,Z2681⟩⟩,⟨⟨(R Z507 u78 78),Z3799,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1224 u56 56),(R Z4942 u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2018,Z5642,Z2018,Z2018⟩,⟨(R u120 (R Z2890 u104 104) 120),(R Z7141 u94 94),(R u120 (R Z2890 u104 104) 120),(R u120 (R Z2890 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3182,(R Z7534 u94 94),(R u65 Z62 65)⟩,⟨Z921,Z4246,Z921,Z921⟩,⟨Z1412,Z5222,Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z6078 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3433,(R Z7702 u94 94),(R u65 Z226 65)⟩,⟨Z1063,Z4652,Z1063,Z1063⟩,⟨Z1589,(R Z5349 u124 124),Z1589,Z1589⟩,⟨(R u49 Z2523 49),(R Z6855 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z359,Z3620,Z359,Z359⟩,⟨Z1157,Z4837,Z1157,Z1157⟩,⟨Z1859,Z5519,Z1859,Z1859⟩,⟨Z2751,Z6979,Z2751,Z2751⟩⟩,⟨⟨Z567,Z3848,Z567,Z567⟩,⟨Z1261,Z4967,Z1261,Z1261⟩,⟨Z2062,(R Z5706 u124 124),Z2062,Z2062⟩,⟨Z2958,Z7246,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3234,(R Z7579 u94 94),(R u65 Z116 65)⟩,⟨Z959,Z4379,Z959,Z959⟩,⟨Z1490,Z5247,Z1490,Z1490⟩,⟨(R u45 Z2334 45),(R Z6722 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z285,Z3500,(R (R Z7782 u94 94) u104 104),Z285⟩,⟨Z1094,Z4736,Z1094,Z1094⟩,⟨(R Z1620 u96 96),(R Z5387 u124 124),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2555 113),Z6879,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z382,Z3680,Z382,Z382⟩,⟨Z1177,(R Z4866 u96 96),Z1177,Z1177⟩,⟨(R u109 Z1918 109),Z5560,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2785,(R Z7016 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u109 Z663 109),Z3879,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1301,(R Z4999 u124 124),Z1301,Z1301⟩,⟨Z2180,(R Z5753 u96 96),Z2180,Z2180⟩,⟨(R Z2993 u124 124),Z7407,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3074 u28 28),Z7442,(R u1 Z14 1)⟩,⟨(R Z776 u111 111),Z4064,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1337 92),Z5028,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2226 107),(R Z5788 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z172,(R u112 Z3293 112),Z7632,Z172⟩,⟨Z1002,(R Z4544 u124 124),Z1002,Z1002⟩,⟨Z1528,Z5284,Z1528,Z1528⟩,⟨(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112),(R Z6797 u94 94),(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨Z328,Z3551,Z7823,Z328⟩,⟨Z1114,Z4785,Z1114,Z1114⟩,⟨Z1754,Z5441,Z1754,Z1754⟩,⟨Z2628,Z6938,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z471 14),Z3738,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1198,Z4923,Z1198,Z1198⟩,⟨Z1986,(R Z5616 u96 96),Z1986,Z1986⟩,⟨(R u120 Z2868 120),Z7078,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3147 109),Z7479,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4200,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1387 92),Z5197,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2251 43),Z5842,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z188,Z3357,Z7669,Z188⟩,⟨Z1028,(R Z4584 u96 96),Z1028,Z1028⟩,⟨Z1576,(R Z5317 u96 96),Z1576,Z1576⟩,⟨(R u113 Z2510 113),Z6825,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z347,Z3596,Z347,Z347⟩,⟨(R Z1145 u94 94),Z4813,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z1827 107),Z5480,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),Z6964,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3814,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1230,Z4951,Z1230,Z1230⟩,⟨Z2034,(R Z5653 u96 96),Z2034,Z2034⟩,⟨(R u49 Z2902 49),Z7172,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3195,Z7547,(R u65 Z66 65)⟩,⟨Z926,Z4251,Z926,Z926⟩,⟨(R u92 Z1453 92),Z5229,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2314 109),(R Z6458 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3456,Z7732,(R u65 Z233 65)⟩,⟨Z1068,(R Z4682 u124 124),Z1068,Z1068⟩,⟨Z1593,(R Z5363 u96 96),Z1593,Z1593⟩,⟨(R u49 Z2527 49),(R Z6863 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z363,Z3637,Z363,Z363⟩,⟨Z1161,Z4847,Z1161,Z1161⟩,⟨Z1877,(R Z5532 u96 96),Z1877,Z1877⟩,⟨Z2759,(R Z7001 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u92 Z599 92),Z3860,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1278,(R Z4976 u124 124),Z1278,Z1278⟩,⟨(R (R Z2075 u48 48) u56 56),(R Z5710 u96 96),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨Z2963,(R Z7260 u94 94),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3239,(R (R Z7599 u94 94) u104 104),(R u65 Z126 65)⟩,⟨Z969,Z4400,Z969,Z969⟩,⟨Z1506,Z5256,Z1506,Z1506⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6736,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3506,(R (R Z7786 u94 94) u104 104),(R Z294 u78 78)⟩,⟨Z1098,Z4740,Z1098,Z1098⟩,⟨Z1627,Z5396,Z1627,Z1627⟩,⟨Z2574,Z6888,Z2574,Z2574⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3690,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1181,(R Z4873 u124 124),Z1181,Z1181⟩,⟨Z1939,(R Z5574 u124 124),Z1939,Z1939⟩,⟨(R Z2810 u56 56),(R Z7022 u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u14 Z677 14),Z3883,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1306,Z5003,Z1306,Z1306⟩,⟨Z2201,(R Z5759 u96 96),Z2201,Z2201⟩,⟨Z2997,(R Z7414 u94 94),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3078 u28 28),(R (R Z7455 u94 94) u104 104),(R u65 Z20 65)⟩,⟨(R u16 Z783 16),(R Z4083 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1348 92),Z5035,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2232 107),Z5806,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z176,Z3319,(R Z7655 u94 94),Z176⟩,⟨(R Z1015 u28 28),Z4552,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u14 Z1533 14),Z5291,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u49 Z2493 49),Z6803,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z332,Z3559,(R Z7839 u104 104),Z332⟩,⟨Z1124,Z4792,Z1124,Z1124⟩,⟨Z1771,Z5463,Z1771,Z1771⟩,⟨(R Z2650 u56 56),Z6942,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u14 Z478 14),Z3765,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1204,(R Z4927 u96 96),Z1204,Z1204⟩,⟨(R Z1990 u104 104),Z5624,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2875 120),Z7103,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3167,Z7488,(R u1 Z38 1)⟩,⟨Z898,(R Z4214 u96 96),Z898,Z898⟩,⟨(R u92 Z1391 92),Z5206,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2272 107),(R Z5861 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z192,Z3382,(R Z7674 u104 104),Z192⟩,⟨(R u92 Z1032 92),(R Z4612 u124 124),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1580,Z5325,Z1580,Z1580⟩,⟨(R u113 Z2514 113),Z6834,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z351,Z3604,Z351,Z351⟩,⟨Z1149,Z4819,Z1149,Z1149⟩,⟨Z1840,Z5498,Z1840,Z1840⟩,⟨(R u113 Z2718 113),Z6968,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3822,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u120 Z1237 120),(R Z4956 u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R (R Z2043 u104 104) u111 111),(R Z5665 u96 96),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R u113 Z2934 113),Z7200,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3206 u94 94),(R Z7569 u94 94),(R u65 Z70 65)⟩,⟨Z931,Z4290,Z931,Z931⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),Z5236,(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6586 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3472,(R Z7772 u94 94),(R u14 Z261 14)⟩,⟨Z1076,Z4692,Z1076,Z1076⟩,⟨Z1612,(R Z5374 u96 96),Z1612,Z1612⟩,⟨(R u49 Z2531 49),(R Z6870 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3653,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1165,(R Z4856 u124 124),Z1165,Z1165⟩,⟨(R Z1884 u104 104),(R Z5543 u96 96),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2764 120),(R Z7005 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z613 u80 80),Z3864,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1284,Z4985,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5716 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2972,(R Z7272 u104 104),Z2972,Z2972⟩⟩⟩,⟨⟨⟨Z139,Z3252,(R Z7603 u94 94),Z139⟩,⟨Z984,(R Z4430 u96 96),Z984,Z984⟩,⟨(R Z1513 u94 94),(R Z5265 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z6758 u104 104),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨(R Z298 u78 78),Z3521,(R Z7791 u94 94),(R Z298 u78 78)⟩,⟨Z1102,Z4749,Z1102,Z1102⟩,⟨Z1634,(R Z5416 u124 124),Z1634,Z1634⟩,⟨(R u49 Z2588 49),Z6896,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3708,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1185,(R Z4880 u124 124),Z1185,Z1185⟩,⟨Z1955,(R Z5588 u96 96),Z1955,Z1955⟩,⟨(R u120 Z2818 120),(R Z7026 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u14 Z688 14),Z3974,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1314,Z5010,Z1314,Z1314⟩,⟨Z2205,(R (R Z5765 u96 96) u124 124),Z2205,Z2205⟩,⟨(R u43 Z3005 43),Z7419,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3041 107),(R Z7428 u104 104),(R u1 Z4 1)⟩,⟨Z761,Z4020,Z761,Z761⟩,⟨Z1325,(R Z5015 u96 96),Z1325,Z1325⟩,⟨(R u43 Z2214 43),(R Z5772 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z160,(R Z3263 u111 111),Z7617,Z160⟩,⟨Z990,Z4508,Z990,Z990⟩,⟨Z1518,(R Z5270 u96 96),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6786,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z309,Z3536,Z7798,Z309⟩,⟨Z1107,(R Z4774 u96 96),Z1107,Z1107⟩,⟨(R Z1647 u28 28),Z5424,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u113 Z2605 113),(R Z6908 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3716,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1190,(R Z4891 u124 124),Z1190,Z1190⟩,⟨Z1965,Z5607,Z1965,Z1965⟩,⟨(R u120 Z2823 120),Z7031,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u45 Z3121 45),(R Z7460 u94 94),(R u65 Z25 65)⟩,⟨(R (R u16 Z802 16) u48 48),Z4100,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1371,(R Z5044 u124 124),Z1371,Z1371⟩,⟨(R u107 Z2240 107),Z5826,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z181,Z3325,Z7660,Z181⟩,⟨(R u92 Z1020 92),(R Z4565 u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u14 Z1538 14),Z5302,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u49 Z2500 49),(R Z6812 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z340,Z3570,Z340,Z340⟩,⟨Z1133,Z4799,Z1133,Z1133⟩,⟨Z1781,(R (R Z5470 u96 96) u124 124),Z1781,Z1781⟩,⟨(R u120 Z2667 120),Z6952,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z500,Z3774,Z500,Z500⟩,⟨Z1218,Z4935,Z1218,Z1218⟩,⟨Z1996,(R Z5635 u124 124),Z1996,Z1996⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z7138 u94 94),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3179,Z7511,(R u1 Z43 1)⟩,⟨Z907,(R Z4242 u124 124),Z907,Z907⟩,⟨Z1397,(R Z5219 u124 124),Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R Z6007 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3417,Z7687,(R u1 Z206 1)⟩,⟨Z1042,(R Z4640 u124 124),Z1042,Z1042⟩,⟨Z1586,Z5338,Z1586,Z1586⟩,⟨(R u113 Z2519 113),(R Z6852 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z356,Z3616,Z356,Z356⟩,⟨Z1154,Z4832,Z1154,Z1154⟩,⟨Z1853,(R Z5511 u96 96),Z1853,Z1853⟩,⟨Z2731,(R Z6976 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z557 107),Z3842,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1254,(R Z4963 u124 124),Z1254,Z1254⟩,⟨Z2050,Z5686,Z2050,Z2050⟩,⟨Z2949,Z7234,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3211,Z7574,(R u1 Z100 1)⟩,⟨Z941,Z4362,Z941,Z941⟩,⟨Z1471,(R Z5244 u124 124),Z1471,Z1471⟩,⟨(R u109 Z2327 109),Z6716,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z276,Z3495,(R Z7778 u94 94),Z276⟩,⟨Z1090,Z4732,Z1090,Z1090⟩,⟨Z1617,(R Z5381 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2552 113),Z6875,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3674,Z372,Z372⟩,⟨Z1173,(R Z4861 u96 96),Z1173,Z1173⟩,⟨(R Z1889 u104 104),(R Z5550 u96 96),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2775 120),Z7011,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u109 Z657 109),Z3875,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1293,Z4994,Z1293,Z1293⟩,⟨Z2177,Z5742,Z2177,Z2177⟩,⟨Z2990,(R Z7402 u94 94),Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3047 u124 124),Z7433,(R u1 Z9 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4048,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1333 u28 28),Z5023,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2223 43),(R Z5778 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z165,Z3271,Z7627,Z165⟩,⟨Z996,Z4524,Z996,Z996⟩,⟨(R u14 Z1525 14),(R Z5276 u96 96),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112),Z6790,(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨Z323,Z3547,Z7815,Z323⟩,⟨Z1111,Z4782,Z1111,Z1111⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5430,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),Z6933,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z463,Z3733,Z463,Z463⟩,⟨Z1194,(R Z4902 u124 124),Z1194,Z1194⟩,⟨Z1975,(R Z5611 u96 96),Z1975,Z1975⟩,⟨Z2833,(R Z7044 u94 94),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3141 109),Z7469,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4114,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1382 u28 28),(R Z5055 u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2245 43),Z5837,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z185,Z3351,Z7665,Z185⟩,⟨Z1025,(R (R Z4578 u96 96) u124 124),Z1025,Z1025⟩,⟨Z1573,Z5313,Z1573,Z1573⟩,⟨(R u113 Z2507 113),Z6822,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z344,Z3589,Z344,Z344⟩,⟨(R Z1142 u94 94),(R Z4810 u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z1815 107),Z5475,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2682 49),Z6959,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3800,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1225 u56 56),Z4946,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2020,(R Z5650 u124 124),Z2020,Z2020⟩,⟨(R u120 (R Z2891 u104 104) 120),(R Z7142 u94 94),(R u120 (R Z2891 u104 104) 120),(R u120 (R Z2891 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3183,(R Z7535 u94 94),(R u65 Z63 65)⟩,⟨Z922,Z4247,Z922,Z922⟩,⟨(R u92 Z1441 92),Z5223,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2310 45),Z6086,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3434,(R Z7703 u94 94),(R u65 Z227 65)⟩,⟨Z1064,(R Z4664 u124 124),Z1064,Z1064⟩,⟨Z1590,Z5350,Z1590,Z1590⟩,⟨(R u49 Z2524 49),Z6856,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3632,Z360,Z360⟩,⟨Z1158,(R Z4839 u96 96),Z1158,Z1158⟩,⟨Z1862,(R Z5522 u96 96),Z1862,Z1862⟩,⟨Z2754,Z6980,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z576 16),Z3854,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1267,Z4968,Z1267,Z1267⟩,⟨(R (R Z2070 u48 48) u56 56),Z5707,(R (R Z2070 u48 48) u56 56),(R (R Z2070 u48 48) u56 56)⟩,⟨Z2959,Z7247,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3235,Z7584,(R u65 Z117 65)⟩,⟨Z960,(R Z4382 u96 96),Z960,Z960⟩,⟨Z1503,(R Z5248 u96 96),Z1503,Z1503⟩,⟨(R u45 Z2335 45),Z6724,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z286,Z3501,(R (R Z7783 u94 94) u104 104),Z286⟩,⟨Z1095,Z4737,Z1095,Z1095⟩,⟨(R Z1621 u96 96),Z5389,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2556 113),Z6880,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z385,Z3682,Z385,Z385⟩,⟨Z1178,(R Z4867 u96 96),Z1178,Z1178⟩,⟨(R u109 Z1924 109),Z5565,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,Z7017,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z664 109),Z3880,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1302,Z5000,Z1302,Z1302⟩,⟨Z2197,(R Z5754 u96 96),Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z7408,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3075 u28 28),Z7443,(R u1 Z16 1)⟩,⟨(R u16 (R u14 Z778 14) 16),Z4080,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨(R u107 Z2228 107),Z5795,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z173,(R u120 (R u112 Z3298 112) 120),(R Z7652 u94 94),Z173⟩,⟨Z1005,Z4546,Z1005,Z1005⟩,⟨(R u14 Z1529 14),Z5286,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u49 Z2490 49),(R Z6800 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z329,Z3553,Z7824,Z329⟩,⟨Z1115,(R Z4789 u96 96),Z1115,Z1115⟩,⟨Z1755,(R Z5444 u96 96),Z1755,Z1755⟩,⟨Z2637,Z6939,Z2637,Z2637⟩⟩,⟨⟨(R u14 Z472 14),Z3739,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1199,Z4924,Z1199,Z1199⟩,⟨Z1987,Z5619,Z1987,Z1987⟩,⟨(R u120 Z2870 120),(R Z7086 u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3150 109),Z7480,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4206,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1388 92),(R Z5198 u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2252 43),(R Z5850 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z189,Z3359,Z7671,Z189⟩,⟨(R u92 Z1029 92),(R Z4586 u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1577,Z5320,Z1577,Z1577⟩,⟨(R u113 Z2511 113),Z6827,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z348,Z3598,Z348,Z348⟩,⟨(R Z1146 u94 94),Z4814,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z1828 107),Z5486,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2712 113),(R Z6965 u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3817,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u120 Z1231 120),Z4953,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2035,Z5662,Z2035,Z2035⟩,⟨(R u113 Z2921 113),Z7191,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3196,(R Z7552 u104 104),(R u65 Z67 65)⟩,⟨Z927,Z4252,Z927,Z927⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),(R Z5232 u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,⟨(R u109 Z2315 109),(R Z6469 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3458,(R Z7769 u94 94),(R u65 Z237 65)⟩,⟨Z1070,(R Z4684 u124 124),Z1070,Z1070⟩,⟨Z1609,(R Z5370 u124 124),Z1609,Z1609⟩,⟨(R u49 Z2528 49),Z6864,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3639,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1162,Z4848,Z1162,Z1162⟩,⟨Z1878,(R Z5539 u124 124),Z1878,Z1878⟩,⟨(R Z2760 u56 56),(R Z7002 u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u92 Z605 92),Z3861,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1279,Z4977,Z1279,Z1279⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5711 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2965,(R Z7261 u94 94),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3241,(R Z7600 u94 94),(R u65 Z127 65)⟩,⟨Z979,Z4414,Z979,Z979⟩,⟨Z1507,Z5257,Z1507,Z1507⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6739 u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3512,(R Z7787 u94 94),(R Z295 u78 78)⟩,⟨Z1099,(R Z4741 u96 96),Z1099,Z1099⟩,⟨(R u16 Z1628 16),(R Z5400 u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2575,Z6889,Z2575,Z2575⟩⟩,⟨⟨(R Z402 u104 104),Z3691,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1182,Z4874,Z1182,Z1182⟩,⟨Z1943,Z5575,Z1943,Z1943⟩,⟨(R u120 Z2815 120),(R Z7023 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3884,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1307,Z5004,Z1307,Z1307⟩,⟨Z2202,(R Z5760 u96 96),Z2202,Z2202⟩,⟨(R Z2998 u124 124),Z7415,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3105,(R Z7456 u94 94),(R u65 Z21 65)⟩,⟨(R u16 Z785 16),(R Z4084 u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1349 92),Z5036,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2233 107),(R Z5814 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z177,Z3320,(R Z7656 u94 94),Z177⟩,⟨Z1016,(R Z4554 u96 96),Z1016,Z1016⟩,⟨Z1534,(R Z5295 u124 124),Z1534,Z1534⟩,⟨(R u49 Z2494 49),Z6805,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z333,Z3560,Z333,Z333⟩,⟨Z1125,Z4793,Z1125,Z1125⟩,⟨Z1774,(R Z5464 u96 96),Z1774,Z1774⟩,⟨(R Z2651 u56 56),Z6943,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z483,Z3767,Z483,Z483⟩,⟨Z1206,Z4929,Z1206,Z1206⟩,⟨(R Z1991 u104 104),Z5626,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2877 120),(R Z7109 u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3169,(R Z7492 u94 94),(R u1 Z39 1)⟩,⟨Z899,(R Z4216 u96 96),Z899,Z899⟩,⟨(R u92 Z1392 92),Z5208,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5862,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z193,Z3384,(R Z7676 u104 104),Z193⟩,⟨(R u92 Z1033 92),Z4616,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1581,Z5326,Z1581,Z1581⟩,⟨(R u113 Z2515 113),(R Z6848 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z352,Z3606,Z352,Z352⟩,⟨Z1150,Z4820,Z1150,Z1150⟩,⟨Z1841,(R Z5506 u124 124),Z1841,Z1841⟩,⟨(R u113 Z2719 113),Z6969,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3823,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u120 Z1240 120),Z4957,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R (R Z2044 u104 104) u111 111),(R Z5666 u96 96),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R u113 Z2937 113),Z7201,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3207 u94 94),Z7570,(R u65 Z71 65)⟩,⟨Z932,(R Z4302 u124 124),Z932,Z932⟩,⟨(R (R (R u92 Z1465 92) u96 96) u124 124),(R Z5237 u96 96),(R (R (R u92 Z1465 92) u96 96) u124 124),(R (R (R u92 Z1465 92) u96 96) u124 124)⟩,⟨(R u109 Z2323 109),(R Z6593 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3488,(R Z7773 u94 94),(R u14 Z262 14)⟩,⟨Z1077,(R Z4722 u124 124),Z1077,Z1077⟩,⟨Z1613,(R Z5375 u96 96),Z1613,Z1613⟩,⟨(R u49 Z2532 49),(R Z6871 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3654,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1166,Z4857,Z1166,Z1166⟩,⟨(R Z1885 u104 104),(R Z5544 u96 96),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u120 Z2771 120),(R Z7006 u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3866,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1286,(R Z4988 u124 124),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5726,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2978,(R Z7281 u104 104),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z141,(R Z3258 u111 111),(R Z7604 u94 94),Z141⟩,⟨Z985,Z4444,Z985,Z985⟩,⟨(R Z1514 u94 94),Z5266,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2360 109),Z6779,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3522,(R Z7792 u94 94),(R Z299 u78 78)⟩,⟨Z1103,Z4750,Z1103,Z1103⟩,⟨(R u16 Z1635 16),Z5418,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2591 49),Z6897,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3710,Z406,Z406⟩,⟨Z1186,Z4881,Z1186,Z1186⟩,⟨Z1956,Z5597,Z1956,Z1956⟩,⟨(R u120 Z2819 120),Z7027,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u14 Z696 14),Z3976,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1315,Z5011,Z1315,Z1315⟩,⟨Z2206,(R Z5766 u96 96),Z2206,Z2206⟩,⟨(R u43 Z3007 43),Z7420,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u107 Z3042 107),Z7429,(R u1 Z5 1)⟩,⟨Z764,(R Z4040 u124 124),Z764,Z764⟩,⟨Z1326,(R (R Z5018 u96 96) u124 124),Z1326,Z1326⟩,⟨(R u43 Z2216 43),(R Z5773 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z161,Z3264,(R Z7618 u104 104),Z161⟩,⟨Z992,Z4510,Z992,Z992⟩,⟨Z1520,(R Z5271 u96 96),Z1520,Z1520⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6787 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z310,Z3540,Z7801,Z310⟩,⟨Z1108,Z4776,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5425,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),Z6912,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3718,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1191,Z4892,Z1191,Z1191⟩,⟨Z1966,(R Z5608 u96 96),Z1966,Z1966⟩,⟨Z2828,Z7032,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 Z3134 109),Z7464,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4109 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1374,Z5045,Z1374,Z1374⟩,⟨(R (R u107 Z2241 107) u111 111),Z5827,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z182,Z3326,(R Z7661 u104 104),Z182⟩,⟨Z1021,(R Z4566 u96 96),Z1021,Z1021⟩,⟨(R u14 Z1539 14),(R Z5310 u124 124),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u49 Z2502 49),Z6813,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z341,Z3572,Z341,Z341⟩,⟨Z1134,Z4802,Z1134,Z1134⟩,⟨Z1782,(R Z5471 u96 96),Z1782,Z1782⟩,⟨(R u120 Z2673 120),(R Z6953 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z501,Z3793,Z501,Z501⟩,⟨Z1222,Z4936,Z1222,Z1222⟩,⟨Z2006,Z5636,Z2006,Z2006⟩,⟨(R u120 Z2888 120),(R (R Z7139 u94 94) u104 104),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3180,(R Z7531 u94 94),(R u1 Z44 1)⟩,⟨Z908,(R Z4244 u124 124),Z908,Z908⟩,⟨Z1403,Z5220,Z1403,Z1403⟩,⟨(R u45 Z2300 45),Z6054,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3418,(R Z7697 u94 94),(R u65 Z221 65)⟩,⟨Z1044,Z4644,Z1044,Z1044⟩,⟨Z1587,(R Z5342 u96 96),Z1587,Z1587⟩,⟨(R u113 Z2521 113),(R Z6853 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z3617,Z357,Z357⟩,⟨Z1155,(R Z4835 u124 124),Z1155,Z1155⟩,⟨Z1856,Z5515,Z1856,Z1856⟩,⟨Z2734,Z6977,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z558 107),Z3845,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1255,Z4964,Z1255,Z1255⟩,⟨Z2053,(R Z5695 u124 124),Z2053,Z2053⟩,⟨Z2952,(R Z7239 u94 94),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3220,Z7576,(R u1 Z104 1)⟩,⟨Z957,Z4364,Z957,Z957⟩,⟨Z1477,Z5245,Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u111 111),Z6718,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z277,Z3496,(R Z7780 u94 94),Z277⟩,⟨Z1091,Z4734,Z1091,Z1091⟩,⟨Z1618,Z5383,Z1618,Z1618⟩,⟨(R u113 Z2553 113),Z6876,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3675,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1175,(R Z4862 u96 96),Z1175,Z1175⟩,⟨Z1890,Z5552,Z1890,Z1890⟩,⟨(R u120 Z2776 120),Z7012,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u109 Z659 109),Z3876,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1296,Z4995,Z1296,Z1296⟩,⟨Z2178,(R Z5750 u124 124),Z2178,Z2178⟩,⟨Z2991,(R Z7405 u104 104),Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3063,(R Z7435 u94 94),(R u1 Z11 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4056,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u92 Z1335 92),(R Z5026 u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2224 43),(R (R Z5786 u96 96) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z166,Z3277,Z7629,Z166⟩,⟨Z999,Z4528,Z999,Z999⟩,⟨Z1526,Z5279,Z1526,Z1526⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z6792,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z324,Z3548,(R Z7821 u104 104),Z324⟩,⟨Z1112,Z4783,Z1112,Z1112⟩,⟨Z1731,(R Z5433 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2617 113),Z6934,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3735,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1196,Z4903,Z1196,Z1196⟩,⟨Z1976,(R (R Z5614 u96 96) u124 124),Z1976,Z1976⟩,⟨Z2839,Z7069,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3143 109),(R Z7474 u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4116,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1383 u28 28),Z5056,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2246 43),(R Z5840 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z186,Z3352,(R Z7667 u104 104),Z186⟩,⟨(R u92 Z1026 92),(R (R Z4580 u96 96) u124 124),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1574,Z5315,Z1574,Z1574⟩,⟨(R u113 Z2508 113),(R Z6823 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z345,Z3591,Z345,Z345⟩,⟨(R Z1143 u94 94),Z4811,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1818 107),(R Z5478 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2688 49),(R Z6962 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3810,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1226 u56 56),(R Z4949 u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2021,(R Z5651 u124 124),Z2021,Z2021⟩,⟨(R u120 (R Z2892 u104 104) 120),(R Z7144 u94 94),(R u120 (R Z2892 u104 104) 120),(R u120 (R Z2892 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3184,(R Z7537 u94 94),(R u65 Z64 65)⟩,⟨Z923,Z4248,Z923,Z923⟩,⟨(R u92 Z1442 92),Z5224,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2311 45),Z6121,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3439,(R Z7704 u94 94),(R u65 Z231 65)⟩,⟨Z1065,Z4668,Z1065,Z1065⟩,⟨Z1591,(R Z5360 u124 124),Z1591,Z1591⟩,⟨(R u49 Z2525 49),(R Z6857 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3633,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1159,Z4843,Z1159,Z1159⟩,⟨Z1866,Z5526,Z1866,Z1866⟩,⟨(R Z2756 u56 56),Z6981,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z589 u28 28),Z3858,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1275,(R Z4969 u96 96),Z1275,Z1275⟩,⟨(R Z2072 u56 56),(R Z5708 u96 96),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2960,(R Z7257 u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3236,(R Z7597 u94 94),(R u65 Z118 65)⟩,⟨Z962,(R Z4384 u96 96),Z962,Z962⟩,⟨Z1504,Z5252,Z1504,Z1504⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6725 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z289,Z3503,(R (R Z7784 u94 94) u104 104),Z289⟩,⟨Z1096,Z4738,Z1096,Z1096⟩,⟨(R Z1622 u96 96),Z5391,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2557 113),Z6883,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z391,Z3683,Z391,Z391⟩,⟨Z1179,Z4868,Z1179,Z1179⟩,⟨(R u109 Z1930 109),(R Z5569 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2807,Z7018,Z2807,Z2807⟩⟩,⟨⟨(R Z665 u78 78),Z3881,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1304,Z5001,Z1304,Z1304⟩,⟨Z2198,(R Z5755 u96 96),Z2198,Z2198⟩,⟨(R Z2995 u124 124),Z7410,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3076 u28 28),(R Z7453 u94 94),(R u1 Z18 1)⟩,⟨(R u16 (R u14 Z779 14) 16),(R Z4081 u96 96),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1342,(R Z5033 u124 124),Z1342,Z1342⟩,⟨(R u107 Z2229 107),(R Z5804 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z174,(R u120 (R u112 Z3304 112) 120),(R Z7653 u94 94),Z174⟩,⟨Z1008,Z4548,Z1008,Z1008⟩,⟨(R u14 Z1531 14),(R Z5289 u124 124),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u49 Z2491 49),Z6801,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z330,Z3555,Z7829,Z330⟩,⟨Z1121,Z4790,Z1121,Z1121⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨Z2642,(R Z6940 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,⟨Z1201,Z4925,Z1201,Z1201⟩,⟨Z1988,(R Z5622 u124 124),Z1988,Z1988⟩,⟨(R u120 Z2871 120),Z7095,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3151 109),Z7483,(R u1 Z36 1)⟩,⟨Z883,Z4208,Z883,Z883⟩,⟨(R u92 Z1389 92),Z5202,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z5851 u124 124),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z190,Z3373,Z7672,Z190⟩,⟨(R u92 Z1030 92),(R Z4588 u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1578,Z5321,Z1578,Z1578⟩,⟨(R u113 Z2512 113),Z6828,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z349,Z3601,Z349,Z349⟩,⟨(R Z1147 u94 94),Z4815,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1833,(R Z5491 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z6966,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3818,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1233,Z4954,Z1233,Z1233⟩,⟨Z2038,(R Z5663 u96 96),Z2038,Z2038⟩,⟨(R u113 Z2924 113),(R Z7193 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3201,Z7558,(R u65 Z68 65)⟩,⟨Z928,(R Z4274 u96 96),Z928,Z928⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z5233,(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨(R u109 Z2316 109),Z6478,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3462,(R (R Z7770 u94 94) u104 104),(R u65 Z239 65)⟩,⟨Z1071,Z4688,Z1071,Z1071⟩,⟨Z1610,Z5372,Z1610,Z1610⟩,⟨(R u49 Z2529 49),Z6865,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z365,Z3641,Z365,Z365⟩,⟨Z1163,(R Z4849 u96 96),Z1163,Z1163⟩,⟨Z1879,Z5541,Z1879,Z1879⟩,⟨(R u120 Z2762 120),(R (R Z7003 u94 94) u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u92 Z607 92),Z3862,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1281,Z4978,Z1281,Z1281⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5714 u96 96) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2968,(R Z7263 u94 94),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3244,(R Z7601 u94 94),(R u65 Z128 65)⟩,⟨Z980,Z4415,Z980,Z980⟩,⟨Z1509,(R Z5258 u96 96),Z1509,Z1509⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z6742 u104 104),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z296,Z3517,(R Z7788 u94 94),Z296⟩,⟨Z1100,Z4745,Z1100,Z1100⟩,⟨Z1629,(R Z5405 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2576 49),(R Z6892 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3696,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1183,Z4876,Z1183,Z1183⟩,⟨Z1949,(R Z5584 u124 124),Z1949,Z1949⟩,⟨(R u120 Z2816 120),(R Z7024 u104 104),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z3885,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1312,Z5006,Z1312,Z1312⟩,⟨Z2203,(R Z5761 u96 96),Z2203,Z2203⟩,⟨Z2999,(R Z7417 u104 104),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3108 45),(R Z7457 u94 94),(R u65 Z22 65)⟩,⟨(R u16 (R u14 Z788 14) 16),Z4088,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1353,(R Z5039 u124 124),Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R Z5815 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z178,Z3321,(R Z7657 u94 94),Z178⟩,⟨(R u92 Z1017 92),(R Z4556 u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u14 Z1535 14),Z5296,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u49 Z2495 49),Z6806,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z334,Z3561,Z334,Z334⟩,⟨Z1127,(R Z4796 u124 124),Z1127,Z1127⟩,⟨Z1778,(R Z5465 u96 96),Z1778,Z1778⟩,⟨(R u120 Z2660 120),Z6944,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z488,Z3769,Z488,Z488⟩,⟨Z1207,Z4930,Z1207,Z1207⟩,⟨(R Z1992 u104 104),(R Z5629 u124 124),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 Z2879 120),(R Z7112 u104 104),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3171,(R Z7503 u94 94),(R u1 Z40 1)⟩,⟨Z904,Z4228,Z904,Z904⟩,⟨(R u92 Z1393 92),(R Z5212 u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5872 u124 124),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z194,Z3385,Z7678,Z194⟩,⟨Z1034,Z4620,Z1034,Z1034⟩,⟨Z1582,Z5332,Z1582,Z1582⟩,⟨(R u113 Z2516 113),(R Z6849 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z353,Z3613,Z353,Z353⟩,⟨Z1151,(R Z4823 u124 124),Z1151,Z1151⟩,⟨Z1847,(R Z5507 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z6970,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3824,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u120 Z1243 120),Z4958,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R (R Z2046 u104 104) u111 111),(R (R Z5669 u96 96) u124 124),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z2942,(R Z7206 u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z88,(R Z3208 u94 94),Z7571,Z88⟩,⟨Z933,(R Z4304 u124 124),Z933,Z933⟩,⟨Z1466,Z5238,Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R Z6595 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,Z3489,(R Z7774 u94 94),Z263⟩,⟨Z1082,(R Z4726 u124 124),Z1082,Z1082⟩,⟨Z1614,(R Z5376 u96 96),Z1614,Z1614⟩,⟨(R u113 Z2549 113),(R Z6872 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z369,Z3656,Z369,Z369⟩,⟨Z1167,Z4858,Z1167,Z1167⟩,⟨(R Z1886 u104 104),(R Z5545 u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2772 120),(R Z7007 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z3868,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1287,Z4989,Z1287,Z1287⟩,⟨Z2155,Z5731,Z2155,Z2155⟩,⟨Z2979,Z7292,Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z147,(R Z3260 u111 111),Z7608,Z147⟩,⟨Z986,Z4470,Z986,Z986⟩,⟨(R Z1515 u94 94),Z5267,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2361 109),Z6780,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z300,Z3524,(R Z7793 u94 94),Z300⟩,⟨Z1104,Z4770,Z1104,Z1104⟩,⟨(R u16 Z1639 16),Z5420,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2602 113),Z6902,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3712,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1187,Z4883,Z1187,Z1187⟩,⟨Z1959,(R Z5598 u96 96),Z1959,Z1959⟩,⟨(R u120 Z2820 120),Z7028,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z724,Z3991,Z724,Z724⟩,⟨Z1316,(R Z5012 u96 96),Z1316,Z1316⟩,⟨(R u43 Z2210 43),(R Z5767 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3009 43),Z7422,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u107 Z3044 107),Z7430,(R u1 Z7 1)⟩,⟨Z767,Z4042,Z767,Z767⟩,⟨Z1327,(R Z5019 u96 96),Z1327,Z1327⟩,⟨(R u43 Z2218 43),(R (R Z5776 u96 96) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z162,Z3265,(R Z7619 u104 104),Z162⟩,⟨Z993,(R Z4514 u96 96),Z993,Z993⟩,⟨(R u14 Z1522 14),(R (R Z5274 u96 96) u124 124),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u112 Z2473 112),Z6788,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z320,Z3545,(R Z7803 u104 104),Z320⟩,⟨Z1109,Z4778,Z1109,Z1109⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5428 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),Z6913,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z3719,Z455,Z455⟩,⟨Z1192,Z4893,Z1192,Z1192⟩,⟨Z1967,(R Z5609 u96 96),Z1967,Z1967⟩,⟨Z2831,Z7033,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z3137 109),Z7466,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4111 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1375,Z5046,Z1375,Z1375⟩,⟨Z2242,(R Z5835 u124 124),Z2242,Z2242⟩⟩,⟨⟨Z183,Z3328,Z7662,Z183⟩,⟨Z1022,(R Z4567 u96 96),Z1022,Z1022⟩,⟨Z1541,(R Z5311 u124 124),Z1541,Z1541⟩,⟨(R u49 Z2505 49),Z6814,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z342,Z3574,Z342,Z342⟩,⟨Z1137,(R Z4803 u96 96),Z1137,Z1137⟩,⟨Z1784,(R Z5472 u96 96),Z1784,Z1784⟩,⟨(R Z2678 u124 124),Z6954,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z3794,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1223 u56 56),Z4937,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2017,Z5641,Z2017,Z2017⟩,⟨(R u120 (R Z2889 u104 104) 120),(R Z7140 u94 94),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3181,(R (R Z7533 u94 94) u104 104),(R u1 Z45 1)⟩,⟨Z920,Z4245,Z920,Z920⟩,⟨Z1404,Z5221,Z1404,Z1404⟩,⟨(R u45 Z2301 45),(R Z6066 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3432,(R Z7701 u94 94),(R u65 Z225 65)⟩,⟨Z1057,Z4648,Z1057,Z1057⟩,⟨Z1588,Z5346,Z1588,Z1588⟩,⟨Z2522,(R Z6854 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u16 Z358 16),Z3619,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1156,Z4836,Z1156,Z1156⟩,⟨Z1858,(R Z5518 u124 124),Z1858,Z1858⟩,⟨Z2742,Z6978,Z2742,Z2742⟩⟩,⟨⟨Z565,Z3847,Z565,Z565⟩,⟨Z1258,Z4965,Z1258,Z1258⟩,⟨Z2056,Z5697,Z2056,Z2056⟩,⟨Z2957,Z7240,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3232,Z7577,(R u65 Z115 65)⟩,⟨Z958,Z4371,Z958,Z958⟩,⟨Z1489,Z5246,Z1489,Z1489⟩,⟨Z2329,Z6719,Z2329,Z2329⟩⟩,⟨⟨Z283,Z3498,(R Z7781 u94 94),Z283⟩,⟨Z1093,Z4735,Z1093,Z1093⟩,⟨(R Z1619 u96 96),Z5384,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2554 113),Z6877,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z3677,Z380,Z380⟩,⟨Z1176,(R (R Z4865 u96 96) u124 124),Z1176,Z1176⟩,⟨(R u45 Z1892 45),Z5559,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2780,Z7014,Z2780,Z2780⟩⟩,⟨⟨(R u109 Z660 109),Z3878,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1299,Z4996,Z1299,Z1299⟩,⟨Z2179,(R Z5751 u124 124),Z2179,Z2179⟩,⟨Z2992,Z7406,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3073,Z7436,(R u1 Z12 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z4062,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u92 Z1336 92),Z5027,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2225 43),(R (R Z5787 u96 96) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z167,(R u120 Z3292 120),Z7630,Z167⟩,⟨Z1001,Z4532,Z1001,Z1001⟩,⟨(R u14 Z1527 14),Z5283,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112),Z6794,(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨Z325,Z3550,(R Z7822 u104 104),Z325⟩,⟨Z1113,Z4784,Z1113,Z1113⟩,⟨Z1742,Z5434,Z1742,Z1742⟩,⟨Z2626,(R Z6937 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z469,Z3737,Z469,Z469⟩,⟨Z1197,Z4922,Z1197,Z1197⟩,⟨Z1979,(R Z5615 u96 96),Z1979,Z1979⟩,⟨(R u120 Z2867 120),(R Z7073 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3145 109),(R Z7475 u104 104),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4120,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1385 u28 28),Z5193,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2250 43),Z5841,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z187,Z3353,Z7668,Z187⟩,⟨Z1027,(R Z4582 u96 96),Z1027,Z1027⟩,⟨Z1575,Z5316,Z1575,Z1575⟩,⟨(R u113 Z2509 113),Z6824,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z346,Z3593,Z346,Z346⟩,⟨Z1144,Z4812,Z1144,Z1144⟩,⟨(R u107 Z1819 107),Z5479,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2694 49),Z6963,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3813,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1227 u56 56),Z4950,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2022,Z5652,Z2022,Z2022⟩,⟨Z2893,(R Z7146 u104 104),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3189,(R Z7538 u94 94),(R u65 Z65 65)⟩,⟨Z924,Z4250,Z924,Z924⟩,⟨(R u92 Z1447 92),(R Z5225 u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2312 45),Z6353,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3452,Z7708,(R u65 Z232 65)⟩,⟨Z1067,Z4672,Z1067,Z1067⟩,⟨Z1592,Z5362,Z1592,Z1592⟩,⟨(R u49 Z2526 49),Z6858,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3635,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1160,(R Z4846 u124 124),Z1160,Z1160⟩,⟨Z1873,Z5531,Z1873,Z1873⟩,⟨(R Z2757 u56 56),Z6987,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u92 Z594 92),Z3859,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1276,Z4973,Z1276,Z1276⟩,⟨(R (R Z2074 u48 48) u56 56),(R Z5709 u96 96),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,⟨Z2962,(R (R Z7259 u94 94) u104 104),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3237,(R Z7598 u94 94),(R u65 Z125 65)⟩,⟨Z967,Z4398,Z967,Z967⟩,⟨Z1505,(R Z5255 u124 124),Z1505,Z1505⟩,⟨(R u45 Z2337 45),Z6726,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z292,Z3505,(R (R Z7785 u94 94) u104 104),Z292⟩,⟨Z1097,Z4739,Z1097,Z1097⟩,⟨(R Z1623 u96 96),(R Z5394 u124 124),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2558 113),Z6886,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3684,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1180,Z4870,Z1180,Z1180⟩,⟨(R u109 Z1931 109),Z5570,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2809 u56 56),Z7021,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u14 Z676 14),Z3882,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1305,(R Z5002 u96 96),Z1305,Z1305⟩,⟨Z2200,(R (R Z5758 u96 96) u124 124),Z2200,Z2200⟩,⟨(R Z2996 u124 124),Z7411,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3077 u28 28),(R Z7454 u94 94),(R u65 Z19 65)⟩,⟨(R u16 (R u14 Z780 14) 16),(R Z4082 u96 96),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u92 Z1347 92),Z5034,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2230 107),Z5805,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z175,Z3318,(R (R Z7654 u94 94) u104 104),Z175⟩,⟨(R Z1014 u28 28),Z4550,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1532,Z5290,Z1532,Z1532⟩,⟨(R u49 Z2492 49),Z6802,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z331,Z3557,(R Z7833 u104 104),Z331⟩,⟨Z1122,Z4791,Z1122,Z1122⟩,⟨Z1769,Z5462,Z1769,Z1769⟩,⟨Z2648,Z6941,Z2648,Z2648⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨Z1989,Z5623,Z1989,Z1989⟩,⟨(R u120 Z2873 120),(R Z7098 u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3158,Z7485,(R u1 Z37 1)⟩,⟨Z894,Z4212,Z894,Z894⟩,⟨(R u92 Z1390 92),(R Z5205 u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2270 107),(R Z5860 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z191,Z3378,(R Z7673 u104 104),Z191⟩,⟨Z1031,Z4600,Z1031,Z1031⟩,⟨Z1579,(R Z5324 u124 124),Z1579,Z1579⟩,⟨(R u113 Z2513 113),(R Z6833 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z350,Z3602,Z350,Z350⟩,⟨Z1148,(R Z4816 u96 96),Z1148,Z1148⟩,⟨Z1837,Z5492,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6967,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3820,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u120 Z1234 120),Z4955,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2041,(R Z5664 u96 96),Z2041,Z2041⟩,⟨(R u113 Z2928 113),Z7194,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3205,Z7566,(R u65 Z69 65)⟩,⟨Z930,(R Z4276 u96 96),Z930,Z930⟩,⟨(R (R u92 Z1463 92) u124 124),Z5234,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z6577 u94 94) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z247,Z3465,(R Z7771 u94 94),Z247⟩,⟨Z1072,Z4690,Z1072,Z1072⟩,⟨Z1611,(R Z5373 u96 96),Z1611,Z1611⟩,⟨(R u49 Z2530 49),(R Z6869 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z366,Z3652,Z366,Z366⟩,⟨Z1164,Z4853,Z1164,Z1164⟩,⟨Z1883,(R Z5542 u96 96),Z1883,Z1883⟩,⟨(R u120 Z2763 120),(R Z7004 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u92 Z611 92),Z3863,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1283,(R Z4981 u96 96),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5715 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2971,(R Z7264 u94 94),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3246,(R Z7602 u94 94),(R u65 Z130 65)⟩,⟨Z983,Z4416,Z983,Z983⟩,⟨Z1510,Z5262,Z1510,Z1510⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z6755 u94 94),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨(R Z297 u78 78),Z3519,(R Z7789 u94 94),(R Z297 u78 78)⟩,⟨Z1101,(R Z4748 u124 124),Z1101,Z1101⟩,⟨(R u16 Z1633 16),(R Z5415 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2579 49),(R Z6895 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3707,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1184,Z4877,Z1184,Z1184⟩,⟨Z1950,(R Z5585 u124 124),Z1950,Z1950⟩,⟨(R u120 Z2817 120),(R Z7025 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z3886,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1313,(R Z5009 u124 124),Z1313,Z1313⟩,⟨Z2204,(R Z5762 u96 96),Z2204,Z2204⟩,⟨(R u43 Z3002 43),Z7418,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3115 45),(R Z7458 u94 94),(R u65 Z23 65)⟩,⟨(R u16 (R u14 Z789 14) 16),Z4096,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1358 u94 94),Z5040,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2238 107),Z5817,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z179,Z3322,(R Z7658 u94 94),Z179⟩,⟨Z1018,(R Z4560 u96 96),Z1018,Z1018⟩,⟨(R u14 Z1536 14),(R Z5300 u124 124),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u49 Z2496 49),(R Z6809 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z335,Z3566,Z335,Z335⟩,⟨Z1128,Z4797,Z1128,Z1128⟩,⟨Z1779,(R Z5466 u96 96),Z1779,Z1779⟩,⟨(R u120 Z2661 120),Z6945,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z489,Z3771,Z489,Z489⟩,⟨Z1209,Z4931,Z1209,Z1209⟩,⟨(R Z1993 u104 104),Z5630,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2881 120),(R Z7119 u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3173,Z7504,(R u1 Z41 1)⟩,⟨Z905,Z4230,Z905,Z905⟩,⟨(R u92 Z1394 92),Z5213,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2277 107),(R Z6005 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3388,Z7683,(R u1 Z195 1)⟩,⟨(R u92 Z1035 92),Z4626,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1584,Z5333,Z1584,Z1584⟩,⟨(R u113 Z2517 113),(R (R Z6850 u94 94) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z354,Z3614,Z354,Z354⟩,⟨Z1152,Z4824,Z1152,Z1152⟩,⟨Z1849,Z5508,Z1849,Z1849⟩,⟨(R u113 Z2725 113),(R Z6973 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3825,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u120 Z1246 120),Z4959,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R (R Z2047 u104 104) u111 111),(R Z5670 u96 96),(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨Z2946,Z7208,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3209 u94 94),(R Z7572 u104 104),(R u1 Z89 1)⟩,⟨Z934,Z4307,Z934,Z934⟩,⟨Z1467,Z5239,Z1467,Z1467⟩,⟨(R u109 Z2325 109),(R Z6669 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3491,(R (R Z7776 u94 94) u104 104),(R u14 Z267 14)⟩,⟨Z1083,(R Z4728 u124 124),Z1083,Z1083⟩,⟨Z1615,(R (R Z5379 u96 96) u124 124),Z1615,Z1615⟩,⟨(R u113 Z2550 113),(R Z6873 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3671,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1168,(R Z4859 u96 96),Z1168,Z1168⟩,⟨Z1887,(R (R Z5548 u96 96) u124 124),Z1887,Z1887⟩,⟨(R u120 Z2773 120),(R Z7008 u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3873,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1290,(R Z4992 u96 96),Z1290,Z1290⟩,⟨Z2175,(R Z5740 u124 124),Z2175,Z2175⟩,⟨Z2982,Z7398,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z158,(R Z3261 u111 111),Z7610,Z158⟩,⟨Z988,Z4472,Z988,Z988⟩,⟨(R Z1516 u94 94),(R Z5268 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2363 109),Z6781,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z303,Z3525,(R Z7796 u94 94),Z303⟩,⟨Z1105,Z4771,Z1105,Z1105⟩,⟨Z1640,Z5422,Z1640,Z1640⟩,⟨(R u113 Z2603 113),Z6903,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3713,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1188,(R Z4886 u124 124),Z1188,Z1188⟩,⟨Z1962,(R Z5605 u124 124),Z1962,Z1962⟩,⟨(R u120 Z2821 120),Z7029,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4011 u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1317,(R Z5013 u96 96),Z1317,Z1317⟩,⟨(R u43 Z2211 43),(R Z5768 u96 96),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3018 43),(R Z7425 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35945 ok35945)
