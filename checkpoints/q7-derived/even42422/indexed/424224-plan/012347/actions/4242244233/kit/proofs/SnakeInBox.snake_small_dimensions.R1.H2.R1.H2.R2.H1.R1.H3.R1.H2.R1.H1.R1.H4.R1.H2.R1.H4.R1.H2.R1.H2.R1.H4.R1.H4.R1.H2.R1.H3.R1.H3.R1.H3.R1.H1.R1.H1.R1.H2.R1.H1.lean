import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29203 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197959) (lf 3589) (lf 3589)) (node (lf 12342795) (lf 34124382232) (lf 12342795) (lf 12342795)) (node (lf 27567950477) (lf 34409063996) (lf 27567950477) (lf 27567950477)) (lf 61707947)) (node (node (lf 13763258682500) (lf 201607) (lf 13763258682500) (lf 13763258682500)) (node (lf 15717393957) (lf 32260022326) (lf 15717393957) (lf 15717393957)) (node (lf 28105347729) (lf 22854259726) (lf 28105347729) (lf 28105347729)) (lf 34557255401)) (node (node (lf 21242377) (lf 17339227109406) (lf 21242377) (lf 21242377)) (node (lf 32799285) (lf 6345165384997918) (lf 32799285) (lf 32799285)) (node (lf 48733) (lf 6696735304340518) (lf 48733) (lf 48733)) (lf 33355323)) (node (node (lf 7824008685366414) (lf 13763254194192) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 30791801541) (lf 17479207777334) (lf 30791801541) (lf 30791801541)) (node (lf 27576901) (lf 31726819396) (lf 27576901) (lf 27576901)) (lf 199939))) (node (node (node (lf 99987) (lf 212309) (lf 99987) (lf 99987)) (node (lf 28604941) (lf 33864349726) (lf 28604941) (lf 28604941)) (node (lf 8318657665534092) (lf 6907837511914504) (lf 8318657665534092) (lf 8318657665534092)) (lf 34020383461)) (node (node (lf 7118946179815563) (lf 51191824) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 49638037) (lf 27699223616) (lf 49638037) (lf 49638037)) (node (lf 6128983214411523140) (lf 7330051590738964) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 64349875)) (node (node (lf 47001235) (lf 32263434352) (lf 47001235) (lf 47001235)) (node (lf 17062723119) (lf 8949358694788126) (lf 17062723119) (lf 17062723119)) (node (lf 114379) (lf 25545964586) (lf 114379) (lf 114379)) (lf 34023009005)) (node (node (lf 84643) (lf 54041624) (lf 84643) (lf 84643)) (node (lf 54365831) (lf 8458432386473032) (lf 54365831) (lf 54365831)) (node (lf 27577927) (lf 6697973865543730) (lf 27577927) (lf 27577927)) (lf 211225))) (node (node (node (lf 51718789) (lf 220075) (lf 51718789) (lf 51718789)) (node (lf 25681548967) (lf 24204830766) (lf 25681548967) (lf 25681548967)) (node (lf 8389164252632206) (lf 17624970881032) (lf 8389164252632206) (lf 8389164252632206)) (lf 17074789935)) (node (node (lf 6316367367) (lf 47269428) (lf 6316367367) (lf 6316367367)) (node (lf 50163379) (lf 53526604) (lf 50163379) (lf 50163379)) (node (lf 60999) (lf 17623900280852) (lf 60999) (lf 60999)) (lf 34021427925)) (node (node (lf 14592727393412) (lf 26881331216) (lf 14592727393412) (lf 14592727393412)) (node (lf 25954180767) (lf 8948810281147432) (lf 25954180767) (lf 25954180767)) (node (lf 32815693) (lf 8175853869497386) (lf 32815693) (lf 32815693)) (lf 9024618898766012)) (node (node (lf 13838868007) (lf 14178781253656) (lf 13838868007) (lf 13838868007)) (node (lf 31327621831) (lf 58530830) (lf 31327621831) (lf 31327621831)) (node (lf 16267923017) (lf 17618542037052) (lf 16267923017) (lf 16267923017)) (lf 210223))) (node (node (node (lf 70153) (lf 215409) (lf 70153) (lf 70153)) (node (lf 15450533427) (lf 26890768436) (lf 15450533427) (lf 15450533427)) (node (lf 10891858449) (lf 31712139276) (lf 10891858449) (lf 10891858449)) (lf 8953355324476590)) (node (node (lf 23529856647) (lf 83552) (lf 23529856647) (lf 23529856647)) (node (lf 8202774059) (lf 62972000) (lf 8202774059) (lf 8202774059)) (node (lf 102039) (lf 31986867236) (lf 102039) (lf 102039)) (lf 66973427)) (node (node (lf 79387) (lf 8948394743058448) (lf 79387) (lf 79387)) (node (lf 67470013) (lf 14179586569262) (lf 67470013) (lf 67470013)) (node (lf 124645) (lf 67200050) (lf 124645) (lf 124645)) (lf 9024756340350174)) (node (node (lf 14103629349) (lf 14044563013656) (lf 14103629349) (lf 14103629349)) (node (lf 53843595) (lf 58549298) (lf 53843595) (lf 53843595)) (node (lf 16042568028328) (lf 17624989755472) (lf 16042568028328) (lf 16042568028328)) (lf 219451)))) (node (node (node (node (lf 71301) (lf 214345) (lf 71301) (lf 71301)) (node (lf 16103756350602) (lf 23395327006) (lf 16103756350602) (lf 16103756350602)) (node (lf 28105345677) (lf 34415151172) (lf 28105345677) (lf 28105345677)) (lf 16805844557)) (node (node (lf 3938827) (lf 215421) (lf 3938827) (lf 3938827)) (node (lf 15719492117) (lf 50364474) (lf 15719492117) (lf 15719492117)) (node (lf 14390073069712) (lf 31712663566) (lf 14390073069712) (lf 14390073069712)) (lf 32408720081)) (node (node (lf 28089588361) (lf 14594748753972) (lf 28089588361) (lf 28089588361)) (node (lf 33873296052) (lf 11978420542494) (lf 33873296052) (lf 33873296052)) (node (lf 47643) (lf 25276479526) (lf 47643) (lf 47643)) (lf 66451179)) (node (node (lf 17055249) (lf 8458424870280208) (lf 17055249) (lf 17055249)) (node (lf 8036082504795268) (lf 25801293882) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 26511909) (lf 31998401616) (lf 26511909) (lf 26511909)) (lf 208131))) (node (node (node (lf 18092549) (lf 221525) (lf 18092549) (lf 18092549)) (node (lf 8468059687) (lf 24471694376) (lf 8468059687) (lf 8468059687)) (node (lf 14919441935) (lf 27952979976) (lf 14919441935) (lf 14919441935)) (lf 8882986311862476)) (node (node (lf 20191749) (lf 26210267152) (lf 20191749) (lf 20191749)) (node (lf 64318101) (lf 50393152) (lf 64318101) (lf 64318101)) (node (lf 32940337861) (lf 31177363476) (lf 32940337861) (lf 32940337861)) (lf 125557)) (node (node (lf 11422411283) (lf 12526286286864) (lf 11422411283) (lf 11422411283)) (node (lf 17062196791) (lf 8950045889560606) (lf 17062196791) (lf 17062196791)) (node (lf 128723) (lf 31720003626) (lf 128723) (lf 128723)) (lf 34560404189)) (node (node (lf 13914661) (lf 61464) (lf 13914661) (lf 13914661)) (node (lf 14112034373) (lf 8458432923343948) (lf 14112034373) (lf 14112034373)) (node (lf 62771943) (lf 8386961177345074) (lf 62771943) (lf 62771943)) (lf 210207))) (node (node (node (lf 10228231) (lf 207203) (lf 10228231) (lf 10228231)) (node (lf 32128196267) (lf 26889195566) (lf 32128196267) (lf 32128196267)) (node (lf 10892384841) (lf 22048425996) (lf 10892384841) (lf 10892384841)) (lf 32409245391)) (node (node (lf 21378702987) (lf 83514) (lf 21378702987) (lf 21378702987)) (node (lf 64843431) (lf 34144844876) (lf 64843431) (lf 64843431)) (node (lf 111315) (lf 22860026916) (lf 111315) (lf 111315)) (lf 17350255036628)) (node (node (lf 14430743) (lf 37797904) (lf 14430743) (lf 14430743)) (node (lf 34275684015) (lf 13216704918568) (lf 34275684015) (lf 34275684015)) (node (lf 33880910028) (lf 8177090820087850) (lf 33880910028) (lf 33880910028)) (lf 13449173917031518)) (node (node (lf 23532490375) (lf 12530312829976) (lf 23532490375) (lf 23532490375)) (node (lf 31329723081) (lf 55388180) (lf 31329723081) (lf 31329723081)) (node (lf 15194165801) (lf 17620152655932) (lf 15194165801) (lf 15194165801)) (lf 211253))) (node (node (node (lf 9808654857) (lf 199029) (lf 9808654857) (lf 9808654857)) (node (lf 32662447763) (lf 47235124) (lf 32662447763) (lf 32662447763)) (node (lf 15192072777) (lf 8315762698642444) (lf 15192072777) (lf 15192072777)) (lf 8953285932850350)) (node (node (lf 7259957204161670) (lf 63014512) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 5660817894048293914) (lf 62976112) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 25473621) (lf 6908391025828900) (lf 25473621) (lf 25473621)) (lf 64868023)) (node (node (lf 41760395) (lf 6415944567515152) (lf 41760395) (lf 41760395)) (node (lf 101059) (lf 8950048037044270) (lf 101059) (lf 101059)) (node (lf 124647) (lf 31187849276) (lf 124647) (lf 124647)) (lf 8989227831901374)) (node (node (lf 22726658697) (lf 17480549957656) (lf 22726658697) (lf 22726658697)) (node (lf 105037) (lf 58555454) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 17624997619822) (lf 29153899) (lf 29153899)) (lf 211265)))) (node (node (node (node (lf 71303) (lf 216397) (lf 71303) (lf 71303)) (node (lf 11291149) (lf 25811255326) (lf 11291149) (lf 11291149)) (node (lf 31867640517) (lf 19094576136) (lf 31867640517) (lf 31867640517)) (lf 32825965)) (node (node (lf 40704651) (lf 210303) (lf 40704651) (lf 40704651)) (node (lf 49638067) (lf 55617594) (lf 49638067) (lf 49638067)) (node (lf 43603) (lf 22050523156) (lf 43603) (lf 43603)) (lf 16593399697616)) (node (node (lf 27955371148) (lf 26894700602) (lf 27955371148) (lf 27955371148)) (node (lf 8740697655) (lf 7260371382986782) (lf 8740697655) (lf 8740697655)) (node (lf 63051) (lf 32792700966) (lf 63051) (lf 63051)) (lf 16807942717)) (node (node (lf 25440785) (lf 44060696) (lf 25440785) (lf 25440785)) (node (lf 20746823) (lf 8458018995867712) (lf 20746823) (lf 20746823)) (node (lf 61196965) (lf 32810002536) (lf 61196965) (lf 61196965)) (lf 200969))) (node (node (node (lf 37032581) (lf 217431) (lf 37032581) (lf 37032581)) (node (lf 14914706987) (lf 27424495656) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853485730830) (lf 6626912288924680) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 17349179197644)) (node (node (lf 19364385924) (lf 34328) (lf 19364385924) (lf 19364385924)) (node (lf 32930876053) (lf 27701320776) (lf 32930876053) (lf 32930876053)) (node (lf 7755433910044820) (lf 6626913899537428) (lf 7755433910044820) (lf 7755433910044820)) (lf 16808995413)) (node (node (lf 9714463336047620) (lf 17336668008464) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8470158879) (lf 14177443814430) (lf 8470158879) (lf 8470158879)) (node (lf 128667) (lf 6626916852327466) (lf 128667) (lf 128667)) (lf 34560391869)) (node (node (lf 12392097727620) (lf 21221620760) (lf 12392097727620) (lf 12392097727620)) (node (lf 14114132549) (lf 14596203128910) (lf 14114132549) (lf 14114132549)) (node (lf 64872167) (lf 6909218880781372) (lf 64872167) (lf 64872167)) (lf 198949))) (node (node (node (lf 39654023) (lf 207209) (lf 39654023) (lf 39654023)) (node (lf 13080233331854) (lf 45662254) (lf 13080233331854) (lf 13080233331854)) (node (lf 13040393801) (lf 6696731814679564) (lf 13040393801) (lf 13040393801)) (lf 32409243311)) (node (node (lf 23526186631) (lf 50366016) (lf 23526186631) (lf 23526186631)) (node (lf 48065193) (lf 54063182) (lf 48065193) (lf 48065193)) (node (lf 111255) (lf 8385584908751908) (lf 111255) (lf 111255)) (lf 8883330578753716)) (node (node (lf 41758355) (lf 34129116176) (lf 41758355) (lf 41758355)) (node (lf 17480567057582) (lf 8950596987555880) (lf 17480567057582) (lf 17480567057582)) (node (lf 48671) (lf 17623369175082) (lf 48671) (lf 48671)) (lf 6885977045520137278)) (node (node (lf 31052357287) (lf 24442858520) (lf 31052357287) (lf 31052357287)) (node (lf 7614145052117128) (lf 58542116) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32407670441) (lf 8390123615475772) (lf 32407670441) (lf 32407670441)) (lf 210231))) (node (node (node (lf 22720877191) (lf 211321) (lf 22720877191) (lf 22720877191)) (node (lf 8527149196461202) (lf 34138553396) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 6056784125626454032) (lf 8316587332369420) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 15195755089)) (node (node (lf 4464141) (lf 66160252) (lf 4464141) (lf 4464141)) (node (lf 17070651) (lf 66649208) (lf 17070651) (lf 17070651)) (node (lf 25473609) (lf 8597928093448228) (lf 25473609) (lf 25473609)) (lf 25854794590296)) (node (node (lf 5155429569463331854) (lf 19352548368) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11428729413) (lf 7190143030029364) (lf 11428729413) (lf 11428729413)) (node (lf 120515) (lf 67205180) (lf 120515) (lf 120515)) (lf 34560402113)) (node (node (lf 31317118601) (lf 16520084232216) (lf 31317118601) (lf 31317118601)) (node (lf 5984586550283113540) (lf 61980268) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 62773995) (lf 219457)))) (node (node (node (node (lf 75403) (lf 218447) (lf 75403) (lf 75403)) (node (lf 28595725) (lf 28495620126) (lf 28595725) (lf 28595725)) (node (lf 8318658068976836) (lf 8596275067897864) (lf 8318658068976836) (lf 8318658068976836)) (lf 6561611630829422668)) (node (node (lf 44899979) (lf 217471) (lf 44899979) (lf 44899979)) (node (lf 32932981427) (lf 66123834) (lf 32932981427) (lf 32932981427)) (node (lf 124627) (lf 17614236567572) (lf 124627) (lf 124627)) (lf 124531)) (node (node (lf 4938833749578622995) (lf 51179578) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8740695599) (lf 7049402587835422) (lf 8740695599) (lf 8740695599)) (node (lf 113363) (lf 8177090283216934) (lf 113363) (lf 113363)) (lf 13378667731269692)) (node (node (lf 18979) (lf 29720) (lf 18979) (lf 18979)) (node (lf 54366919) (lf 14045642004552) (lf 54366919) (lf 54366919)) (node (lf 64342725) (lf 67229804) (lf 64342725) (lf 64342725)) (lf 206095))) (node (node (node (lf 39131781) (lf 213345) (lf 39131781) (lf 39131781)) (node (lf 14914706959) (lf 32256352296) (lf 14914706959) (lf 14914706959)) (node (lf 32132404879) (lf 8175711867140104) (lf 32132404879) (lf 32132404879)) (lf 17075330639)) (node (node (lf 27418237572) (lf 44123688) (lf 27418237572) (lf 27418237572)) (node (lf 15986353703) (lf 52490312) (lf 15986353703) (lf 15986353703)) (node (lf 48729) (lf 8597925945964564) (lf 48729) (lf 48729)) (lf 6705727163172169780)) (node (node (lf 28635900549) (lf 24196966416) (lf 28635900549) (lf 28635900549)) (node (lf 5733016363414871070) (lf 6415535471877160) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 25475661) (lf 8175716430542890) (lf 25475661) (lf 25475661)) (lf 34019326653)) (node (node (lf 15692243223684) (lf 11979749609496) (lf 15692243223684) (lf 15692243223684)) (node (lf 5912387943877872708) (lf 17349552955488) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60657319) (lf 8598068753628220) (lf 60657319) (lf 60657319)) (lf 200999))) (node (node (node (lf 52240007) (lf 205711) (lf 52240007) (lf 52240007)) (node (lf 16380782791822) (lf 34136980526) (lf 16380782791822) (lf 16380782791822)) (node (lf 13040393745) (lf 25538100236) (lf 13040393745) (lf 13040393745)) (lf 34288293551)) (node (node (lf 27829019279) (lf 54101582) (lf 27829019279) (lf 27829019279)) (node (lf 47802536) (lf 32267886676) (lf 47802536) (lf 47802536)) (node (lf 114375) (lf 26349701156) (lf 114375) (lf 114375)) (lf 33354359)) (node (node (lf 48049799) (lf 8455126335372304) (lf 48049799) (lf 48049799)) (node (lf 17071677) (lf 7260510969424942) (lf 17071677) (lf 17071677)) (node (lf 12391577405141072) (lf 25548061746) (lf 12391577405141072) (lf 12391577405141072)) (lf 34560929519)) (node (node (lf 8104935117636742) (lf 25786610712) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8177645701662856) (lf 58543142) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31332864681) (lf 17624179727422) (lf 31332864681) (lf 31332864681)) (lf 220471))) (node (node (node (lf 27015844485) (lf 217465) (lf 27015844485) (lf 27015844485)) (node (lf 8201201189) (lf 27428165686) (lf 8201201189) (lf 8201201189)) (node (lf 32401366729) (lf 8601223407130636) (lf 32401366729) (lf 32401366729)) (lf 25303962406992)) (node (node (lf 21242383) (lf 14594742986782) (lf 21242383) (lf 21242383)) (node (lf 32799291) (lf 11566093717534) (lf 32799291) (lf 32799291)) (node (lf 23368217) (lf 17623367602212) (lf 23368217) (lf 23368217)) (lf 128635)) (node (node (lf 15277104901262) (lf 7191375148781584) (lf 15277104901262) (lf 15277104901262)) (node (lf 28642218693) (lf 7191379980619828) (lf 28642218693) (lf 28642218693)) (node (lf 100003) (lf 32798992446) (lf 100003) (lf 100003)) (lf 17695063007424)) (node (node (lf 61166217) (lf 28485658648) (lf 61166217) (lf 61166217)) (node (lf 5984586550283110412) (lf 131283) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 65920747) (lf 200005))))) (node (node (node (node (node (lf 5639) (lf 209223) (lf 5639) (lf 5639)) (node (lf 28079659) (lf 17349552955416) (lf 28079659) (lf 28079659)) (node (lf 31863445133) (lf 16247776925758) (lf 31863445133) (lf 31863445133)) (lf 8812479994762410)) (node (node (lf 13766479907972) (lf 211325) (lf 13766479907972) (lf 13766479907972)) (node (lf 15717393941) (lf 47771702) (lf 15717393941) (lf 15717393941)) (node (lf 32401365649) (lf 6626363338413070) (lf 32401365649) (lf 32401365649)) (lf 32409244369)) (node (node (lf 19499129481) (lf 17343522076702) (lf 19499129481) (lf 19499129481)) (node (lf 34007775925) (lf 6415534129699870) (lf 34007775925) (lf 34007775925)) (node (lf 47699) (lf 8315216432485414) (lf 47699) (lf 47699)) (lf 32298555)) (node (node (lf 8139281) (lf 8950593766330384) (lf 8139281) (lf 8139281)) (node (lf 28642216581) (lf 17479207796790) (lf 28642216581) (lf 28642216581)) (node (lf 27576869) (lf 67209284) (lf 27576869) (lf 27576869)) (lf 203659))) (node (node (node (lf 6836920372497540) (lf 214357) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 20630354285604) (lf 34132786206) (lf 20630354285604) (lf 20630354285604)) (node (lf 8318658068973708) (lf 7330049980126216) (lf 8318658068973708) (lf 8318658068973708)) (lf 32408718029)) (node (node (lf 72205) (lf 13421542128656) (lf 72205) (lf 72205)) (node (lf 64322229) (lf 28504533056) (lf 64322229) (lf 64322229)) (node (lf 6128138514200037396) (lf 17615041877012) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64874163)) (node (node (lf 47003283) (lf 33874049144) (lf 47003283) (lf 47003283)) (node (lf 17062723103) (lf 13215362741278) (lf 17062723103) (lf 17062723103)) (node (lf 128735) (lf 26351274026) (lf 128735) (lf 128735)) (lf 34023008957)) (node (node (lf 85667) (lf 55617560) (lf 85667) (lf 85667)) (node (lf 8106588688450694) (lf 8458844703336520) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577895) (lf 8175717504284722) (lf 27577895) (lf 27577895)) (lf 214297))) (node (node (node (lf 51726981) (lf 197987) (lf 51726981) (lf 51726981)) (node (lf 23533014671) (lf 24473267246) (lf 23533014671) (lf 23533014671)) (node (lf 8389164252630158) (lf 19095624716) (lf 8389164252630158) (lf 8389164252630158)) (lf 6597710796861000750)) (node (node (lf 10615537167) (lf 51210292) (lf 10615537167) (lf 10615537167)) (node (lf 48064167) (lf 32265789516) (lf 48064167) (lf 48064167)) (node (lf 36375) (lf 17624168717332) (lf 36375) (lf 36375)) (lf 34021427893)) (node (node (lf 14592727393412) (lf 27418204176) (lf 14592727393412) (lf 14592727393412)) (node (lf 34276212399) (lf 12392079583272) (lf 34276212399) (lf 34276212399)) (node (lf 58043085) (lf 17617732009002) (lf 58043085) (lf 58043085)) (lf 8918858818762940)) (node (node (lf 5299825134215644166) (lf 22573764632) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31327621829) (lf 14525348215822) (lf 31327621829) (lf 31327621829)) (node (lf 16270021221) (lf 8177093236006972) (lf 16270021221) (lf 16270021221)) (lf 216367))) (node (node (node (lf 5509489161) (lf 216433) (lf 5509489161) (lf 5509489161)) (node (lf 5516420955041973266) (lf 27427641396) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15192072781) (lf 31980575756) (lf 15192072781) (lf 15192072781)) (lf 8460704723606702)) (node (node (lf 27829018247) (lf 49219) (lf 27829018247) (lf 27829018247)) (node (lf 8471209515) (lf 61536) (lf 8471209515) (lf 8471209515)) (node (lf 126615) (lf 32792176676) (lf 126615) (lf 126615)) (lf 64874167)) (node (node (lf 15482395) (lf 6415532250651664) (lf 15482395) (lf 15482395)) (node (lf 34410429628) (lf 23379080238) (lf 34410429628) (lf 34410429628)) (node (lf 117443) (lf 25550683196) (lf 117443) (lf 117443)) (lf 9024756340341950)) (node (node (lf 14103629321) (lf 14594320924696) (lf 14103629321) (lf 14103629321)) (node (lf 61710027) (lf 55408700) (lf 61710027) (lf 61710027)) (node (lf 16524007542952) (lf 8601235755161704) (lf 16524007542952) (lf 16524007542952)) (lf 220475)))) (node (node (node (node (lf 75397) (lf 216393) (lf 75397) (lf 75397)) (node (lf 31451858058) (lf 24200636446) (lf 31451858058) (lf 31451858058)) (node (lf 31867642573) (lf 34423809652) (lf 31867642573) (lf 31867642573)) (lf 32823915)) (node (node (lf 11278859) (lf 217469) (lf 11278859) (lf 11278859)) (node (lf 15717386773) (lf 52465722) (lf 15717386773) (lf 15717386773)) (node (lf 16520780028048) (lf 67181582) (lf 16520780028048) (lf 16520780028048)) (lf 34557254353)) (node (node (lf 19498866824) (lf 26219704372) (lf 19498866824) (lf 19498866824)) (node (lf 66158781) (lf 8948808938970142) (lf 66158781) (lf 66158781)) (node (lf 42571) (lf 25544916006) (lf 42571) (lf 42571)) (lf 66975475)) (node (node (lf 25443857) (lf 16512031178768) (lf 25443857) (lf 25443857)) (node (lf 8036632260609156) (lf 17480549957690) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62247653) (lf 67215440) (lf 62247653) (lf 62247653)) (lf 220075))) (node (node (node (lf 5511685) (lf 210263) (lf 5511685) (lf 5511685)) (node (lf 6319525391) (lf 44069928) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485732934) (lf 31174217736) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 17349582640356)) (node (node (lf 9434636550935556) (lf 17343518406672) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 25414683285) (lf 33873262656) (lf 25414683285) (lf 25414683285)) (node (lf 29718055573) (lf 31714236436) (lf 29718055573) (lf 29718055573)) (lf 16808995443)) (node (node (lf 11415071237) (lf 19352530960) (lf 11415071237) (lf 11415071237)) (node (lf 8471207455) (lf 13765126950942) (lf 8471207455) (lf 8471207455)) (node (lf 108187) (lf 31988440106) (lf 108187) (lf 108187)) (lf 34560404157)) (node (node (lf 5263726380768838660) (lf 66123800) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 9816541705) (lf 16520084242508) (lf 9816541705) (lf 9816541705)) (node (lf 64869095) (lf 17617734106162) (lf 64869095) (lf 64869095)) (lf 213279))) (node (node (node (lf 18616839) (lf 216423) (lf 18616839) (lf 18616839)) (node (lf 32123999887) (lf 27426068526) (lf 32123999887) (lf 32123999887)) (node (lf 13040393805) (lf 6696319497816076) (lf 13040393805) (lf 13040393805)) (lf 32409245359)) (node (node (lf 23526186635) (lf 99898) (lf 23526186635) (lf 23526186635)) (node (lf 33201942183) (lf 28508203086) (lf 33201942183) (lf 33201942183)) (node (lf 114393) (lf 6274522567693348) (lf 114393) (lf 114393)) (lf 17350255036596)) (node (node (lf 14429715) (lf 32250060816) (lf 14429715) (lf 14429715)) (node (lf 34275683999) (lf 22573773864) (lf 34275683999) (lf 34275683999)) (node (lf 49759) (lf 8388197054193706) (lf 49759) (lf 49759)) (lf 13449173917023294)) (node (node (lf 31050257063) (lf 23369112600) (lf 31050257063) (lf 31050257063)) (node (lf 31327621769) (lf 58533908) (lf 31327621769) (lf 31327621769)) (node (lf 16267907625) (lf 8319479992864828) (lf 16267907625) (lf 16267907625)) (lf 214325))) (node (node (node (lf 4758337232222555140) (lf 205173) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 32662972051) (lf 32259498036) (lf 32662972051) (lf 32662972051)) (node (lf 13040390673) (lf 6697968765270028) (lf 13040390673) (lf 13040390673)) (lf 123505)) (node (node (lf 7259959083209862) (lf 83576) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 5660817894048289818) (lf 33885845616) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23374409) (lf 8597240898675748) (lf 23374409) (lf 23374409)) (lf 17487962426550)) (node (node (lf 21247108234) (lf 7190000759236624) (lf 21247108234) (lf 21247108234)) (node (lf 102083) (lf 14179591298094) (lf 102083) (lf 102083)) (node (lf 118467) (lf 31724722236) (lf 118467) (lf 118467)) (lf 34560932593)) (node (node (lf 31317118629) (lf 26868748312) (lf 31317118629) (lf 31317118629)) (node (lf 14651005509) (lf 55412804) (lf 14651005509) (lf 14651005509)) (lf 28628523) (lf 213313)))) (node (node (node (node (lf 75399) (lf 210255) (lf 75399) (lf 75399)) (node (lf 28595749) (lf 26885001246) (lf 28595749) (lf 28595749)) (node (lf 29715958413) (lf 22047377416) (lf 29715958413) (lf 29715958413)) (lf 29678157)) (node (node (lf 44898955) (lf 211867) (lf 44898955) (lf 44898955)) (node (lf 47539877) (lf 49210) (lf 47539877) (lf 47539877)) (node (lf 42515) (lf 6274108103346196) (lf 42515) (lf 42515)) (lf 17624595028176)) (node (node (lf 27955371144) (lf 27431573562) (lf 27955371144) (lf 27955371144)) (node (lf 8740697647) (lf 12390737405982) (lf 8740697647) (lf 8740697647)) (node (lf 38427) (lf 67193894) (lf 38427) (lf 38427)) (lf 13378667733375068)) (node (node (lf 25461273) (lf 45636632) (lf 25461273) (lf 25461273)) (node (lf 27038279) (lf 16518473629760) (lf 27038279) (lf 27038279)) (node (lf 64346853) (lf 67227752) (lf 64346853) (lf 64346853)) (lf 206089))) (node (node (node (lf 39129733) (lf 218455) (lf 39129733) (lf 39129733)) (node (lf 14910510607) (lf 27692932136) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853350202382) (lf 6697968228399112) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 17349582637260)) (node (node (lf 14038137640068) (lf 99864) (lf 14038137640068) (lf 14038137640068)) (node (lf 8597930391455892) (lf 28506630216) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 8600134121530516) (lf 6697282644239380) (lf 8600134121530516) (lf 8600134121530516)) (lf 16808995381)) (node (node (lf 9716666117399556) (lf 21244165136) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 17062194735) (lf 16513910226974) (lf 17062194735) (lf 17062194735)) (node (lf 8811378329097370) (lf 6697285597029418) (lf 8811378329097370) (lf 8811378329097370)) (lf 34021432029)) (node (node (lf 15692244011682) (lf 16513910193176) (lf 15692244011682) (lf 15692244011682)) (node (lf 10890807817) (lf 8458845508642894) (lf 10890807817) (lf 10890807817)) (node (lf 62770887) (lf 7331431348993084) (lf 62770887) (lf 62770887)) (lf 207141))) (node (node (node (lf 43848327) (lf 209257) (lf 43848327) (lf 43848327)) (node (lf 16380782793894) (lf 32257925166) (lf 16380782793894) (lf 16380782793894)) (node (lf 15187877449) (lf 6907838048785420) (lf 15187877449) (lf 15187877449)) (lf 34288819919)) (node (node (lf 27821153927) (lf 51216448) (lf 27821153927) (lf 27821153927)) (node (lf 50687657) (lf 33876932686) (lf 50687657) (lf 50687657)) (node (lf 108231) (lf 23933772836) (lf 108231) (lf 108231)) (lf 17350251358388)) (node (node (lf 48049811) (lf 5921851526102032) (lf 48049811) (lf 48049811)) (node (lf 17480567057566) (lf 12392884889646) (lf 17480567057566) (lf 17480567057566)) (node (lf 114383) (lf 17623906048042) (lf 114383) (lf 114383)) (lf 34560931575)) (node (node (lf 6415535501558918) (lf 14043220831256) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8177095005538440) (lf 14523743364132) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31333388969) (lf 8601229849581628) (lf 31333388969) (lf 31333388969)) (lf 213303))) (node (node (node (lf 27015844487) (lf 213369) (lf 27015844487) (lf 27015844487)) (node (lf 16654319568018) (lf 47739958) (lf 16654319568018) (lf 16654319568018)) (node (lf 28105874121) (lf 17618529454092) (lf 28105874121) (lf 28105874121)) (lf 15195230801)) (node (node (lf 10876100109) (lf 66668158) (lf 10876100109) (lf 10876100109)) (node (lf 16794286651) (lf 34157427836) (lf 16794286651) (lf 16794286651)) (node (lf 31769177) (lf 17617461999652) (lf 31769177) (lf 31769177)) (lf 13237654830239832)) (node (node (lf 21381328527) (lf 7050087903559696) (lf 21381328527) (lf 21381328527)) (node (lf 5840188786643076100) (lf 8456780434664500) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120483) (lf 31188373566) (lf 120483) (lf 120483)) (lf 34560669936)) (node (node (lf 44386953) (lf 27411912728) (lf 44386953) (lf 44386953)) (node (lf 5984022775292528652) (lf 62504558) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 65919723) (lf 220481)))) (node (node (node (node (lf 83595) (lf 221519) (lf 83595) (lf 83595)) (node (lf 16009741) (lf 41467934) (lf 16009741) (lf 16009741)) (node (lf 7754883078391948) (lf 22315813896) (lf 7754883078391948) (lf 7754883078391948)) (lf 34020383467)) (node (node (lf 53288587) (lf 219519) (lf 53288587) (lf 53288587)) (node (lf 24340417173) (lf 66649146) (lf 24340417173) (lf 24340417173)) (node (lf 108179) (lf 22318959636) (lf 108179) (lf 108179)) (lf 30729779)) (node (node (lf 39660179) (lf 27431596108) (lf 39660179) (lf 39660179)) (node (lf 8740695583) (lf 7190140077239326) (lf 8740695583) (lf 8740695583)) (node (lf 113355) (lf 17624978745382) (lf 113355) (lf 113355)) (lf 13378666925963324)) (node (node (lf 20003) (lf 50364440) (lf 20003) (lf 20003)) (node (lf 60658375) (lf 8458294947518536) (lf 60658375) (lf 60658375)) (node (lf 64342693) (lf 32811575406) (lf 64342693) (lf 64342693)) (lf 214291))) (node (node (node (lf 43326085) (lf 215393) (lf 43326085) (lf 43326085)) (node (lf 10633247847109670) (lf 44101672) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 32132402831) (lf 17617454659592) (lf 32132402831) (lf 32132402831)) (lf 17075330607)) (node (node (lf 73231) (lf 51204136) (lf 73231) (lf 73231)) (node (lf 10915272581735446) (lf 34143796296) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 45639) (lf 17617457805332) (lf 45639) (lf 45639)) (lf 34021435093)) (node (node (lf 24198325380) (lf 24465402896) (lf 24198325380) (lf 24198325380)) (node (lf 25954184879) (lf 11979752758312) (lf 25954184879) (lf 25954184879)) (node (lf 32817757) (lf 8597928898754602) (lf 32817757) (lf 32817757)) (lf 9024618900871388)) (node (node (lf 85543) (lf 12392068042776) (lf 85543) (lf 85543)) (node (lf 5911824443228325896) (lf 58527752) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 17617736727612) (lf 8671741968485542) (lf 8671741968485542)) (lf 208167))) (node (node (node (lf 43855495) (lf 207215) (lf 43855495) (lf 43855495)) (node (lf 91699) (lf 24474840116) (lf 91699) (lf 91699)) (node (lf 15187877393) (lf 26343409676) (lf 15187877393) (lf 15187877393)) (lf 34288291503)) (node (node (lf 23529856651) (lf 55658068) (lf 23529856651) (lf 23529856651)) (node (lf 50425000) (lf 55636052) (lf 50425000) (lf 50425000)) (node (lf 126687) (lf 27960320036) (lf 126687) (lf 126687)) (lf 31780455)) (node (node (lf 6565397) (lf 8877338803584016) (lf 6565397) (lf 6565397)) (node (lf 42966744124) (lf 12530323844142) (lf 42966744124) (lf 42966744124)) (node (lf 6381115388755739682) (lf 26353371186) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560929471)) (node (node (lf 8104935922943110) (lf 25195544) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 20748875) (lf 55399466) (lf 20748875) (lf 20748875)) (node (lf 32407655081) (lf 17624985036862) (lf 32407655081) (lf 32407655081)) (lf 210235))) (node (node (node (lf 27022135941) (lf 219513) (lf 27022135941) (lf 27022135941)) (node (lf 8201201173) (lf 27696602166) (lf 8201201173) (lf 8201201173)) (node (lf 28105872017) (lf 17624971929612) (lf 28105872017) (lf 28105872017)) (lf 32409246441)) (node (node (lf 4463113) (lf 21918957598) (lf 4463113) (lf 4463113)) (node (lf 17070645) (lf 6766965536346142) (lf 17070645) (lf 17070645)) (node (lf 31765017) (lf 17624978221092) (lf 31765017) (lf 31765017)) (lf 33356411)) (node (node (lf 15281266963606) (lf 7261743893483536) (lf 15281266963606) (lf 15281266963606)) (node (lf 27567426181) (lf 7262023603230772) (lf 27567426181) (lf 27567426181)) (node (lf 8530729332999330) (lf 67206206) (lf 8530729332999330) (lf 8530729332999330)) (lf 34560663744)) (node (node (lf 15965644998792) (lf 32241664024) (lf 15965644998792) (lf 15965644998792)) (node (lf 28105348805) (lf 131295) (lf 28105348805) (lf 28105348805)) (lf 62772939) (lf 202053))))) (node (node (node (node (node (lf 4650039322884967428) (lf 211273) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 23398794378) (lf 34124394520) (lf 23398794378) (lf 23398794378)) (node (lf 29717011141) (lf 16383605267518) (lf 29717011141) (lf 29717011141)) (lf 121453)) (node (node (lf 13766481744518) (lf 212349) (lf 13766481744518) (lf 13766481744518)) (node (lf 8201194005) (lf 33870641206) (lf 8201194005) (lf 8201194005)) (node (lf 32401363601) (lf 25270188046) (lf 32401363601) (lf 32401363601)) (lf 34557255377)) (node (node (lf 28089589389) (lf 12531118139427) (lf 28089589389) (lf 28089589389)) (node (lf 50428596) (lf 11978410581022) (lf 50428596) (lf 50428596)) (node (lf 47691) (lf 17615046595622) (lf 47691) (lf 47691)) (lf 66976507)) (node (node (lf 17055257) (lf 7262018771392528) (lf 17055257) (lf 17055257)) (node (lf 30791797381) (lf 14594320924730) (lf 30791797381) (lf 30791797381)) (node (lf 28625477) (lf 31193092176) (lf 28625477) (lf 28625477)) (lf 206083))) (node (node (node (lf 68101) (lf 217429) (lf 68101) (lf 68101)) (node (lf 20630354285580) (lf 23397948456) (lf 20630354285580) (lf 20630354285580)) (node (lf 14919441991) (lf 25268615176) (lf 14919441991) (lf 14919441991)) (lf 34020383437)) (node (node (lf 20191755) (lf 14044983498768) (lf 20191755) (lf 20191755)) (node (lf 47532693) (lf 50380864) (lf 47532693) (lf 47532693)) (node (lf 6128983214411523092) (lf 25271760916) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65922739)) (node (node (lf 7400970914441363) (lf 37761040) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8471211567) (lf 21231596574) (lf 8471211567) (lf 8471211567)) (node (lf 114331) (lf 27961892906) (lf 114331) (lf 114331)) (lf 34023004861)) (node (node (lf 87715) (lf 49176) (lf 87715) (lf 87715)) (node (lf 102985) (lf 16519547371592) (lf 102985) (lf 102985)) (node (lf 29150759) (lf 8597929972496434) (lf 29150759) (lf 29150759)) (lf 218393))) (node (node (node (lf 6907426824589445) (lf 200035) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 32123999911) (lf 45642798) (lf 32123999911) (lf 32123999911)) (node (lf 8389164117101710) (lf 19900934156) (lf 8389164117101710) (lf 8389164117101710)) (lf 6597218146260130862)) (node (node (lf 4866635143709728266) (lf 47793718) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 50163367) (lf 53538892) (lf 50163367) (lf 50163367)) (node (lf 60951) (lf 17624974026772) (lf 60951) (lf 60951)) (lf 34021419701)) (node (node (lf 28501420676) (lf 27686640656) (lf 28501420676) (lf 28501420676)) (node (lf 34276212383) (lf 12529508576296) (lf 34276212383) (lf 34276212383)) (node (lf 66435797) (lf 8317003675764778) (lf 66435797) (lf 66435797)) (lf 9024618093459644)) (node (node (lf 5299825683971458054) (lf 17477328719896) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28104297097) (lf 14521860114452) (lf 28104297097) (lf 28104297097)) (node (lf 16270021193) (lf 8317830725410876) (lf 16270021193) (lf 16270021193)) (lf 220463))) (node (node (node (lf 9804456457) (lf 218023) (lf 9804456457) (lf 9804456457)) (node (lf 24609384083) (lf 27696077876) (lf 24609384083) (lf 24609384083)) (node (lf 13040392721) (lf 32785885196) (lf 13040392721) (lf 13040392721)) (lf 8953355324464302)) (node (node (lf 27829026447) (lf 99936) (lf 27829026447) (lf 27829026447)) (node (lf 5658706694147429402) (lf 66123872) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 8670640303869078) (lf 67192868) (lf 8670640303869078) (lf 8670640303869078)) (lf 66973415)) (node (node (lf 15480339) (lf 11976531532816) (lf 15480339) (lf 15480339)) (node (lf 35395) (lf 17478134035502) (lf 35395) (lf 35395)) (node (lf 117411) (lf 26355992636) (lf 117411) (lf 117411)) (lf 9024756338244798)) (node (node (lf 14103628297) (lf 25801293848) (lf 14103628297) (lf 14103628297)) (node (lf 54367883) (lf 58554428) (lf 54367883) (lf 54367883)) (node (lf 16524007018664) (lf 17624996046952) (lf 16524007018664) (lf 16524007018664)) (lf 197951)))) (node (node (node (node (lf 83589) (lf 211277) (lf 83589) (lf 83589)) (node (lf 16103756350602) (lf 24469072926) (lf 16103756350602) (lf 16103756350602)) (node (lf 29717011085) (lf 18826139656) (lf 29717011085) (lf 29717011085)) (lf 15195228749)) (node (node (lf 11279883) (lf 219517) (lf 11279883) (lf 11279883)) (node (lf 10844766129644564) (lf 53516346) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 16520780026000) (lf 6697969033705486) (lf 16520780026000) (lf 16520780026000)) (lf 34557252305)) (node (node (lf 14313150027912) (lf 17343527843892) (lf 14313150027912) (lf 14313150027912)) (node (lf 66157236) (lf 12390727444510) (lf 66157236) (lf 66157236)) (node (lf 63059) (lf 31182082086) (lf 63059) (lf 63059)) (lf 66975467)) (node (node (lf 25461279) (lf 17336668045328) (lf 25461279) (lf 25461279)) (node (lf 8036632797480068) (lf 34124382266) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 31736256616) (lf 64344805) (lf 64344805)) (lf 222127))) (node (node (node (lf 18094597) (lf 213335) (lf 18094597) (lf 18094597)) (node (lf 14910510631) (lf 25813876776) (lf 14910510631) (lf 14910510631)) (node (lf 6020121941324106766) (lf 31711090696) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 16524545476812)) (node (node (lf 27552717451) (lf 17944) (lf 27552717451) (lf 27552717451)) (node (lf 32932981413) (lf 34141699136) (lf 32932981413) (lf 32932981413)) (node (lf 32939281045) (lf 32787982356) (lf 32939281045) (lf 32939281045)) (lf 16271074901)) (node (node (lf 11422413333) (lf 16512031141904) (lf 11422413333) (lf 11422413333)) (node (lf 17062196783) (lf 8458289310373918) (lf 17062196783) (lf 17062196783)) (node (lf 128715) (lf 32793749546) (lf 128715) (lf 128715)) (lf 34560400093)) (node (node (lf 24337795717) (lf 66649112) (lf 24337795717) (lf 24337795717)) (node (lf 14114132551) (lf 27411923020) (lf 14114132551) (lf 14114132551)) (node (lf 61198023) (lf 17623371272242) (lf 61198023) (lf 61198023)) (lf 218399))) (node (node (node (lf 10231303) (lf 199017) (lf 10231303) (lf 10231303)) (node (lf 25681546895) (lf 27694505006) (lf 25681546895) (lf 25681546895)) (node (lf 15187877453) (lf 22316862476) (lf 15187877453) (lf 15187877453)) (lf 34288819943)) (node (node (lf 27821153931) (lf 50364451) (lf 27821153931) (lf 27821153931)) (node (lf 8668436843023510) (lf 54050894) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111303) (lf 6626366291203108) (lf 111303) (lf 111303)) (lf 17350255028404)) (node (node (lf 14433815) (lf 37810192) (lf 14433815) (lf 14433815)) (node (lf 34275679903) (lf 17477328729128) (lf 34275679903) (lf 34275679903)) (node (lf 48719) (lf 17620147937322) (lf 48719) (lf 48719)) (lf 13449173914926142)) (node (node (lf 31048683143) (lf 13217510218776) (lf 31048683143) (lf 31048683143)) (node (lf 31329718921) (lf 34415126548) (lf 31329718921) (lf 31329718921)) (node (lf 6489131342348980264) (lf 8389848737566780) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 219445))) (node (node (node (lf 4758337233298133510) (lf 207221) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 12531150963858) (lf 47247412) (lf 12531150963858) (lf 12531150963858)) (node (lf 15187874321) (lf 6909074999375884) (lf 15187874321) (lf 15187874321)) (lf 15195757161)) (node (node (lf 74257) (lf 61507) (lf 74257) (lf 74257)) (node (lf 96829) (lf 34154282096) (lf 96829) (lf 96829)) (node (lf 31765077) (lf 17616119817252) (lf 31765077) (lf 31765077)) (lf 13237654830239832)) (node (node (lf 81439) (lf 12526287350800) (lf 81439) (lf 81439)) (node (lf 104131) (lf 16516057710638) (lf 104131) (lf 104131)) (node (lf 118435) (lf 31993158716) (lf 118435) (lf 118435)) (lf 34560932545)) (node (node (lf 44387977) (lf 26875039768) (lf 44387977) (lf 44387977)) (node (lf 14651005453) (lf 60931688) (lf 14651005453) (lf 14651005453)) (lf 29152811) (lf 215361)))) (node (node (node (node (lf 83591) (lf 215375) (lf 83591) (lf 83591)) (node (lf 16012813) (lf 27421874206) (lf 16012813) (lf 16012813)) (node (lf 31863442061) (lf 6625950216243208) (lf 31863442061) (lf 31863442061)) (lf 32823909)) (node (node (lf 53287563) (lf 213375) (lf 53287563) (lf 53287563)) (node (lf 47539861) (lf 62971962) (lf 47539861) (lf 47539861)) (node (lf 109267) (lf 6625951826855956) (lf 109267) (lf 109267)) (lf 17624595026128)) (node (node (lf 27955370120) (lf 27691621434) (lf 27955370120) (lf 27955370120)) (node (lf 8740697631) (lf 8456640042919966) (lf 8740697631) (lf 8740697631)) (node (lf 63003) (lf 6697972254930982) (lf 63003) (lf 63003)) (lf 13378667733375036)) (node (node (lf 25461265) (lf 47212568) (lf 25461265) (lf 25461265)) (node (lf 20745735) (lf 17480549974080) (lf 20745735) (lf 20745735)) (node (lf 62245573) (lf 32005741676) (lf 62245573) (lf 62245573)) (lf 208137))) (node (node (node (lf 43324037) (lf 207763) (lf 43324037) (lf 43324037)) (node (lf 8468057615) (lf 28498241576) (lf 8468057615) (lf 8468057615)) (node (lf 28105873039) (lf 6909074462504968) (lf 28105873039) (lf 28105873039)) (lf 122479)) (node (node (lf 27418237578) (lf 33874049048) (lf 27418237578) (lf 27418237578)) (node (lf 93751) (lf 52478024) (lf 93751) (lf 93751)) (node (lf 8599858840176788) (lf 8597238751192084) (lf 8599858840176788) (lf 8599858840176788)) (lf 16271059509)) (node (node (lf 9716666118187524) (lf 22586347536) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 17062194719) (lf 17338547093534) (lf 17062194719) (lf 17062194719)) (node (lf 113245) (lf 8597241703982122) (lf 113245) (lf 113245)) (lf 34021431997)) (node (node (lf 15690632610948) (lf 17338547059736) (lf 15690632610948) (lf 15690632610948)) (node (lf 14112033289) (lf 16520352677966) (lf 14112033289) (lf 14112033289)) (node (lf 62770855) (lf 8175856285416508) (lf 62770855) (lf 62770855)) (lf 208165))) (node (node (node (lf 52236935) (lf 212331) (lf 52236935) (lf 52236935)) (node (lf 16378768215182) (lf 45674542) (lf 16378768215182) (lf 16378768215182)) (node (lf 10892382737) (lf 23927481356) (lf 10892382737) (lf 10892382737)) (lf 34288819887)) (node (node (lf 23529857679) (lf 52528712) (lf 23529857679) (lf 23529857679)) (node (lf 50686633) (lf 34145369166) (lf 50686633) (lf 50686633)) (node (lf 126675) (lf 25275955236) (lf 126675) (lf 126675)) (lf 126583)) (node (node (lf 41758343) (lf 6132957760207888) (lf 41758343) (lf 41758343)) (node (lf 17480567053470) (lf 12530313882670) (lf 17480567053470) (lf 17480567053470)) (node (lf 130783) (lf 17624979793962) (lf 130783) (lf 130783)) (lf 34560931567)) (node (node (lf 8104935923207842) (lf 24459111448) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8177644761352328) (lf 15349987703844) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407669449) (lf 17623910766652) (lf 32407669449) (lf 32407669449)) (lf 214327))) (node (node (node (lf 27022135943) (lf 214393) (lf 27022135943) (lf 27022135943)) (node (lf 16654588003474) (lf 25817546806) (lf 16654588003474) (lf 16654588003474)) (node (lf 32401366733) (lf 17620140072972) (lf 32401366733) (lf 32401366733)) (lf 25303962933328)) (node (node (lf 4464137) (lf 66684542) (lf 4464137) (lf 4464137)) (node (lf 16021045) (lf 6133646834028574) (lf 16021045) (lf 16021045)) (node (lf 25473561) (lf 17617730436132) (lf 25473561) (lf 25473561)) (lf 25854794584152)) (node (node (lf 25677346447) (lf 13213492084752) (lf 25677346447) (lf 25677346447)) (node (lf 5840189336398889988) (lf 8949361647578164) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124611) (lf 31725246526) (lf 124611) (lf 124611)) (lf 17695063007424)) (node (node (lf 61166245) (lf 17344721098776) (lf 61166245) (lf 61166245)) (node (lf 5984585725245949964) (lf 64071284) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 62248651) (lf 222127)))) (node (node (node (node (lf 99979) (lf 201041) (lf 99979) (lf 99979)) (node (lf 28604965) (lf 32253730846) (lf 28604965) (lf 28604965)) (node (lf 8317833031813260) (lf 22852686856) (lf 8317833031813260) (lf 8317833031813260)) (lf 32408721101)) (node (node (lf 44906123) (lf 221567) (lf 44906123) (lf 44906123)) (node (lf 32930883237) (lf 26893914176) (lf 32930883237) (lf 32930883237)) (node (lf 109141) (lf 22855832596) (lf 109141) (lf 109141)) (lf 64875251)) (node (node (lf 40708755) (lf 28505337940) (lf 40708755) (lf 40708755)) (node (lf 17062723127) (lf 7260508821941278) (lf 17062723127) (lf 17062723127)) (node (lf 128733) (lf 23935345706) (lf 128733) (lf 128733)) (lf 34560407285)) (node (node (lf 22051) (lf 52465688) (lf 22051) (lf 22051)) (node (lf 52792967) (lf 7473269960645704) (lf 52792967) (lf 52792967)) (node (lf 60132005) (lf 67230830) (lf 60132005) (lf 60132005)) (lf 199957))) (node (node (node (lf 51714693) (lf 217441) (lf 51714693) (lf 51714693)) (node (lf 10633245832530958) (lf 33866971176) (lf 10633245832530958) (lf 10633245832530958)) (node (lf 8389164252632262) (lf 8316586795498504) (lf 8389164252632262) (lf 8389164252632262)) (lf 15195741743)) (node (node (lf 10615529999) (lf 45696558) (lf 10615529999) (lf 10615529999)) (node (lf 10915271640894486) (lf 27702369356) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 61017) (lf 17617726241812) (lf 61017) (lf 61017)) (lf 34021435061)) (node (node (lf 28493292676) (lf 37778448) (lf 28493292676) (lf 28493292676)) (node (lf 25954184863) (lf 7259960408300584) (lf 25954184863) (lf 25954184863)) (node (lf 24422989) (lf 17617463572522) (lf 24422989) (lf 24422989)) (lf 9024618900871356)) (node (node (lf 7394316839) (lf 22563803160) (lf 7394316839) (lf 7394316839)) (node (lf 5912387943877872648) (lf 55384076) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 119401) (lf 7331843665856572) (lf 119401) (lf 119401)) (lf 212269))) (node (node (node (lf 52252295) (lf 209263) (lf 52252295) (lf 52252295)) (node (lf 7933291059) (lf 47215668) (lf 7933291059) (lf 7933291059)) (node (lf 13040392777) (lf 27954028556) (lf 13040392777) (lf 13040392777)) (lf 34288279215)) (node (node (lf 27824823947) (lf 55674452) (lf 27824823947) (lf 27824823947)) (node (lf 50423976) (lf 33878505556) (lf 50423976) (lf 50423976)) (node (lf 114327) (lf 31181557796) (lf 114327) (lf 114327)) (lf 31780407)) (node (node (lf 6564361) (lf 8947707548285968) (lf 6564361) (lf 6564361)) (node (lf 50691773) (lf 8949360842271790) (lf 50691773) (lf 50691773)) (node (lf 118501) (lf 31185227826) (lf 118501) (lf 118501)) (lf 34560925375)) (node (node (lf 86569) (lf 34124362776) (lf 86569) (lf 86569)) (node (lf 54368971) (lf 58545194) (lf 54368971) (lf 54368971)) (node (lf 16524007557320) (lf 17623375990852) (lf 16524007557320) (lf 16524007557320)) (lf 212283))) (node (node (node (lf 27022140041) (lf 221561) (lf 27022140041) (lf 27022140041)) (node (lf 15719492147) (lf 28501911606) (lf 15719492147) (lf 15719492147)) (node (lf 32401366673) (lf 22048950286) (lf 32401366673) (lf 32401366673)) (lf 34557255405)) (node (node (lf 10876099081) (lf 16518888349726) (lf 10876099081) (lf 10876099081)) (node (lf 16794286645) (lf 11566103679006) (lf 16794286645) (lf 16794286645)) (node (lf 56994505) (lf 22860551206) (lf 56994505) (lf 56994505)) (lf 32831083)) (node (node (lf 15281266963598) (lf 13763247902736) (lf 15281266963598) (lf 15281266963598)) (node (lf 30791799493) (lf 8880504731375668) (lf 30791799493) (lf 30791799493)) (node (lf 28627557) (lf 27968708676) (lf 28627557) (lf 28627557)) (lf 34560139456)) (node (node (lf 87595) (lf 31506456) (lf 87595) (lf 87595)) (node (lf 31864494795) (lf 13081955302460) (lf 31864494795) (lf 31864494795)) (lf 62772907) (lf 204101))))) (node (node (node (node (node (lf 69253) (lf 213321) (lf 69253) (lf 69253)) (node (lf 31452649122) (lf 22590017566) (lf 31452649122) (lf 31452649122)) (node (lf 31864494789) (lf 34411161156) (lf 31864494789) (lf 31864494789)) (lf 15195231821)) (node (node (lf 13766481744516) (lf 213919) (lf 13766481744516) (lf 13766481744516)) (node (lf 15719492133) (lf 34139077686) (lf 15719492133) (lf 15719492133)) (node (lf 16520780028104) (lf 27954552846) (lf 16520780028104) (lf 16520780028104)) (lf 34557254377)) (node (node (lf 28089589385) (lf 12531121548340) (lf 28089589385) (lf 28089589385)) (node (lf 33873296052) (lf 6767377853209630) (lf 33873296052) (lf 33873296052)) (node (lf 63069) (lf 23934297126) (lf 63069) (lf 63069)) (lf 66451187)) (node (node (lf 25443865) (lf 8458287431325712) (lf 25443865) (lf 25443865)) (node (lf 8036632798268098) (lf 25795002426) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722629) (lf 31729965136) (lf 30722629) (lf 30722629)) (lf 207763))) (node (node (node (lf 3412485) (lf 218453) (lf 3412485) (lf 3412485)) (node (lf 89647) (lf 24203257896) (lf 89647) (lf 89647)) (node (lf 10892381711) (lf 26342361096) (lf 10892381711) (lf 10892381711)) (lf 34019330765)) (node (node (lf 20193805) (lf 16518884679696) (lf 20193805) (lf 20193805)) (node (lf 64318117) (lf 32262643776) (lf 64318117) (lf 64318117)) (node (lf 6128982939130169364) (lf 26345506836) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 8813030826419378)) (node (node (lf 76309) (lf 11564209942544) (lf 76309) (lf 76309)) (node (lf 8471211551) (lf 17475986551838) (lf 8471211551) (lf 8471211551)) (node (lf 108235) (lf 31183130666) (lf 108235) (lf 108235)) (lf 34560404205)) (node (node (lf 91811) (lf 62971928) (lf 91811) (lf 91811)) (node (lf 10890808901) (lf 14183617829964) (lf 10890808901) (lf 10890808901)) (node (lf 6453313995429153830) (lf 17617465669682) (lf 6453313995429153830) (lf 6453313995429153830)) (lf 220441))) (node (node (node (lf 3936775) (lf 202083) (lf 3936775) (lf 3936775)) (node (lf 25681548943) (lf 25815449646) (lf 25681548943) (lf 25681548943)) (node (lf 107089) (lf 17612086978572) (lf 107089) (lf 107089)) (lf 34288819947)) (node (node (lf 4866635143709728262) (lf 51211318) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 64847543) (lf 33876408396) (lf 64847543) (lf 64847543)) (node (lf 6165082517612825622) (lf 22323153956) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 32943483573)) (node (node (lf 8139287) (lf 28491950096) (lf 8139287) (lf 8139287)) (node (lf 25683648159) (lf 8949360036965416) (lf 25683648159) (lf 25683648159)) (node (lf 66435789) (lf 17618537318442) (lf 66435789) (lf 66435789)) (lf 130687)) (node (node (lf 24607806119) (lf 12392873352216) (lf 24607806119) (lf 24607806119)) (node (lf 31325522569) (lf 15346493835284) (lf 31325522569) (lf 31325522569)) (node (lf 16270021161) (lf 8388199470112828) (lf 16270021161) (lf 16270021161)) (lf 207155))) (node (node (node (lf 9808650761) (lf 219505) (lf 9808650761) (lf 9808650761)) (node (lf 32662973107) (lf 28501387316) (lf 32662973107) (lf 32662973107)) (node (lf 15187876369) (lf 67180556) (lf 15187876369) (lf 15187876369)) (lf 8953355323415726)) (node (node (lf 7258857692533894) (lf 62998128) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5660817894048293930) (lf 66649184) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 111193) (lf 6626916047021092) (lf 111193) (lf 111193)) (lf 66973367)) (node (node (lf 41760403) (lf 8948807059921936) (lf 41760403) (lf 41760403)) (node (lf 36419) (lf 13217518616622) (lf 36419) (lf 36419)) (node (lf 120551) (lf 27966611516) (lf 120551) (lf 120551)) (lf 9024755801373886)) (node (node (lf 44388005) (lf 17343110479896) (lf 44388005) (lf 44388005)) (node (lf 8247326714725514) (lf 55409726) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 17624997095532) (lf 120427) (lf 120427)) (lf 209815)))) (node (node (node (node (lf 99973) (lf 212301) (lf 99973) (lf 99973)) (node (lf 16012837) (lf 41448478) (lf 16012837) (lf 16012837)) (node (lf 31864494733) (lf 17611012184072) (lf 31864494733) (lf 31864494733)) (lf 16806894157)) (node (node (lf 37558923) (lf 221565) (lf 37558923) (lf 37558923)) (node (lf 10844766129637396) (lf 54041658) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 16520779501712) (lf 8177087061991438) (lf 16520779501712) (lf 16520779501712)) (lf 17624595028200)) (node (node (lf 14313150027912) (lf 26886311994) (lf 14313150027912) (lf 14313150027912)) (node (lf 97855) (lf 7190002638284830) (lf 97855) (lf 97855)) (node (lf 42523) (lf 31718955046) (lf 42523) (lf 42523)) (lf 129661)) (node (node (lf 17052177) (lf 41434136) (lf 17052177) (lf 17052177)) (node (lf 101959) (lf 13769690353728) (lf 101959) (lf 101959)) (node (lf 61196997) (lf 32004693096) (lf 61196997) (lf 61196997)) (lf 198921))) (node (node (node (lf 18098693) (lf 214359) (lf 18098693) (lf 18098693)) (node (lf 8468059663) (lf 26887622696) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732878) (lf 67178504) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 17349582640332)) (node (node (lf 27552717445) (lf 83480) (lf 27552717445) (lf 27552717445)) (node (lf 32932981397) (lf 27432884296) (lf 32932981397) (lf 32932981397)) (node (lf 8600134121530564) (lf 67184660) (lf 8600134121530564) (lf 8600134121530564)) (lf 16808995429)) (node (node (lf 11422411269) (lf 19358822416) (lf 11422411269) (lf 11422411269)) (node (lf 17062196767) (lf 14040011151390) (lf 17062196767) (lf 17062196767)) (node (lf 104091) (lf 67195946) (lf 104091) (lf 104091)) (lf 34560400061)) (node (node (lf 30783394469) (lf 11566088993816) (lf 30783394469) (lf 30783394469)) (node (lf 14112034313) (lf 17344721109068) (lf 14112034313) (lf 14112034313)) (node (lf 61197991) (lf 17624981891122) (lf 61197991) (lf 61197991)) (lf 203041))) (node (node (node (lf 37556871) (lf 201065) (lf 37556871) (lf 37556871)) (node (lf 32123997839) (lf 28499814446) (lf 32123997839) (lf 32123997839)) (node (lf 10892384785) (lf 22853735436) (lf 10892384785) (lf 10892384785)) (lf 32409243343)) (node (node (lf 21378702983) (lf 50415168) (lf 21378702983) (lf 21378702983)) (node (lf 50687669) (lf 32266313806) (lf 50687669) (lf 50687669)) (node (lf 126681) (lf 6696735035905060) (lf 126681) (lf 126681)) (lf 16868812368052)) (node (node (lf 14429703) (lf 33860679696) (lf 14429703) (lf 14429703)) (node (lf 13219822918814) (lf 8950047231737896) (lf 13219822918814) (lf 13219822918814)) (node (lf 65119) (lf 8319477576945706) (lf 65119) (lf 65119)) (lf 13449173378055230)) (node (node (lf 24607805063) (lf 24174422040) (lf 24607805063) (lf 24607805063)) (node (lf 8177645701663940) (lf 55396388) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32407670473) (lf 17623373893692) (lf 32407670473) (lf 32407670473)) (lf 220469))) (node (node (node (lf 4758337233298133508) (lf 203659) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 16654588274338) (lf 33870116916) (lf 16654588274338) (lf 16654588274338)) (node (lf 15192072721) (lf 8175712404011020) (lf 15192072721) (lf 15192072721)) (lf 15195757137)) (node (node (lf 2285640201) (lf 99960) (lf 2285640201) (lf 2285640201)) (node (lf 8740173365) (lf 66123896) (lf 8740173365) (lf 8740173365)) (node (lf 23374361) (lf 6697971986495524) (lf 23374361) (lf 23374361)) (lf 25854794590312)) (node (node (lf 16530959) (lf 8949356815739920) (lf 16530959) (lf 16530959)) (node (lf 100933) (lf 17478134054958) (lf 100933) (lf 100933)) (node (lf 124651) (lf 32798468156) (lf 124651) (lf 124651)) (lf 34560926401)) (node (node (lf 61166247) (lf 17481623703576) (lf 61166247) (lf 61166247)) (node (lf 14649952781) (lf 61974124) (lf 14649952781) (lf 14649952781)) (lf 6525512327493358634) (lf 217409)))) (node (node (node (node (lf 99975) (lf 216399) (lf 99975) (lf 99975)) (node (lf 28604971) (lf 27690310686) (lf 28604971) (lf 28604971)) (node (lf 31867640461) (lf 6907425195051016) (lf 31867640461) (lf 31867640461)) (lf 32823885)) (node (node (lf 40705675) (lf 215423) (lf 40705675) (lf 40705675)) (node (lf 64318131) (lf 61498) (lf 64318131) (lf 64318131)) (node (lf 108227) (lf 8596276678510612) (lf 108227) (lf 108227)) (lf 17624594501840)) (node (node (lf 13380115) (lf 28505319482) (lf 13380115) (lf 13380115)) (node (lf 17062723131) (lf 12528166399006) (lf 17062723131) (lf 17062723131)) (node (lf 114397) (lf 17617730960422) (lf 114397) (lf 114397)) (lf 13378667733366844)) (node (node (lf 19799807111184) (lf 47737880) (lf 19799807111184) (lf 19799807111184)) (node (lf 5876288089845695494) (lf 7262026287585352) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62245541) (lf 32811051116) (lf 62245541) (lf 62245541)) (lf 199949))) (node (node (node (lf 51712645) (lf 211297) (lf 51712645) (lf 51712645)) (node (lf 14910508559) (lf 44089384) (lf 14910508559) (lf 14910508559)) (node (lf 32132931215) (lf 7331286930716680) (lf 32132931215) (lf 32132931215)) (lf 15195756111)) (node (node (lf 27417449604) (lf 51199006) (lf 27417449604) (lf 27417449604)) (node (lf 8470160935) (lf 32264740936) (lf 8470160935) (lf 8470160935)) (node (lf 8600133718083732) (lf 17616115622932) (lf 8600133718083732) (lf 8600133718083732)) (lf 16807930421)) (node (node (lf 28635900563) (lf 23391656976) (lf 28635900563) (lf 28635900563)) (node (lf 17062190623) (lf 17475986571294) (lf 17062190623) (lf 17062190623)) (node (lf 25475669) (lf 6697972791801898) (lf 25475669) (lf 25475669)) (lf 34021423805)) (node (node (lf 8034428933981316) (lf 17475986537496) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 14114132489) (lf 28485664852) (lf 14114132489) (lf 14114132489)) (node (lf 64868007) (lf 8316593774820412) (lf 64868007) (lf 64868007)) (lf 197927))) (node (node (node (lf 43851399) (lf 203117) (lf 43851399) (lf 43851399)) (node (lf 16380782793870) (lf 33868544046) (lf 16380782793870) (lf 16380782793870)) (node (lf 15192072783) (lf 25269663756) (lf 15192072783) (lf 15192072783)) (lf 32409231023)) (node (node (lf 27824824975) (lf 53577292) (lf 27824824975) (lf 27824824975)) (node (lf 50425012) (lf 55623764) (lf 50425012) (lf 50425012)) (node (lf 108183) (lf 25544391716) (lf 108183) (lf 108183)) (lf 31780467)) (node (node (lf 48053911) (lf 6414432739015696) (lf 48053911) (lf 48053911)) (node (lf 98881) (lf 7190142224722990) (lf 98881) (lf 98881)) (node (lf 114335) (lf 25279625266) (lf 114335) (lf 114335)) (lf 34560931519)) (node (node (lf 8104385361822854) (lf 17479207775256) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8177645701663880) (lf 16795915315236) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32407669417) (lf 8177093504442430) (lf 32407669417) (lf 32407669417)) (lf 219447))) (node (node (node (lf 22720877189) (lf 215971) (lf 22720877189) (lf 22720877189)) (node (lf 92725) (lf 26891292726) (lf 92725) (lf 92725)) (node (lf 28105874065) (lf 17623361310732) (lf 28105874065) (lf 28105874065)) (lf 25303962931280)) (node (node (lf 10876100105) (lf 14044987168798) (lf 10876100105) (lf 10876100105)) (node (lf 16793237045) (lf 6344753068134430) (lf 16793237045) (lf 16793237045)) (node (lf 31765065) (lf 17618535745572) (lf 31765065) (lf 31765065)) (lf 25854794059864)) (node (node (lf 25677344399) (lf 8457462797598736) (lf 25677344399) (lf 25677344399)) (node (lf 5840189336935760900) (lf 24184386612) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124579) (lf 31993683006) (lf 124579) (lf 124579)) (lf 34560669888)) (node (node (lf 31317117577) (lf 28479367192) (lf 31317117577) (lf 31317117577)) (node (lf 5984586550283113484) (lf 64077428) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 62248619) (lf 198981)))) (node (node (node (node (lf 83603) (lf 211285) (lf 83603) (lf 83603)) (node (lf 28592653) (lf 41480222) (lf 28592653) (lf 28592653)) (node (lf 8318658068976780) (lf 6626362533106696) (lf 8318658068976780) (lf 8318658068976780)) (lf 34019333837)) (node (node (lf 53302923) (lf 42803216) (lf 53302923) (lf 53302923)) (node (lf 49638053) (lf 27430787136) (lf 49638053) (lf 49638053)) (node (lf 15725791765) (lf 6274520420209684) (lf 15725791765) (lf 15725791765)) (lf 65923827)) (node (node (lf 47000211) (lf 17345813477460) (lf 47000211) (lf 47000211)) (node (lf 8740691487) (lf 12528176360478) (lf 8740691487) (lf 8740691487)) (node (lf 113307) (lf 25277528106) (lf 113307) (lf 113307)) (lf 34560407277)) (node (node (lf 26147) (lf 53516312) (lf 26147) (lf 26147)) (node (lf 60661447) (lf 14183080959048) (lf 60661447) (lf 60661447)) (node (lf 29151847) (lf 67233908) (lf 29151847) (lf 29151847)) (lf 206101))) (node (node (node (lf 43330181) (lf 218465) (lf 43330181) (lf 43330181)) (node (lf 10633247847109646) (lf 34135407656) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 7825252091006094) (lf 8316999112361992) (lf 7825252091006094) (lf 7825252091006094)) (lf 17074802223)) (node (node (lf 6316367371) (lf 51207214) (lf 6316367371) (lf 6316367371)) (node (lf 10915272581729302) (lf 28507678796) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 45591) (lf 17623363407892) (lf 45591) (lf 45591)) (lf 32947153589)) (node (node (lf 28501420690) (lf 25807585296) (lf 28501420690) (lf 28501420690)) (node (lf 34276212407) (lf 11979762719784) (lf 34276212407) (lf 34276212407)) (node (lf 32815701) (lf 7331428933073962) (lf 32815701) (lf 32815701)) (lf 9024618900863164)) (node (node (lf 7394315783) (lf 14041341775896) (lf 7394315783) (lf 7394315783)) (node (lf 5912387943877871624) (lf 58529804) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16270021223) (lf 8176268602279996) (lf 16270021223) (lf 16270021223)) (lf 216365))) (node (node (node (lf 6977933276680327) (lf 211313) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7933290003) (lf 25817022516) (lf 7933290003) (lf 7933290003)) (node (lf 15187876425) (lf 31175266316) (lf 15187876425) (lf 15187876425)) (lf 8953355324476622)) (node (node (lf 27829018251) (lf 49187) (lf 27829018251) (lf 27829018251)) (node (lf 8471737907) (lf 34146942036) (lf 8471737907) (lf 8471737907)) (node (lf 126663) (lf 31718430756) (lf 126663) (lf 126663)) (lf 33353271)) (node (node (lf 9857674860046344) (lf 11564224630800) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 67470015) (lf 13217510224942) (lf 67470015) (lf 67470015)) (node (lf 120549) (lf 31722100786) (lf 120549) (lf 120549)) (lf 34291441343)) (node (node (lf 5513169417) (lf 13769684058136) (lf 5513169417) (lf 5513169417)) (node (lf 61709003) (lf 15349989276714) (lf 61709003) (lf 61709003)) (node (lf 16524007557288) (lf 17624986609732) (lf 16524007557288) (lf 16524007557288)) (lf 215355))) (node (node (node (lf 11564235426948) (lf 199555) (lf 11564235426948) (lf 11564235426948)) (node (lf 7126927893) (lf 47759414) (lf 7126927893) (lf 7126927893)) (node (lf 32401365705) (lf 6626088460504078) (lf 32401365705) (lf 32401365705)) (lf 32409246417)) (node (node (lf 21242381) (lf 26213937182) (lf 21242381) (lf 21242381)) (node (lf 32801341) (lf 8948396622106654) (lf 32801341) (lf 32801341)) (node (lf 56993992) (lf 6626366559638566) (lf 56993992) (lf 56993992)) (lf 32831035)) (node (node (lf 15281266961550) (lf 8458012553416720) (lf 15281266961550) (lf 15281266961550)) (node (lf 28641168005) (lf 24452822070) (lf 28641168005) (lf 28641168005)) (node (lf 30724709) (lf 31189946436) (lf 30724709) (lf 30724709)) (lf 197891)) (node (node (lf 15490603) (lf 33855422488) (lf 15490603) (lf 15490603)) (node (lf 31863445189) (lf 15349993995324) (lf 31863445189) (lf 31863445189)) (lf 65918635) (lf 209221))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3838af579ec8ee20c5e772e38db237a5e7328f8a623a1501343b901179bcc4230d8af579ace0a1a69e2d799c5421825e6335e8d8674f5e5f37a90e2448d1262a791223a55d0b3808a9e1948dbe3a54fbb7428fb9796caaa3298ec23b289be373869e06c9d89758caae1cc88f67585e5736e8de973acaae1a59ce9794caae32981ae3b089be7625e4f1ed88962798a962e586e21c8877221690264025e4b0578045251c9222515e471ed87ed1dec7221de5e4333c90ea43b90c13c2c00a41a8f0978fcdea31c9e2b78a90f1413d0824135027449902578ec0620585e372a78db278d441b0d28419784c6667845e3731d8cee3a79d2642f5e2f2aa9e2d78cc97e25e857d756c92a7565cf324a9cf178bced632a8ec978accee431d0ca4315e272a38c4a39d5e232998e767618c4a1f35e1f2a38e75786cb8e37a495f1be895d785ca8e3a04f8b3fa8f89784c37a15f5c1323c9c11783d1323e1d0ca3e15df7378910b77d9109778dde2378426f09c826e0115e0b2e28779781ca8a3a15e031ee8a6577fccaa3be5dfb35d8af577dd10e4395df337f8d6677bc5ee38b5deb3739daf2aa8eda76b5de72488d622525d3328f8a2e74c5de370890e5743cdb27435ddf0b19ddb15d9dd71748fa6774d10e3ee5dcf37d9d19772c0620594fa34498fa1771ccb276e5dc374990e176fc722415d126415898d76ecdc23728af53f9cfea3f95db744c902f432902d76ccc4a241883d76bce0a3b15dab3628a8a39f5da73598de1768cdba6fc5d9f27b9d9b2e28de974eca9e19b9d39765c9e22348ab1764c1ae7055d8f3838e7d762c8fa2215d8730d8e1239d5d832c8836575fc5763ead0ee3ea4f4743b8f4573fdcfe4485d7b2aa868a3b18a620bd5d773868e162bd5d7301c827675bc03205b5d6b24c8e163535d671199ad9758c1ae21f496724a8a862595d5f24a8965756c6f22575d5723b87ba20d5d532c58c55753c92a257507f420907d752c23e136410f2aa869a32a8ecd042c10a003810d751ccb232d8af5750cdfe1798e2d74fcc8e3268af574ecc763a65d372ab867a74cc2ae0bd5d2f0b481920bc4fb33fa8fb174ad06e749d1264485d232a38c4a3a05d1f2a78dbe18e8e95746ca9e36f866a3a55d174439109411d04638b90ee444504312e8519403d042443900d744d0ee4115d0f2a78df673e8e964429d0b4439129741cb523b05c1b70691093d6d0823d65d0341f908243d5cff4498fd173ecdf638b5cf70b482f573cca861bc89613dbc1261228ccd2dcc0d63db90fe3c74b6f2dc8b6e2725cef2fe8cc173acdce3b15c8f0d18b7272344e72b78ae609184e5735c34a7355ce701c816d3d2d0823d25ce30498161737c0726f78161736cb1a2ef48770d28875735cbee21d5cd339a8b26318417304e8a6505ac16a0048171211cb6a2fe88460ed5ccf2cc8d95732c2ea1a75cc72999bde200816d730cb163169cbf2b38bbd72ec16e72dc80620b8a6572cc7361eb5caf505932a0c394d172ac23e729c07209d5ca32d58af5727c73a0115c9b0d384e5725c9fa2725c932c58bbd723c0ba0ec5c8b2f88c553cbd1023cb4eff3bf8009721c48602b84122b383b53c0cf020025c832cb8c5571fc6ae16b50df2ff8a6542bd0de42b50db0d090d91c6c6d220a871971ec34201f85560dc50db14f83713d3c8221ff8a653c6c53e71d4e8b3c68f4d099cd720998f0e4364e7b39e8a3a3a250d71b4871942cc0ba2724ffb1b286ee35c8ffa42c90d571dc34201d836171cc0ae0eb5c6f2cd83421538365319c3423195c6b43f8f6d21dc12610540b31b580b221d8b661d15c672f98bea2995c631b480862ce8711717ceba3bd4f3f1b480862ce87153c3cf0e3cf4847008841120ec84628d8839716c7c220f5c570d080862ce83696f4c0760585313300813e105508f35084e53c1cf064238ab5319c4da13780162b08371317cc5e2af8c654c3c33a02684560e14f534498f514bfcb526ff52f72c78bb94bccb2a39d48cf233930e4bc88be2249311233c8ce4bc92fe22692f5233c8ce5cd889e5d048cf23388b65cb530f23688c222a97514c2dbd26f252f34c2930e22992f1714c0922d183856f4dbce3369bd1713caf63278c59712c996264812e04d8a65711c132106cbee1065c4343a90ee3f65c3f43c901743290152f2cd1a2f1cbca2ae8bc5704caa67045c3b1229c372fe8cc570cdc2a32f5c2f70183021ecc2d201147a71ec899a1e95c2b2fd8bf22995c2741c9c234439041707c2d20505c1b443907140cc7b61f94f173c59031705caa61cc87ba239887d704c7322215c0f1ee8831333cbfa1064ccb3338ace3325c0b37386a940ec13a1054c8b3fc910240e4bdb2cf8bda3225c070a882ce0c05c0312783b56ffcb1a2ee5bfb30f8c4e2bd5bf717895256fcc4ba15d5bef0a4825a0af5beb1b288d223186e56f9c9f63785b973388cde6e54973248897228089496f8c2f60b382756f7c12204a8a656f6cae62af807e0dc5bd708f84e1) (ReplayFast.packedGroup 6 0x43e600b4138f99801c652768600317b90417ffc9a20bd5ffb6f99ff77709d097fcdd267425fef77d9df175fdd0a194829212e8dbe75f5feb36e9d0a19484ba75fdd7e44b5fe71cc88f21eb5fe33618e797f7ccaa3b35fdb32a8ec9448d12241b428b2a38c4a20c427f0a2801609f5fd77d0885d7f4cd62378502327590217f3cc763a75fcb04c804541ac13241a5fc72c58e797f0c1ca2225fbf2fe848a1045fbb2fb9c817edce021968e957ecc1261045faf32b9fab23a88817e9c6da2995fa303087a57e7c7523795f9b1b788357e5cca621e5def35b9ded7c1c65a7c15f9304c84117e3c0760dc4f1336c8de12eccba62ec8af5002cf120025def37f9ded7e2cffe3da5f876c1893e6575f832ca87117dfcdba3795f7b05d82f17ddc7462725f733769f6f40090f5447cad23654fc73f1911d7dac3f23474d3f34f8d957d9c11e0585f631cc88797d7cb8e37b5d2f3109d2d7d6cc4a2418d2d7d5ca5e20f5f531c89101794ca6e27488ba1b89e5106dc1b607080453a8c0ae3a85f4f2e59e557d2c1ae0895c0f23a9c0d132cdbe1325f472ce90d57d0d02e41e5f3f2f88c597cec6de3549d4d7cdc6960bd5f3377889497cbc2920af5f2b01e87117a6de9a3895db72159db63a45f2704781657c8c9c60bd5edf23c9edd7c7ca7e0968d6e2525f1b29688417c5cc0a3475f1337386963b45eff36c9efd040c1027c3c02609d5f0b79f8a657c1cc763a65f032628de17bfcc723a45efb01c81617bddbfa1ef8831133cdc61338d4d324ca223a440f703d86fe1e847c71f18c9221e5e9f36c8df6401900244b911243d9e9d7bccdf67bbcdb23a45d1b7469dc26f95eeb00c8275403d00e250424b0a982493d8cefe3d85ee73809ee336c8e9521cdc2a21c87cd7b7c73221f5edb1c888597b5d05a4275ed32c98c557b3c6de2505ecb03e8bb608a82261e9807a7b1c11e05b5e9f3a48dda3898c6a2de8c0a3485c2770989417a5ce4a299504b0be89c62988ed1408c6e225187e240890497a2cfa27685e5b2179db63a65e532519c2241c8ab1784ca7a1b89e962514f173c590cd762c7227825d3b0a88045721cdb2132cdf63a5424b1328249714cb321c44da71ee8879366cda62b08d99417c2a20924f0b3c2905d713cdce3b15c2f049816d700cbfa1055bef3589be56f8c0862ce8371449ce0a3b0510f7a78ec1440c7b621550ff1ee887d43bcc761998e9d1fec7fa29950eb37d9d39432c06601b896102ac0aa272501b1f88856409901942ecbe271350ab29d9e89429de527964ffb2c38ff9425caae70b50932ab9be1422cdbe78450872779bed420caa6762506b0d29c85211c34a2114feb0f19c513a8c34670044c70cf84c50e1c3360e146e71b286e51bac6ca1ba46ef1b286ed253c922253485b2a68859252c922252494324889412acca962ac4e972a78e950b8caa20b84e9b2a78e993a4ca9e3a448672a78ea1218ca9a219485f2a68861215ca9a21543572a6885d0ccc3320d54fc73fa8fc53e7cfea3e750034209001416d1024164f034408f013fcd1023fc4f3b4408f392d3d0ca2d3502343290213dfd0ca3df500743b900508cd0ee08c501f43b90e93e5d0ee3e54bdf4438bdd3f3d10e4074f7b4438f793edd1263ed4f834498f813c4cfce3c450673f390b9418cfce4294fff3f38ffd3ccd06a3cc4f2741a8f252add0fe2ad472f43f872d3bfd0fe3bf4fcb43f8fc92f7d0aa2f74b4f4258b4d2add0862ad505f4248ab5416d08a2ad498f418898d401d05e2635003419898d3cdd05a263472f400872d3c4d0061cb42333cd8231002cf12002438b2d183360e25d972a59d957b0c0327265d5b27e8a867564e9f2a78e9d6f9cdba6f9495f2a2895d741caaa7415e2f3829e2d73dcaae73d5d4b0d39d4971cc34671c4f6f0d28f6d711c34a711508f0d3908d70ecb6a70e4ccf0d28ccd0dcc3420dc436f0d0836d1c3c6d21c347171b48715353c932353503b0d29039092c93609243670d083650dac3420da43630d083610ecc3460ec43b70d183b5102c34a10243af0d183ad0eac3460ea43a70d183a525bc92a25b496324a896125ac92a25a47cf1b687cd1c4c6d21c4487f2a9887d1d1c6d61d1440f0d2840d105c34a10544130d28411220caa6220487b2a98879221caa6221488b2a988893b4caaa3b44ec32aa8ec13b2caaa3b244eb0d384e9138c34e13844db0d384d9137c34e1375bd70d39bd50bfcaae0bf42f32ab82f10bdcaae0bd4ec72aa8ec53b3caaa3b35deb19f9de975acdc275a53130d29311701caae70143032ab83017afc73223d87ad7aec7b61f842fb2ab82f97adddc23785eb301880fd7abc9021e85eab2b48bbd7a9ca7637d8db27a25ea30a4857d257c92a360895d741cdca7415e9f3608d7674f5d2f30d9db95facaae74b50af24f97e93fdd0ae3fd5e9b41391197a5d00e1dc5e93064819e0115e8b2799e897a3cdba3785e8b77d8e2d710dc421ad5e872348ced760c3427605e8373f86b579fce12)) (q (ReplayFast.packedGroup 6 0x25c907241d9c22745901e2a88d626fb8de2250894a37b920a48396e636b8db636c82565ba8ede2d086e21d896e26f089060c892d12d0cb022e6909a4278ab63fc8dfa1b98c123894aa3090800a16a94dd25cc24200285aa25c94dd280c0fa089497300285aa25c94d5262c0fa7d24973358894e27a8a6e16a800a16989722509c224399be652d497335885aa0908d9a8058a02804998a2628971280cd6225389ea29b8ab216a8242366800a0ee82560ad82ba25c9bca6208b021d883da0f99a3667d8b460cc8b9a4188f6925ccd62253832227a8a6e2ac89222a5800a16a8ede1b7888e538927205f9e9e1d394c1253c5aa0029329090c00a16a82424ca48673809121090c00a16a8242534475f29688311d4c9a227087a9090c5aa00294da16a824200294cd090c00a16a85a652d829227a800a16a824253883221d447571d081a621f475336e8a6e2488a9600285aa49c94ba1949d0a380912e448901e3ea90062238dea15f8b7a1d6837653080fa1e9822a0fd8b3a01e8371090c2423828eda76b8eca271825f52e830e0c8941649c9cf68238cce81a9481090c68a025c30e505400b025875609782423a285a60028d6a29b825a2529d1244487525429df2539475329b894a70890e66f9400b025875609782423a2800a1698d6a29b825a2529c22439894e6f9a03236a9dae543425f09087560258e8a169875e1d48eda4cc825e4cb475329b87511d7c00a1d580963a2875e4cc85a64cb84ba16a825e76b8dc21379ac11d7c2421d58a6e0258e8a16987534cc932e1d79355094c316492400b18782421d5809635a8e8a169886600282524cc825f8078d6a37890e27499d0a4d6425380793ae4e88e027ad400b16982420258e8a1d5886629b8a961a2868600241832b78d9d05fc0fa817400b35a89224cc931e45691624cb932681ca0aa0a68dba3e98fae3e88182061817e7089002438894a2509f7e09782521d48b4200248671878a6e35a825a0c3894a40f8fa2219868a825941a768941d219cd6a096894e219950d253cdb280c486735a825a36ea0311d5c09609085a61d594fa4d182920c394321a295227fa95bd1d5c5a6025875609085aa53e93460c383220a494324a3872e21995be76b89c654884da73da08e12e840a699949d219dfea548475709095ba0258e8a16987551d7cdba7fb475729d94fa36e9fee548409756d824280585aa16983ba82793521d795de541952e0c3943e12e8a6e2748a960c8929a025872e1369966192865252a95e282389c676b472f0b382a20bd409712e8292476892218786821a294aa5788dbe38085763e98fae3ea9c223d2900244b8946421886602580521d580d631f8c821cb8f1d1d7d352169950682782422748d6e7c790523e7a00254b451b36f8575090d5c656b85a63a2934a090825a35a952653f94368258dba2a8a07282a83061d78fa605d929255a9c2203e87920898902560424316994fe549934a0968d6a80585aa0908d9a65642434d28dba0968e8a80585aa169851a0908d6a29a9f31146c4ba0a48dba0968d6a24885da1ae8de61468b7a3e48f9a4108fa23d2904e280a0067cb8972253905676b80c255a86de1c7899e1ea4243090a0ad417c2ce417424313784da0908d4a3508e7e1af82ce0bd60af12e85ea6585dd70b185ee37f9dd582ac64e0a6a0720b18fae3d682e1802cde24428e35801d4fe573a0065495043252a00a41060a72e690a30358f264285ecb2429ec9828c2ce299609f56d825a4d45d3b0aa9d39826c1aa0be5dd712e864e775a0716f2dbca0ae83f262060970a4828e506609336e8db2543608f1a081aa0bf600f26789a275e5f6f7db8de9379cde68038519822ca3e28e868a7c8a0871a28ec576fca9a76f608332a8d1d81fcdfe3078e3181ec1ca0be60730a6a07181dcade31660731939da14adc3224ad606f29d9fed81ac64a6a1c3fe6a160673868ed1125c496102606330b8e31699c64a0ff9a65817cbb624287a57fbcd667fb605b359a05717b9ea5814e0528159a3e10d989d815c41e10898ad814d9aa624842a664604f10784266b5604b6b798ca10a9a59811c07e810cb360dc5f9f6ec9607581866e196962d581d60619796a96ecd3ee194866a582561b31d9bb14fbc6621928666593539f4e7830e5864e8b27993ed1d7c92225c903e4149c224158e8a43982be1d78de57dcc1b208953ab36f93a93d0ddc237a497324889722539f720af8f423a2905643e9f9d7dcc7561da9f715dbdd2a2ac53ef27689f64fb479329e89491e0c7921e089c9599cb5a2d589c94fdca6e252504317a90414fcd3f227a976d4c5d3f64c596657f1cb1a7f1603f1079a5d7e8dfa20af51234488ab180ecb2e0dc53b703e83f54b8d64a4ed83064b853170c1931580dc1ae0bc603329b9f3180bcd6680acdf67addeb63a5602741f8ab1808cde2740dd022ac601f36c8dba4eb5bd73509bd5806c012104601716a827d3eccfb244e60132768d6229f9f31803cf9e) (ReplayFast.packedGroup 6 0x7eccbfa7ec60c36b498be10d99b982fca8e3138e8182ec06604142df0b7941182dcb2e39e60b3004803209e60af27988c680860ab0f099a9827ccf6724609700e801e05b607369099ae1079ac5804d9ae6ba843a6b1600701a9a832cb836969cc3c266b45bf6a085c616f9a716a0db6a1709a814b8e0124b85fff2cd83657d2c00a16c56235888eda1b15daf02085b14bcc01a05850532fe88753e7ca8a36092f2753451f4148f9e1475a0b0ff9991588d6221819dea16c598b67284fe14099895bcc352672562358896f276b89aa3b68e0a3b29dea2aa800a2a29e2a68294e578ad3122fe9dc740e8a65682daf658ac5c669756272a2899e0d08de60dc8abe2b19dc5588dffe0209ffe7d296f276b86063b68e0a3b28c6a3728daa2719dea8018caa32e8cb26bd856e52e864e1719a0a57b962258a96262e388ae78a5a0b73d82fe1058ea26825e2b2799e2a37a5d037408de9801c3aa801605f687842666360335a983fe5bb601f2fe840d805d9ca0d49455804d27a0c5941d7ffdffe5bc84ba76b89c63b68e0a3b29dea4cc830e50782fe3a8a0076bd856e6895fff5bc84ba5495dc72a28e0a76e8d827718e757f9c3c66635f4b77a86067d296f17dfc30e4d45f4b541952e12e94d95bcddea1818eda5bc9ac17ccdcf60115f2f68e9abe10999a57b5c0320a15ab36ac84526835eb76f78fae0585dc726796ea7538b2a7715e9362a84226695dc700f804276e5d132cb836573cc0720a14ea32da8ea12d5cb5637553ab3a3a01e4ea408316a80824ca580f2a28c423608e753d2c9c20a882aa603887d020cf4a0c8808170dca722ac5bdb1a28df96f2ca722318ab16f0ca7222e8ab1603c1ba01156e701e9f2552dcd52756408316a808249c52ff34b886e3474db77b58b9936bc3460d083f5097c07e25b40f728f9ffe25a40836f085aa505980e00285aa169868a1cb825e26889c227182aa76b80f636d92fe744801e03b8dae37983f60ed9cf22ae8d3e75780827534de701f80862584db726889c227180f60aa980e1a2800a16a8a3a28f8a868228ed20be8ede06a81ae36d8de64608df9379cad62b88cc536dc5a673c80ee6f29bda1d4890d03dd80e1a2800a0fa8db628e8a3e8228ed20be86c23b78b5206a81ae70d8cc62af8ae62b88bba37e80f6082a05136dd80e1a29dae1cb800a16a92fe7448db62c6870a7534db7002801e36b868a76b85aa379808201c9d4e36d8d9634f81ae2b48ade8218ed23b78cc5379c68a76b9d5e2588de636586fe3b78ad22ee52ff2b2801a2bb82763659d5d097d80e1a294b63d2800a16a96e60fc825e4609d11097c68a0bf81ae0bd8a62097870601e86fe08a890e3b78d063b2425f1a282fe06b82f62988a3e823892a4bf807208a9dc62678dc27538b1a3658eda0978ec9771c68a0bd8a622aa9d7a3b487823b78b522ee9da32af8cc54bfc68a0bd8a6228f896e258899e27e9d7a3b48ede4bf56e7169980e1a2a08e0bd8a620bf819e73c81ae2978a3e00285aa4609d1203b9bca6f683f6082807e258899e27e9d7a76b8ede24396e62105d134618df973cc3b63728b6a3b45bcb00285a603b80861c1807a1bf83f608a83b62438c9a3b78ec952dc5aa16994b5603c5aa16994b616a94da0a48f4a27a800a16a8dba5389bca44b91364078faa41f8de237a8d522de94ba194857e0dd980e2ac8a7629c94de5319d5a5308b8a5358ee27d6580f2de85aa46191826f094163d2888e6f68dfa1af980e088822a06b80fa53288a2530580f2238b7a2a59cf203e94c2234875a1d888ba535900660394c620a8d2d73cc88e0fd822609081ae34b94ca22b94d56f6c0ee0fd807608a5bcb16a9d0a52e4f933a08f9239f457b0cd833e15e56fb3088c265be5bc33d285aa0c39329659c9fa7f94a172858855656c2fe29789c2222588335096f72c98d955badd4e5ba9d5d5bcc4de3528d463b156eb02082755b9cb2e3158c5e2b79bda2a1880e365896d5b8c3962dd561f2429c614ebcdf64e8cde27708e914b5cb6e0ed4917246909e24552d3701920e0c09096297874221f520f27082aa21f920b1f28045476c88622089c2443ca5e0c0509f27e9cf1426c9fa1eb50032b38bb936bc68206aa08e0be900236b50873b790431a286c5400c9a228f8faf01c807a2584dfb1cb8df93e6d83a0ae99393e4ce0a74b910d3dac3921284f4b16a94d137ede921ec4de7822a08676b89627578e161c28d9536dc21603b87b31cb82fe0be82aa1ec4daf1cba08e06a82aa0be82160b480ee0114c1376e8ecd2d0c19606880452a8c0ee0388045090c07680e400b00285aa09094d1262cdfe38b497304781d1090c5aa0028242536494f3b19dc63b24243090800a16a94de2a88a6e25c894e00285aa169898a41d901e6fb94b5262c94e0c8830e27a800a16a8ab2765888e23188ae26294ca5309c1650581ae49c498b58792d65bd898a5bc4aa300285aa533497300285aa533894e27a85aa0908d9a00285a60ee8a6e))) (q (q (ReplayFast.packedGroup 6 0x221612f17886b5848ca5e0bc61130c783264a453af36c93ad81fca8281f5f5f27d9f5d766c9e2766413728d8135784c9d678457375cb97355ccc8ae5cc50ef36f90ed6ecc2a20bc53f33a293f1581d6063a39bb1249c9f67954233249823128aca6e28a60e737d9d1d827cb5282760af1f2a111811c1268395f370ab9f357c7c9de7c748471228845351cd462b78ad23318d4a3b46027158a045257c9fa2575ff7380862e7b8520b22188821d092097a6dd96234907a4318cf177dcdca3709d7674f8ec9725c92a7255de33589de22505d2b22887222154873299813704d88716f1cdb277d9cf9406c7b64065a1b179a07d486c88a243521368692123589219686cd6a359923d252cd6e25250478099119252d046252580744a9d1638957ff3089bc5173cd6217357ef33088895f9ca623a057e336e8a7282b57db472830e45957d3344821260da0c9213c84e41557c3007803a058816e0a2c9061b486da0a257b323e97b15efc6d21b68a8e31288415ecc6da1b59f955e8d83661599ba0ef9a1938dc19a1f2887d28ac9d22ac45cf29f9e9a25245cb1738a2a1724e2b38a8a0e38d57833088ce9125c13212555fb74a9d0957dcee224653ef27d9ff679552bf5ee97e611997811acd7ca5e8841e5ee41cf07392be01541cf01593ee84b95f616797f61afa18e59097d207395fa12c86b15ddc02205853ef015859e590a18e0ee97765ec97da2d783b24fb800e00881655ecc3ba01880a603f5777590a18e0ee805626c89965dd806208480a60f883b22ae8ace2da81061e7882a3168c623b88d295ddc3ba5f68b5e0ec80ae0898d1272456435f297a210e97e14fbcb5e2c59c9220aa1591c6c07a2ca87194d7cca23258af54b8c80e7184feb17c92e11accaaa2ab935e84886b24fb86565c049b7003801207546b32aa8aae84893ee4d79641094c30e0944057015a1391a9c12610643370cd8fe918ac39202f44c70848161098c34a1058ae201140571ab8aae2aa84c61a997f63bb862a16286aa098805629189b226d8a2e1ac8e861339cd633e8d0e3128c4230d84aa2dda0960478af64dbc01a05b46b31ab8aaa5fd8eee0988e4e4db97c918acaaa1ab8ef65fd44c7131862a0ee80561ac97766019cd65ef841e5ea979701d9a815ddc42e10e97be5ea81261058076500cabe0da46b31ac84c54dbca4628b97e23a1843a84d44c709884c65ff462b1ab86294d8c1261024f8f2c88f0f01d8369098c262131caaa1318f0e0c686465004f0f2aa8aae4d8862e4db44c72aa8aae0c9830a592862e59b42635f486ae2aa8aae1a9858a168a1925fd854628b89961509d5e14f80561ab8a422aa8ef684795f65e897b25f88d1a0ef84265dd97ba018a10e049883205b405713b8aae865977e8628526152854e5f297965f097ee178805608b8d361318f8e3c3a16a09861971ab8aaa14f977e5e8843e5f8a1935fd8e5e3bb618f5dfa18b5e884365f261532c883ee3d9c06a0da43e30f8a1513c9c0d63c98f65861cace31661830c5954985fcb5e85b617b53e952219495bd85dd16645b830e47261732da83b185bcd0e724616b0c9a1670c29435858d54a0c393355f6d7a25dd83ca5f6615f2d783b1856c9b22658b5e34487a22f061571488599854cb5e853c0a60ec614b0c3934d851d43a4d3830e57061434d5a13f510830e572613b2ab9336508830e552613715397a184cc0ae0e9571719b971584bd7b25dd83be5e861232aa8aae4d7961684896b984ad4a25a7d3260c394115a4c0a60eb562f2d783ad57dd7a25f683c25ec55eb57a967e0c393711c4c06e1c4463750d832a49943130c4831a4a4462b5f495f61688aae18a864618e862e58b462b2aa8aae18d970218a964118dcaaa2ab862218d964d57dcaaa2ab96922aa8aae84a95f6197969d84acaaa2ab862a18b95fd849cb6a0eb41cf2a98aae04782060734b3f2cf8b99848c64e5b25f9f59d968219795e95a4d69257c86465a655fb2d48aa62aa8be233d8cbd4d7caaa2ab9f9d4afc5aa84752a72e690634188f75073c09e073524f49395fa4d783224a9524f4af830e0c5924d4afd3860c192bd847caae6cdd46e503830e4c85af32da9c71118daf269684626cd4fff04c8486104478b1e29c613cac0d63ff8f29826c68282657533208e995d0c0620819f255cdd7425cd88a25d4572f231972d5ccc89a22997315cbc8ae234972d5d0c89622e9741846cc9e1cf8879845c70220c611306e9c1d7c2ca8e7c2610f1e38b1e01b8715842c9e22288ab1841c9e27c1ca762ac56c33809f055acd6b274296c1840c2ae19e82fd83fd13244d902e41f885625d8ab183ec9e2234912183dd8ae66a843e6b560f301b8b1e1e3871183bcbee83acb2e31660e701d816d838d5c67dfdf7e50f53a336c93a1837d0c641e60db2a28a8e4355ab30d283460d39ab268e60d71d28bb97f9cb2a2cc8e7960ddfe60f283c260d5fe77f99825834d9ca10d98cd833d9c610d98c9832dad2831d9ba1079a4d) (ReplayFast.packedGroup 6 0x73e63b731288fe20c63b33298ef98ebc1b28eac8ee8e9c7ba22063a329b89418b7c7ba8b788898c6cdfe308a3197eac7ba7ea5e032a99e017ebc70625841c71ee9fad06fc1be071639f1ee88e67d8639b373867e3b35f971ee88ea7e563972e787a576cca8e76c5e9b2e29e998e4e36a44a623729ca2358e3dd6a74f638b3809e5d8e1cb8e795638331c9541748ce0a3b59d21798ce0a3b5a33e7988ec1216c146216637f006803e09d50a738290a58dedbde05b5ef72a3890203e9d5a1bc8d761e98ba67bd8bb18dddd5e25b89fa71863731b79eb977dddf63b1636f1c1896d8daddd217561638b4a16108fc23e01f8285419cdba7674f774198f757a1cb8a7a15c532589c5275763673458225797cdb2797636301f83618d7c4ce8d6dbfa3a163570d3834616663532e3a2b9216c21608a817622388598d3ced632a8c4a2418d253a8c5a23a8634b17d94d18d1c90281163432e38ced84dc73284d619703982b28655e073629e058cfced63829e258cec1b232b90811dcc77270fdc3e76747771c888921dd633702b83b18cccb2a2c99d4d7a3cd667a3632f31e8f158cac07209e632715085467575f6f2ca8c555d9c9f636e9f6d5d1d09e1549d5943fc8ee43f56d319596d148acace315521f48788a248a573b5ce88d222897655ced74622b97397e6d07e4138ab2250888e7e663232fb90396e9c6023089ba58c7cae631562f3180a2f18c6c5f238c494b29f89498c5c9021bc88358c4c0ee085630f35f84cd8c2c22208a819602780458c1c5e65495f4f27b9f4d8c0cb8a4ce540301d81265008411750cd6275062ff241883977fcdce1a49dfd363cd8e1c0c70225b62fb35f8d4d8bdc7ba23b883d7f4c9da7f462f33088e298bbc0fa08a62eb1bf90ca3eb8de60225f532249f518b9dd468a95de729f9de58b8c8a633b62df2698a658b6c6f227e9c9e03987a18b5c9ee2e287222489f6d8b4c30a0c693498abe2ae44462cf0f99c758b2c11e08a62c729da023279a0218b0ccaa8a94f1733b8f162175ccf2589cce75762bf2428d2d7c0c97e7c056db02c89c937bcb8a27b901e37b898276756d75b68ca632a96d55b6d76a32e96d9429ced642962bb7109e55802cdba8025cff73fa12d67aca82750597b6d5997a13f99e98adcd8635e8af5783de0e11f62b33029059741dd062ee438f0e383f58abd01e8aacb8e3775f034079f017cecb8a2495c9f1b59c9d3cbcf2e3c84def407901237b9f3a1dc62a737386923b462a337386927f747e31b787e18a7cbb6348494b09689498a6cb162ee629732a84a9818ca828184b730cd80922dc62933588e2d8a3cd8635e9d4577fcec677f8ed1880cdfe2a0a20121bc22a21b8215447caba447628b2db83b18a1caca2b68bb9599d6662ee57ef2b586d62b886da5fb62832b28ada2ef5f470219f4589dcb8e89d627f2e39b2589eccfe3b05fe77f9870d89dcdb2380865e7975cbf2af9cbd89cc54a01f836d89bc48e711626b01fa0397b8c3fe3099a513d0cdb27b88b8e3d06267309814e63062633b986c5897c13e10460772b0a075896d31229947f32fb84151fac7ea28287f1895e256197864e5c162575c6866a5bf5de72769de5894cabe2b78d95893c09e03f61cf36c8df6873580737d9805713c67e713624b2af8ade36458076019c85891c99629962432aa93120498a66386841588fc38e128623b2c98b2a25b62371ed8896320a0fe3a7473b1ce87ad88ccbee103622f2259c35873e1ce378622b30b860238a62272cd836d888e222197866e5b162235c686565b7602f36ca02d887cb26364621b1d088894c6c3064c6621706c8881725caa61cc9c95884c67e3b786c5883c13212c41c707180457c5cb7a7c55fa31b7893e7e8620b0ff9a5d69ec5ea0ff9a79880e06217c83fe88062071969121818cdfe81862033f185d587fc65e7b9606317ca061481c8f248161fb1a281ae0be61f737d912187cc73238d5c2722e86e27098ab187bcb3636561eb220888a1cc891d879dbaa1af9b6d060cabe06061e31a19621877c3fe17561db2cd8e85875d10a3774fdf1898c7a1ad8cee4318fdd790c5fa3598e2d416de4237a4c1b7268599303cc1a3039059874c9f637a61cf4428e25872cba22eb9d75871d9be8139a51870c4162af837186fd16e0c691c918dc31218d61bb86e9b263449b3186ecd1a3459b1986dc3ea1e18089865c1a20e7a1951e4d9c66cb8426696451f147879186cd8ca24f988986bdb0210c9a4586acabe2b38bc1869daca66c843a6c0462b068873a18a61a374483662cd8e75867d31212b8cae32587cd866daca6b7893e65261971ce80bd864d12a77485d178fd1b646e8045403d18e4628045037cdb278f40db4038771000c0da00080dd377cdde25e8ded481ccae7d845cf27685cd480d2024818045862ce0a1a68ec51dfc8be1df616b36c8e0231c9db51dfca7a1b889f67678b8a43990f2708901625182ba1df615b18b8622543613b0ab868e0bf613706c8cba)) (q (ReplayFast.packedGroup 6 0x82dc54e82d83693d0d4b2529944a3808f4192ac67a1a09485929c68252840b72ab81aa826a08e9298a560b489a227180b62b38b6a10584ad929c1aa82684a212c82d2700649b2e3a499928c06a041649f0d2834606a8682128649b22b9d01925c2fa0bf87b228f89a203b800a3eb8215924de825b05bf336f9bf2742648f199a235922c2f22979d6184cd13240b9f51828cb8a79741c707281c5133cd7a133600b29788317ddc0120dc5dff1a582ae0bd8a6277f5bf33ec82926fc5d6f2768d62802485b01c9d6e09e47771dd80c22164de7379a04142cd0b27dd40db27586e22248722036608724da0a1156c55a7ff508b0a49089040c066040483f240883d680da12642845668f45c30de864a68085c268a410f1a29fda0438a627c843ab0bf82fa2718a6282143a70eaa1320e98ad600387b17e9c03a01082d67e95ddf23c9f61731dd127ff8e7970cc4ba7774f932a28e0a3e4530f2c58cf63154eff01e9cc52e6ca663829c310cecb462e690624c3411b0ce811a0238efd921c3c64a9cb461da80522c28f720cd8c264a94ff72a1825d30ccff630c648349c8d664a7647f2b78c61434c55a365440743484062ad4d37156a041099c93e017822e34d85060994ffb24f805e34d85063fe647b06d9095877c5e28775e5b1c89e59097c08609764773519c9991cdf362989f1191bc1aa84e503374e89c9216c7221ed885a40c5e5b3209e5978ccfaa78c646b279a02b3588db280a44cf38384cd324e10a320906e4099d263249d29919c1aa37e8fae4328215918c2728ba645f29882f18cbca8a29962df2a3a2dd8c5c64288d62db2fd87cd8a8df022978a3e240909e8c5823a8f4815a8b6826d7c0ca5e28f89021bd815e20d55ff7c0865619695fd7c0d5f219b96997a2d44a51e865a588947d3a7cdb23a75e432a186f220c5dc71a681ca3b48a5a298888a2708301743ca7e3589d0d6bbcede8a8521706d848e1cb4fbf02b84860e9497f4c48bee77140df22d80dd17ec932726417b05ea32d174cdfe35985fa12e8dba1748a127909fee441897e7a245d336e85d27769f023ef51fb8b491f9484d2124855ae76b99aee3369ae9078c1ea07898196e8c432664522b2ae92296e6e24a7b4521748e921635b92456e5c3460d284a96e3d82207d98855aac5c6114856e5aa5b8b6e39b966e18cda6e25b8f6e39b9a3399ba1813d9aa8139a3d916c1ae84064570b482f17f8cc427f8615f0f7a15d914d02674991022608e91913c65a8e28fba7ed644b27888ba8189c1b7069c35864ce0219484ba8649d098e2cdfe17ca1dd860c6ba1b09af5846dcea0ebca627cd40bb02e83ad73fc62e723dcfe7425c0f76e91251f1c8ea70387c684699e33118af5675c2ae0bd59cf196a38965cdbd63739af2166460f382860d65ae23a25b9d5e20a89fa7ca59631218b5e71c470f1e1870d64bcb5e02ddc8e0ec80b627259271e3a43918dc16204882f10c4c6360c4a18249f463718d9421142d926142996214384f265a5927649992e6788506673592f13d85126755927649992a13e992d658c50a658850265c450b145850a13f9b49911c0120da4b072c18331910c2ae6f5a43f298830190ecb1e2f0607b1a0a07990dc68a588643336f829a0b185ea38084ba776642f027897190ac2ce0bc59e7072a13965dd976679993213d99d9679c50a13c996d65dd9e665d84fe6d3642761d876a6e064232cc9f29907c02600c81d1906c4ba53f641708e82d5904ca6e29c957d55ec8c622b9579903cdba81b5d032799d018b1cd668b1640b446907e28a6407444a4034079fd18ffc06a0dbcb220db63fb04c84090a1c93624a82857a5ce727a563f76c98ce26c563f335084dd8fbce0a3b59ce977eca8a6039dfa39d63e3023804e07780d53fccafa2d1876e3398b993dccb020cd86e63fc8f7183de0f68f8620f103a20e10562eb27ea2e98facbfe105485f4099d262176227153a2258f9c0a60f4810583de3e6630843683d63e710e843e62b63e366f9892110a0f57ddcb6e7dd63df36f857d8f6cbfe10363d72a28e0a39d63d308e827576bddae16b5bd73738ed1217c85e0d589823245a2327082f1683cb162f0593732ba3ad5c9c50a14384f264d9a226f59a0d126c58a12683ce0e9571f07692e65c788da5c9606f279a06d8b9dd768b963cf29da3197d2df4a16b462b03e862904dca5e04d5fdb1a19fd94fdc9d24fd63a3274a3a16ecc2ce6ec625f300a25d7a7ca9e7a75e237e99e217adc92a7ad520f0a8920d686ca826865f6f7db88358f2cd2a2038d1d301c7be30163c73468d0e20e4da32cd8da18f0cb26368470381087020dc63bf1b686d221063bb37d8e318d7ccba8eb621b1cf887d87cc7ba8865fdb3b79fd91a4cdce1a4a3568b9613723da13577cc8f687c47c32ea87c12e7ca7677c47c32e78af5050c7c20505fab8d78d7a2bd8d868d75fa724b9fa55c8c42a69752ef3299fa94b9d2ee4b988de5c8627b345a2794bbc8d623492ed73eca76) (ReplayFast.packedGroup 6 0x2da8ea271c436f0fa836d948c06a0f98361891c5468914f731da8f71891c93224aa521322cbe233140ff01889a6264810603f82121e748e3264a2451b9c6e632288e1949e52694a989e10b98ad94ac44210c9a3d949d8c2694842a6b54cc32ae8abe33065232c68d9d702dc0a1a75ca33719ca1947d54a92ce1124d2a1b30ca92497bce1b262d576f29d89e65db9ef11bac76a1ba4f730148f7190cc64e90c5e635ef9e61778ca7e7784b0f240a4b1099cb0e09940db29e80d9043cede04343ab1a283a9709ca72709530f2f8930d8f9c06a8f957ef5fb828904dca4e04d5bf301a9bf15ecd7b20a24fff1219c722b38ffd7eaca8e7ea5f9b2749f997e8c9de7e861b70fca1b5778c9da77847032a18701769c9f676963b72a3a3b5155c55601f8275946cace0ed65170189f65131c06204984c5944c07e1528361426c07a1c6882a4269f816bcc49e6bc453314c8246423650f1399c29942d29e0c895c9941d5c24d3a2eb0c892957ebd4d24ca832249c5f8713f850667d594f2a19fad0b9df866cf408b4c482e60ee86c21ae88ce070840a8fa84162af8ace2b78bee2fe84b26ad994e01897a20228bbd6adc53e1d1594f1ae88ce1058bee1b08dd76729b3210f98cd30cc1aa8fe41c30d2872e2338262102802e07087b12f3caae29989ae0bd49532a38619244cbee73448cf0d2801200e81321ec47470d983622af801210546ef8fe840a0b482f90b9d3121ae872e94184968fe813207281c206aa3ea10582622b38ade2f38bee94282e61bb84ee18646ef020a5090b9c72e1819c9a1b09622387804a2ab8082169800a375893a24a8a8a2998e768ba82e61d189ca25488ce3358d1e34983ea24487d22a486ee66c9ab613f994d1bbcb0a30c86ed2a4dabe66f84fe65548cf8ba891620c88ce6c5479726b8a651e0e1aa347408b7f681aa3498d1e2ab808a26889ae0ab82e62998bc216c878623f8606151896a2a4408b2ab82f62958bc21e087961e188fe375816a1678366022650b941a3fa06aa4fd941c6ba2ab82fa28f8a5629882d278aa50312c840993fd26a4c8832251b64df62698c611b9885644da1e6ca846e64464cf06a84b1914c07e1cb82757c5e162508931e0c994357aacac27aa5dc732e9dc5784cd624eb45637538562258510309d896d408c37a68d428b0a29195260d0227c59e1125ec89629c897a2608ab27d0910185ac0c22de877983fca721eda0fe9148e9241b897a2ac51b333f8cfa6c54b932e487790a2d1de47291b2935828a474a16a47888ae2798a762ac90727458b9e4619076407801e010803a00ba4ce403a38645dc5aa45d64cf47291b2935828a474a16a47888ae2798a762ac90727458b9e167918585ac8ae279a4fe41b8ab228a8a6a28291ba93391ea85a872293791a993fdd2693c91ea93ee43685d64cf2aaa4cd93cce027bf428b0a291c9933e43693364df27ea2072a286d20078042258a4de753428b0a28a7229d91ae47897bf5f097bd0a2d16693591b20a283224505db736ca2050a2d166007804200e802e0a28daa36e8db240391ea19f8ede3b18a627cda4c50a2d16676d91aa0a2917e85d890a27986d200780421b5803a00ba4f291ba08e93e900e26891ea194879e2de9e5d0a2d1661b49db646a890a27986d685da4fa47aa206673865a2258b7a46b879e0a289fa478a02a46e64fb24286d21b686d63b7868a822a00e0ea87a21e782062de8836740889646b5db776d91ea228a10a41c9d160c3916e90d91e22e79d020208b9645d5db72288722279801e010803a00b8e020c39db6448916e45f865291b900d76dcdb2380a2063208a0a76d64f7380865244862072798e0288164f33808dfe47aa43647864ef0028bc193ac37a67e64e717aa04d454c32a4545d9b36e9d9986fe1be46964e33589e3d5d9c2925d964df3628275936c62e74364d747291a60c9916545ac32645a51470c6832a45161df189a1dd934c69a06a84ad47fc31a47f64cf3829fa5910c69691064cb1a59cea0aba43d709c9d270964c70c3916d92ae4aa66b64c32988e7592fc32a4a364bb3808c723a663ff0fba3fd92cc15e92bc0f208a64ab62c842269057e728f97e5929d6de189971991aca5e0bd640b2a29d4d901c01200582d5889dc667545def01f85560d85bf30f9a225415ca769029ded402c3224a34f439018e253cdd49252586e2527498f3d0868252893260c8926d1ddca9a22487222488a7a1b88f36415898e3f3900a40b87753d0e4a61a093263d08682520868a1a094b21a0a4aa1879bf25224f431ae868252a868292b94ae1a093261a0a4ae1a289e692a8dba187a4b2721912e4078de23548a7637d91222239e5e2de8faa91a84ee02086be0a4857e3d0949e5128d2a34b8b960f08be252499ca756a4b72cb8c6192cc6821a294b192bc4ee92a86821a2861e1af808252a89e636e8f427f8932652294b251282923809d0a797912e2e58faa524857e0f183c2672985e03c83693d0c9e63d09489)))) (q (q (q (ReplayFast.packedGroup 6 0x3b886c6169860677aa102164a56603f90d73b886c658a941503fce7239a8e4a3128c4233f8cf6088822675c806265a90d605b8022048812a04180fe2388a6626c879d58ac78258a656771d83628e6c06a085562b72e96f257f45933b886c6169878218184a232b8ca20d18586164828a950a39a5059cba7cb962a805655b95994458e6dc768e68215950ce6a392a5411e0c78221d9052735a5591e0e57a95c822295d890a00487f21058c961e0657b04c84961fca55a105657795c8222085890a0418022029841632584b195cd362102a3fa08882160088012242810595bca8a1818fae37996ea39a843d954c8fa21f620706aa08e92780b6268800a881a49590cd43690c94fd950cd4e79b548379f9df9505e55295094821819416197a181954e55218194e195ac12609865670c39359958e222592655f06d87b18c4e46e02d81aa8c447eb22f86e21fa655b3498d1e242a1a9901c606379899624a8e46810a40629965531ae9621520c6ba52086067eba46e76b5483950860695486ee520a5570ff865a6906553181a4365384637018a51618d654f36c9fb5952c40a8fea39304e82f17edce020ff865a8e49fb5950c60652e4de72a29be2379a40994eca8a25b639b01a83d20d862ab62284326555e43103840a2af9f756e8cde675358936729a5e10898cd10fde42624843e6e8589362484266275cbb8aa99ad091c0160919cb98dac66e522633300c801605862ab6ba84266905ed70049ed57b0cabe2b09ec210562132c89c7987bcd9610561872cd9f8d05cc1721026117196865e50460831979af57e7c06a0d8569b13784da2b78032105568f28b8a4639d568b10999552efcb222ef568391c9af20bf4e173858d3a3b45677237904557fd5fe7e756735a2967259d86525a0568b5a2865a192968d5a2d68a1999699800cede3498d2e3269925086ca5e28f815e23b81ae20d806e08653970c3939579ec7ba79e5fef36c89e68088a0e4e85eeb0d499a766499a662484327908e6a67196ea141827e6485e4366f9a5210898c1776e1e21035dd76f79ce5733c1320745c7f4d288c64d35c1b54f95820c9933d6edcaba861445b0f1845a2dcc04e2dc44d31348d4d4e3c30e4e35b8b2a388354fecb2e71e53f34fc8e8a27489de4fe5b731218215618ca5a28ea11560fd86660f85c66184c133858e1a7518c11252c9de2525b5319296116d2db8a9415aef359a0e1699c3460d284a55f8ce163869d3e3044fa78da8fa5447c8c6706a07d365c0127ba41870618d964cc4df3359a2ae2e74d973659a6637c81864d28f974cba40e4d44d973658186298867e7cd931e3e5934e3b79aee4c986566bd4f97061934a3658df269993523598b9e444901e8aa8e2f169932137cc1864ca4d9771f8a62699951252f955238b95492ccc30e50643af0c89279061c1862cc94d1061cb326998e1628e8f9606195c65498d6617b8d960eb84de53f84ba6d29f49365cd962cc818657195266998a6237c911e7cd94fd447c5ee27d829212e8dba1929fee2849dd9365ce163828d962c98b1a6998b323e5818657189f635994a20eb94fe5f895c24479e8d5f8cede82041873e58b3269995c650d95260a39dd653f818657085a651b8b8e3598dde447d0e6745a2f13d5c3064a4418754982c63b79aee8e694a2329865656681860b88f56774a389432dbb61b09b713e5cb3271f95492ccda6671f8a622cc955254494be38be40e53a9f367c54b332cc80960eb9dae2ccdb5227a9a663858e0a2988a5a28e8e2e0c38f96790868a8cc82f61cb911e365a1ee2cc8b1a2c989a227182aa73382763eb90ca21087525f88ede7f783b60fd85b15f8cd6680094e654a97e254660039038b9e54094f253b91122318ded790d41a903941d3e5da663598a763868e0a2988a5a7cd941e2e7911a444907e4078ab2377888e3e5943a2e29bca5099e4250a4f97382861a8844e2f38b8a627cda0e138bda6654b85ee6d48a763858e0a2988df228e95060c3943e1a2a33235482f62689cce093a0023e5911238b63332988a3a0bd872e26896e96d2c68a6d286c21cba00e5ba5b537d28a626d4830e7cd94156d4da662989b520c3a5396d4c9ea2988df217b894a0c39f3650c5a6738293566d49a6584fc30e5105b535728e0a298830e7cd9441699e542382953254284ba4d58e16137a13e71f955629895ca0c394426998eaa3b795d694282fa82681ae52b95a61928c7a6d45f938cca549699ce0a95095324d5950a572830e51084ba38584de84f9c7e5558e1a298a50a0eaa09a7e49a6652b613f382935671f95561a2a13d952cd1e951cb1e2c69d4d790de427b49d59950ce0a537653f52184ba5225c7f2989c7e7cd86ae7c5653b7cd941d6d1c5be6d16537684846e6b65f6f7db8c5d94cc3c66b4652f0ab81aa0c045fb24d85f9946c022946652b123a3f91c3cb1e1c35c730da80121fc492f0d2893224b8bee2cb8af53a8cbe22c98e4e315449f1278ea15a4c3d25a44ea3) (ReplayFast.packedGroup 6 0x878935a57e9c351c3d332009932e50584ba181969a42e933e23e93421ed890a4ce87222de888e3b893461c3898203686e21458dd267452bf04f90ba4358782242933a278888e009932e776935a36f933e29ca4f64cc50d742e8ee2349849608882260a9c1260a950bb3b889063129312349905276c4d4f21e849632ba25e21f47831e08ee21b1813e3538d2612584927ec8221353cee22428d4e04984162af8ace3848bfa3a08d1e2a2a4ed353cee239ea0f61539cc60fa9bf23478496085413f3128c36735841604c813e088890a353800a16a8a8a1bc8e42325478342e878273587f234490b304c82211e0c6ba3b887823b88d0624289061ae9622505931200986063918e6e7d28c96102a20642c50bb1ae834a3b890ba39a8e463418d1e23e8bfa8078ca2435828a77e800942ecee21ae878342e8781435cbfa1259052105801295d50bb1ae962250580263b8800a2a29d8640e840e82690b342c830e9569d7e50750b3539950e8209419374c6ba4c486060098ee279087460faa2060029f5a2a2a406761a1ee8dd4d4f1059cd6008801204c81060854d0734984964148221327c34a11ca01d325c01204e8d962389c51306e55a5734bc388ca3da3a04b1b3498b5234b49bb2a28e0e35d8e7d21cda1210799f91f0c6d695482891e6e0d26b846f336580320048a8a5baa53a27e9f81164dd7265a44f327f90b111cccae0a2935d119c0364db43c3958a222584865a59b43a3606989a0f198bd068d7ca5df842a5ee402700986ba06842df00c801605b42a7018816d068cee21698026162858216782a619d867a95c81a20b7a04e7cb83a2119a4e613c83c25b144675a9a0320f0843a69443a31199f2e813a4e613c83c20e842df95c8ee20b796f257a84725a585ea680447311c830e69e937911cda7a57c43c363e9992115998d0e8d39658242df95c83a211996a680c96ee68299fa6409a3e0f0846e8318cf669542a700982a694a867a1ae858216982dd119d39e882938e58043a34dd96860c395ed0b7cee20b78c4a8149d7265d9cad0b7cee272ba4e680542b309fa37e52042a73b881a1083dd12760836634792fe2ae8abe33441a31ae859e1699cc503fc92a8cb40273b886c618185a61e0802603f8d1e3499d82068820a10f41a33b885a61b1860600980fe3479d821e09dea84084ae43540ff0098ee21b185a61e0860677a8e7239a8e4a3129d1203fa10212b9416068820e57f83520b798f9083cee21b1941692a97ce083a11e0d497a9083cee20a941a33b886c650584ae068a4aa4af820e0a9dbde05b801601882d608988fa788420f5ed980a1199785068d5fe0d499c211c98f903fcee21b18e4a39a802616987820a980fe06581b206884a60a283460e882b279b40ff3b886c61698606744878231282a67b1a4aa5058e6a39c8e1e0838d1208a809e041a0f203f879a0d4a40a1f0872e91681920a280460d399a5083cee21b194160a985a61819d123928e7200987823878d2a23e820a083828a92a80fe5e8834616180ae37e81d600c9c4a7ba42a73b885a6009878221c82a60e88b5e34a820a1b185a61819d12387941692a96f203f42a721c80163b886c616986067448e6a39c80261e084a616489a20ab96ea0a9a0e250583521bc4873007801a3b886c63928e6a79b8dc635385860098ee21b185a61e084a61819d120a996f250542a71698e1e6bd80ff7a29455009cee21b1860603f802632b8ca206581a20a282a639a8e4a3128cfe21ca37e75c9e6e08a80660ac48733068ee21b185a60098ca203f819632b828a0a986067448c4a8b68cfe3108e4a39a8e7206894161c487c20d4a11e21c82b245c9e6d0accaee37182b20114873006801679b82d624c9e951f0c6f2838471365a9d5e94e822a27e87111bcc4d635a99f50a9c02632b8c1a3b886c650580fe05d85a61e086060a99f5a34ba2be082843e6f89ffe77ba0e294e84d635a9a5a8aa825a4d2933e4c893427939339135d34650c830e56b42a70098c1a3b886c650580fe16987821819d8283882a639b8a8a1e48d6a672835251a42a783885a61819d8210f8d0632b828a0658ca232594163b882a62968e46383879235a84d675c816e0059c9a7cb85021419931135c83290e86f246d87c10a9c2063418cae0a281963288c966bc8e768918b1a2f0887205789ba00f82a6728935e135859926ecb4209d8aee4278d9d21ce2da05b801601e82d6238887226c87a1009cc1a03f8ee216986c61819dea00988fa06689ba4359d8234b49bb3278aa639c8e6a3928c4a3109fa626e82d621c89aa17ea54226ba35526ec03e42e8dc60acc4d6353402777a8ee21698c1a37480fe6bc86c61818cd22ae8b520d99f5a4358e7239282b2164802600c81d50acc9ae26e82b221c812e0754dd33b886c61818abe30d83664354c1b3b885a603f9af21b187821819dea2ab872e74d9d320aba46e9168a560a285923348ae69439d860608dfa166899e95b45932b48dd230640ff)) (q (ReplayFast.packedGroup 6 0x5658c925594d874d194fa1358fc64028ede1a28d861bba06a5274fc753e96ee56e95b646d91ba56fa17a132832244b928e4078faa002946a4229f4e5278fc655956ef4d196eb00990095a9cefa73a569736f9fb55a1ca3a29688353f1c68257a4d8724199360a2a49e37e81aa4a9467f373867e3b78ec61678185301e31a3f1a38926ae33e35e8d863828aaa5ef8c4a2a39e6277d9d3e26a9dba70287be3018a660b484094bbc1ae4bb566f16a946958ad12e407a3860029469584cc3a67856031099b3157fc79a1a98dd157ec88a0a255f323fa29d217c8ae21744f329584f157bc15a79255eb2c38df9520c326551510f072910e87a53a332a869a3b2495b2299c3e256539f7c381054d7c67a37e4b9371885612c6c65e92e495b27c80d22e442770d38342142402b06b88fa4a988fa06b87c22c68d7600a82760d283424d7834e256535f33e8c9d4a9c226018822147dc7c22a8822542ec7561ee92fd420cca635d402b00a8609403c326457402b06b87c223e822608880622c68d76329802935dc1ae23e88824208a5e6884b1b06b8046483a1221d5402b91688fa06b8222089806200a9182403915e4799d7e464495b0d0997646047130b79cf1141c8720ef8459118cdba74043c38339add0e8dcd637442b36488512671420f8e39c0d04fda4a66d841e6b340db0d499327e199d9016d78a5e985065eb402704f805a036820e10f8c4a30d9cd250586060098ee20ac9d4a0e883c211884226724463672850263243c3672850269643a37a49a390acc13e181805a036820e10f8c4a30d9cd20ac800a1bc892a1ae9eca3928e7231094160098ee2757a53a1c489962689f8223e8cfe0059e2213682d682383a27a489590e8c3a2118a53d0e8c5021419921083c2b204f860608383a23128e7216480090e8cee2009813e181820e0e882b2505805a03687927cb850214199220029d7201c890678982762c6986242e420f04f97c20ac9416016860603680263b88d5239aa3f20839f2e00286ba3608d765889cba4a989067d6815e4278d260fc83de31a82260f0939e32b81aa83891f695689e67fb93a2380921d47de25647d43c337e935e0f052a7036805a04f8e6a5058606009a3f27cb820e1ae9cba58882b20028d76360892a39b8e465f08ee27b284660b7a42225889966f792a60828d2e34983de4d7939f67284fe64e96aa81752a792582d6299a19e0f0c3c2581a55942ed7c200f82de79f9e250e8c3a2137495b6659a6a145993d0e8c4da38380320059e2605b42b304f860600985b1083c13e39b8e465f086063b8827e75c895a603890620c8b1a1ef82b1016c13e18180da0098ee26f88c6642e805a1569d820d89d129599dee01a8d1e6bc86ba588820e11394160e89a5a68e850664e43a38aa939e520981a62698b662f83a24a9548363c8506634539f10c9abe1419b2d016c13e181800a3b883ea7d694820f383e60ee90ba6f880da33581da4e78059520ca8a30da03a734825d016d89e86b805a6949a4e60e99fa2c2876a1c3539f04f86ba00283ce0fa90ba18180263199be20d08ee24e7a53a39a8b3635d8d1e11c948262698aa5aa98b1520c4326ba9a1e5aa9abd4e7d0ba04f8ee24fe98ce10c9b3142ec13e1819be23b89c767e3a1862c89f5a75c92bd04fcee204f90ba01d938e7f8939716a83694e3e03a8108e794ddd79616a82414bfc00e008816d1c3c0922d1a0a5116d84a107983904fc0da814813e4bf8b364dd837201a801e11683421c38ee230d822a00283ce33f89ba3798af64dec99a2678b754ddc5aa11652ff11692fe4dbc5aa6f852ff3b88e7a4bf854a89a52ff11692bf94e80091f0c6da1f0445b3b89cc67f8836a01a845a1538e7a33f8229126da4e62f842a6b4445b3b89cc67f8836a01a800e11686c61268215116cee21c39cc67f8836a01a9c563b880da0769a5e633845a10a9ac9116c42a6129ada6849ad21da84591c3c70e42ea1523008229435c47212950bb0368ee2374dae280f99c921ec6d61b6887a0a2470f0368d121c38c02327e04e32799be10b9991327e04e10ea1c5300c3ea3e3470f344813f94980db04f8ee203686067f885aa39e8d7a95ca57a3278d26347890a86a870d036c0267d28a8a0098ee20368bc230085b23418dd294a849204f9f6a0854dd33b880da1b14d070499cd6325e3ea3a04c033b880da362813e39e4983895963e592865259b478317a9525036c78230c80261819dae1ae962203689811e0c6ba18193122a290ba0098ee21e08e6a3918d763608d0632785b22428d1e32583de94047831ae96223b88a8a0368026761903a103841682687820208983549a4325734783004812604ca5751c3c41621d802200486c60888216124890a7da8105036c78242e8ee24cf92be3848c362fe90d6347890a23e8b7a4ce93421c38e7a3a08d522a280da4d1470f1e092be30d90d6242933a278888e3b88bfa3478c0238490ba4cf8a72009932e18193321c38a8a325840a) (ReplayFast.packedGroup 6 0x2ab90312d2dd3a0c0470300285aa1c043872d2838570cc07602188410a6c29a70c559f56788a257055fb1b595f97e0c3e65e550630e887993cbcb2e055c06a7e0411301381128f88f2e0554ff30fa8bc50cdc3364188ff17e0c3e60da5f6b04c87f17d6e0de6f25f3733f9f3d2cfccda2cf5f2b2ca9f29275cbee37440cb49a9322032945d1ddc9d61dd5f0f0ff93257bfd48e0ff95115f0c69a32a97c17bac0628935e8b8e095595d3d74e856953618e94e55d3d512556865253a46335d386325228622521574f544948e19294e95cfde8a5cf862619095355cfd48a18b94b15cce4266e746331898632539571b7a58c7231d94995c1d7325cf88be5d356df5c6970619296dd4f5c0d24be525749580ce4f55edb8c093517adc6e25455e9757694b231e95a97a4c4e62995e8b52395121969559798e16250d5e5b5548d625515e4f358a1d5788ca828ee57734c98c764d650df89790dd5d7de225dc8c265d75e4b2b08ade3155e3723387f15a2d9225a29939789ce868fa8c9d788cc2230b975577ec83a20d8a5e6745df737d894977bd41618654072b0a47d4fac66613253e34fa940630b93e14facc2230993e9771e1721285dc3684845268f5b4f338892526ec9ba1379b4d656c68281e81ca65657ef01e88314bcc2ae1a58dce85552db061a2c14b2e4162994f7736c9fce770a385321c28a06b87c25fb49674b292d90e1c3863dd8c8500dc0364bc485f05a8a867ad437f2599c610a7c37e0a7457f31c885d0a7c29e15f5db309c8a868db5d8b0e590d575ec5a25a0417b22d8b8a05e538b03280ce4e25d3f225a0fd707dd3e0d8520b21e92092c0c15a70746eb2c086e902dc68202d5d4329f9d4175bc9da80a4ff30f18ff1429c02642944731b58471759c2069454ea333e8ea1551c4d655141372908135755c54a9145c331939c31752c61e7a247c71ee87c5751ca6e7e65d3f14fa0b573cca7e75b572713b972502de46e02d5997665a4a5434cb3643443a70d183a5485c34a4855ca32a9a2dd174c6221745c5b72787ad157d09e1579d594b2c62218c92c9714c69a2535c4f06a99d69195c4b9518bb902cc0b20bf5c1f2419c5969ac7b669a44732b18aea11c5c1332aa4d1703dd763b44f933b58f91304c6d61b695f9253cc122535c0b31a837611d5a7b0a288fa21e5a6b2249ed9688cc7a8b846ff1bf896938dc8ae6c5402b38d8029682cc8284c975125ecc8225ea315678c87e0a246fb1be896933acc1e33a59d70d1834a12859d37198c55669c9a20bc4b430a28b415c0e42a00a56bb669970218996b9669c63218896c911cc4721b69fc20a25997190862e5b159770859c1e03b8aa274ea4292dbca8e75540bb2728b6e02e468f1a399d54e4c64218e939164fcca670459032a38e0a82f8e8239f8c3e8a39c0d63ec3fe68f58f39118411634c69a632872e0a2a55d632c69a77181ca27182fd618ce5e3be55eb37386963b3cece57a8ed1602d90a7599a3d5f8e53664257cf1a684b15f0cece3b289c690f57bf1a684ad5eec9ae6f757af33384968e44cc72b48cc55eaccba0a29d454b6d2da18992c55e9ca3e0bc4cc72b78cc55e2cdfe175578706ba3a95dfc1ae43f573b06b82fd5bacc7a74a4ceb2318ce9476cca623e81ae476566f06780bd57ace0a3be55bb0aba52e06aa1967c09095285ca9a36e8b8a2299d9e1c890e25d9902628554cf27d80ca762417b1c8817946ecb8e78d510f8b28225402cdbe9234d870619c4d135d52256b91ba13593465ba95b9135d5ae46e93f2361957e56e95b656c9bca41b9d26135900a56f94323808db27429ee65b09efe7bb94fa187949e5658c6a57a82ae44344d790d84d546ed3f2361957e56b91ba54895b659b94ce17b8d664479ea656c8ede56f566f548934656b8d8655f93f216794fa0c394325ce95b636e8d8655f8a8256c88c67408b8e59b55eb361957e916a46e565949e196a23546ed5ae4fc934654895b657a94ce17b8d66903a06e7a984d653e8daa46e95bd57acd8655f95ea56c859e53e830e50c973b818957e441911a749907e742a22e0c895be56590824a355eb361957e6f29076407859e53ea38659b54833389ad146ec2ae75e51b75f89df5402d5be87f95b5361c7d256b957e36195213f1cfe684b4d874d184d65208fc653e900a36195b246d91ba90d868a56e8a7656d8dba0c8928e6f695ea74088d222b9566565962b7c0a1f957ad1b646e8b8a57a95653f1cfc61358d8656c900a77a95ba46d91ba0ab962a6f69f36823a1029169f025278176565973a5598c7a1c89fd6841562b4a383224d1500b4d1900a58a948213582ae56f8e0236195b246d91ba19ea08e840a45a37e82f652781765659f0219688ae796956558ac9ea56f8d8656c94fa0c9954656d962a74256ef7fd913a3f9862e84b4fc755183264d14d874d194824d18d860c394320ab8fc656f8dce3b79d793f1cd865bb95ba4d1830e50c8a7656d8db2402867a46d91ba91ba45a57a949e))) (q (q (ReplayFast.packedGroup 6 0x49f50473f09a5d408d8460ae99413f0e01e95289c68054dab29da3ce22b9045043c10e185494f29d96768f345cf4c084d50eacd523589db2135410f36a810e51093561a29532942a08a52b86ee0ffa0fe1679509043cdaa17683aa4d293524c7933227985ce4d38ede1a29332043a11a4c99fd681a932d173ca768f3911e446933e41f8ab276588de22b933a492847b76493410eacdaa11e8ede17391d6477943e54b95c61a291b62ae8322043a11a0ea86ee4a694aa541819e0ff83b616aa4ea51d45cf11e8ede36a85ce3f0859e25394e6507868a0439f9252285aa15184d651583a63589021253c59e5ec8ede176894e4a5868a7e486ee16a854614884d60e98d6268d9aaa43296aa6d7529716794125068fcb192a1813f0cede0c8927a499868a043a11a1bb926e81a9275173c47a3b78daa54994361a2810e84694a21bb94fe0ffa0fd11ecdaa176847a549941e54b9192465952a29d8c220c8927a6f69e9a54585ce3548d621358b8709c86ff27e86fd173c9ea38a911a41f9bca2c3951911ecdaa176847a47591de574943e571a3ce27a8a76446911e41f958a0c88ab2765929a22b95726f6962a568447b37f8daa2aa85da27d8fc229d832211e85ce47391d250e9bda1a2a08a52986ee0ff97b62e184d609c8fca38c911a41f8ab2223929631786c26a9529709c8a860578d8e1c19df93f2cc0a30b95862a1815e653870621089a291a4b8729d89f6358a292446907e4139b8e2ac8942223876255b80f279345cf0c8847a29d89f613b8e8e1768c228f3911e446911641f8f7e2ac9d9622388ae3f285ce13586721a286ee2e183fe11281466948c5e088855e06b95612e1d49252546738139429173c9f629da3ce446907e2ac91163df9112407904e3088dfe1768d6217386722509f5e09583fe6e384462e183327e29be93f2e08a50aa35e50b467329d89f61ab85da6fb8d6217389420959b8e2e19bea8608fee3f2867111eca7627d85da4a592668f3911e441911a44492863e0907e4078ab276588ae4a0928a15798ca705a39e135926e05d8c6a6fb83fe11e92760dd92f13f0d1c247294361a28fc26f68012822840a73c4fc31a295c23088dfe3f086ee73cd4a20ffa0fe16794fd3f0d2921a295c247291c281798ca56688b63f095ae09c89161b09b153f0c5da6e39cf22e394fe168946d36ac5da841934a4d491664d5933229d82c637fa1564d38ede094894e4c986568e2a2023f08fb64cf907e44189064c08e321358c0a1578d264ce8ca68429341253cede1a19fde2538da9855c2c62798a768f3911e441911a4cf82523ed907e2ac88ae4d0a35e4c9a133195a389848c55e1356107841830e54961070c3a106528865686061070c386c21a1859e84194fd36acdaa44284d5847c1ae5df89c20bf61071939af583fc64a690608b16a80b5253ccaa1a19a66253600f1179a5d7e4e08a803a325253cede32a9fda1a19fde2538a3a7e446fb27e86f9363ca86363501b41a808929ec6e229e901983cce6a6cc5fd78079fd5834e0d203280ce4ce60d303180c9833cdf63809531406c722406510b3588a7e7f4910a2625e8b7a2954d829e0a6554565b3088c2e59660b738085d5829d55a6f19545820cb8a53b56ef5bb933181ec6c23ba5e0b27b9e0981bd5ee20e5ecf1c78855793ca7e4c09b8e4468b7a4139ece1e95b8f7939301078c1e26e3560f197865a58350032af90014f0ca9a8b553bf4f0855e4ef605f1cba55d813c55e5095ea336e9ea1524d49e157949180fd2f20ab869675e5f1f49c9f1e4a3603331c88b65e05e233079e21621c66a80b53db4d1a4da4cc53cf07e98854f1d3d24f39d0e4f1530329fa291497d25e03180ce4f6525f4c080d249756a34e296a16f1ca7e35889da6f1572f61a972d5d5caba5d55f932679f915dac2fe0c4429b36f8e020a657572b38c611bac0521ba574b081a42d5cdd7365d29756224976974bc06a08a5b878cc82d56ded6f6142586f92c9d2e4cd572f6e1986e1da9b795c1d72e5c1602b0f982297e9dfa662b601b312a00b0098169678c6d61b699e169bcb1669b5fa764281e66b3539f019939d772c1267725d2f0c8a51d71ad84a62b81fa6b35a6f76e9c69677c0366fe8169635dd2e44944236779a6e10898d56dfdb7e6845f9b1a18ec95ddd9aa61283ca6b4438b0e298495cac65a5ca4bd300397750e1c46e2f483857d5c1266f45c6b8728ec107ac1ea612438b7e69acd07ac1ea64241073829e1502adc6a0e240a304180a202a5f1b28fa0096dfdfa666a59ff0d983622afa019646ca3a7c6590728f9f554d9c69a0c4491b246a1f2247525b49683164d955fb2ba86da5ea95f961cc0ae733586b61c9b7e1db986963fd8fe64658731d8876661c58ff67f98fe114990567fc46a11799fd646d91a68a845669b60178f68ec17f5e3da3b2547b51e9fd652b5fe324f84d57f5c37a5425fcf5559fc30c993557e9c3be6125f9b07b99097e1c0220048105796de5a5555033) (ReplayFast.packedGroup 6 0x3e89024084b1b1ee88ee8bd875657b420f6038a8a761820d1e5ce0a2ab93123f0a54a102813a3988795127c1c604386067c58e8e1a886ee5cf951252394ea81a8e5e14f9cb9071c10e1819f160ab81c6556a4721a592f212782fd0c1c10e1819335071c10e18190ca7c582ae54485da3a38e025cf948e7bf955236c9fb60b082f205d81ae0b89541043c1c6572810e0c181c657943070c181c67f0430707195560c181c655581c654c93be52b430707195728229632071c10e07195ce18581c60c196aa0719526571934a47091ca4ef94a2263859e53f9ffa742912a745a06256083aa81743070c181c6549859e8608652197963d0c1e08a07185da571934a54994a236c9fb60b09d360c1471f242828e8c241c71c781c6568471f1c7810e07195351c7c71e1ab86151c7c1c654481c6494871e0718a76043a08a321952e5228db22c694e6199a18119cc6725154b1b464867a916935e74c951e9188c92545471f07185da1c7970a6f197111c7c1c613585da6f1952d19cc4ee02041c719c81c6043a55919cc61619c81c6043a08a19dd35a0c892a119cc61619c81c604394b23f2950d19cc59e18541c70718615173c62e58342e33209e0e5d4428f242a4ad071cdfe29d828e176859e07185ce27a830e5069d0a44a91364999d1641fa06250a867264d942e0b884d64c0943d19cd41a742912e3ea941242285aa6cd45cf37f8a76176931e4cb82c67739696094912a44d9326745907e818933e64d9342842933a15785ce4d441c7167828e071867282283221a0927644f929a4509d0a8179ffa44a83aa745a0624a146730a3859e07183071b084ee14f80821ae83a61bba55652194aa51286524fb9a7268b41c729d932e742912a44d9d1641fa0624cf830682281c6492934222ca10a28aa1224ce43074cb9d0a44a9d16818933e1769cfa354913641f91664578dfe29d93265a582c24d489e676d93020ea888e135855e510933a4d088d61ee8f4a80d92490b8e10a88b86710a3ce92572828e0438e92573423312f82310a3ce9258d9e620a38e92570428f3a4952658d8df62a78e921768fba4d29436571828e19d865e0b18db227da1fe0c1910644b91364a49e228c693023d6958228184d60b8855e401817655a871e1c890fe566467750d82c6197828e1768f523ed9d2682d9d0a2c68e9a0c183fa53f8c6a4a4867612b817606c82e25984fbb50d94a243a8fba61156373a4952658d8e92552934a5708df6176862e57189f67439ff682895ae44a956a745855e788958158dce925708e925498e921768c225ac95c647091ca4a496ae26394a258da05e81f8e2a0ea95815ace08a4ef94a15abcc225b08c760ff865a44a91323de8f86431844a11f81e65e05637441911674990c6742a03253f99e65664e933a49fce3a495720438e9257995324d5a50a4efa08a52b563394293554efc65a860512322391213a4d3be3a4934e4f2c3265534e934ef952a4efa5063a493c691b82ae95294a619e93ca1969a86043a079562d58a49b540b91ba45a52653bf3a493be541859e54453bf4f2940a1768df618b832629d935236c89e683e911e4ef540b3a4859e502558b0729289502d33604393ca37d8e9229d85da27a911e8299f160c8955254f927e36c855e91b953a5cfa0f94f2c10e576810e4ee810e54d8e92043955a95682ae19e935a27a83220bf92a206b8daa56a4e933a493ca50294e637d85da747863a7a055070c99331502c10e54d93cb3a49bea3a4810e4ee93ca4f6c3264cb53cb18b8a7637f832636f9d0a83e912a7459a1a4efc6ae17693524ce9c1a15793d94eec3264d652530eb93313a4d25254a810e3a45253494810e95693ba4ef93c7562934d4efc9e637f8a76176911e4f28daa8f391064469d2641fa1fe7bb9d9658d963a31aa39e58c53bb5419d0a44a9d168f395d1494c10e494952a3a4ca7617693be4ee8df654b8db22798c228ee91064469112749907e4078e922ac8ce237a53bf54d952e5398df627a8a761768dbe308a3ba441911a4449d2641f901e3a49b4e2ac5253705810e4ef950253a85aa54393c654189e625392514f1cdfe17680b65418db2279911e8f38daa4419d265b08e925ac96ae31a97854efdc1604393be16a934e4f193cb742912a745a3cd4f1d40a2799d794efd54e7058dfe0438a76176955a1948dbe742a0fa44a9d1681f810e17693ca4ef93c5705c10e70589ea7139502543a3ce4449452541901e79d5c4f27a9c4e73c80b675e8fca5295d7b8f391064449d264079d0a578a38651f5cf394189ea8f3894e4419ff24a85c4f553955a554945a2e393ed705c5aa1855bef0c8927d283ca12283a1dd6fac3264d35b8f0c993516a9d9566c0893e6cb50970d29fca42556ab5aa934968dceba0be594328f89a271358470b1a1315aacf5650d5677094962b4c792670c89265568d3320c3941d562c30e50e557384f9355524c8d22e29d01510e22e842933e75693394a5c2ae75e92f1432d86e)) (q (ReplayFast.packedGroup 6 0x19b92ad2dcd3520c89299071d32e4c993524d386660714b3f36c9da52c6cdb237d8d623d044cb42286663ec84c92c1d08a1998faa44b9c8529ec8ae2379289094ca7a0948f564d24a7b58a9435289ca7a279830e2894a7b57394fe4d295ca27d9885289d35a4cb98864d54a236bb95710dfc5360df8969284c28a06c8a11287cede36141970658221286ca8e8d64a132b195f9148c5223be9ae1283dc5e8474a0706ba489280e0de7a149f31a0a05d277ca6228fa1a27ff9d121b08e8526accda6c4495303f8181236dc0672648933748d061e6402b23e889227082a200a489306b97ea5c048732a3977e2699e01213c682823994282647e30e5848a70347970489b851ddced6635411307781111c3d9e248342cb67892d108cc2ca08c470b2248a791a4d7065cd461b076986d184c10e77b460f2be8b3d182d0ba2f441531a58151181c48661c45d70819ee9172c10e7814577043895115cc10e7264567043860d157c10e76a45470438565150c10e186453f0438609148c10e18444f320a9f2911ccaf211c41cf04381cd133c6828c4424700c8245130c6be75544bf0439fa90f1c3c61c34447043a5650e7c8da533430b21c998d0c1c3c62dc41b7072828a06d429f81487f283d420f1998f75071c9e63dd414b2e389e6797410f04381c64d28606552a166052810e0c19e6a3b5810e071952652883fe0c18796697414b04381c64d283060839582549860655285da5708c2657189f605294a21a6829e53f862236ea3521ad946e3f48fda3e8901e7a8a1d27ce83762de956a94781aa03e84a20fda0ee6ba429f0c1869a4a541530ab9681052c10e18181c655295c627d95c20839582309952647191be17684ee18983fe1ad8fd23f58fda3e08fa23ed8f7a40785ca112844605281520c294fe36ea3520a7892612f8f622c1430b04381c654983fe181954a189830638292f27029f11083c10e0718606470820e0c18e0a3b589aa4e8a34e0c4430704381c6549860655285da573862e0c195c5083c20e0438606071a51d083c10e1819f1604381c64d2860655295c254985da57189f608394fe1888dba8d4a12e51b8fd23f68fa24079ea27cea1d214f837655a8b7a4ed420f083830a1a6a35e07191c247295ba0e7430b071810e5738606947810e18181c65529526083934a0c2943673fa46e53f420f0438606071a51e071820e57044772a3931288c84c1083c10e071934a1768606552952652884ce5738e0a0ff86262a391c24729f161e5a03e5ed94fe0a4821a5668c7a148956a240855e56b892227784f2172a12e3f484766a5820e69f44772a68f8211d847e15c884d13cc10e07185da181954a13c9525148c1c60438606528959a31e8a9a552829254983fe18985da27c88a61c8852217285461758a1e2898541151ca9a2868a22150c85640a90364018f8a15c8475148c10e07185da181954a54994a213cc6267748fd61ad421b1ee88ee1d59e020b482ce0868045133c626924439f1a68aaa373868e0ab92f20e784f1130c40e102936204e88422af801203f8715127c9d227a9345101c3fe52a439f0438e0a8a98cba0a28dce3b18e56133872e0ab92f2150a3561a4839e7cc870a94e41c7071810e1819f15071c10e071849e79a84060c9832a176924a4cc935a91b862e380932e7a09d1d127c4060c9832a2ab81c60438606176924a4cc934e45781aa91b932e188849e4d68e0a634869a4d482fe0be89e626b89c628fa3528628ece4c8986278a835a72e449f10183265bb9351101c10e18190ca04381c606aa46e1279e6a043860653a955a36f9512380974e071919a4688e1e17684ee4cd89ea0a495527b99ffa797912a44b91362bf9dd23ea907e8f785762d184c21018ab2148888e54e8a0216d44072848a6e82d840635c45234cd89ea2aca10a22e954264d9c19127c10e181954e0438606071a46e53a81aa544919e4cd89ea5548dba127953a148955a63498ca1a680f255082fe0be88ae28f9f02918953e9048c266f287b674090722de8fce1f88751148d33627a93ee7428b8e44d945a41f8a026f28902706449f36e829227a9f3a2e288d243893ee740955a28198ca76f954111ece0244843077a09ff5083ceba6a641c704386061769f16071832692c93324c9915e1899352279820e4cb86b63f48fda3f88fb6749901e41f8a0e7fd9e562ac935a0c190a63b589aa4d0a22e4cf43077c5934e71f9eda22b847a706420f04393524cc93261899f0e17682ae952820e8fb935a3808db27ed82c20bc817606b82e24d0420f0ab9332189934e083935a1a59a41083ce021898c765b0912a44c9dd23e1a1de11f82c27de41c7043860643281c6127830655691a6467955253a8e0a0a48dba2c690a63b589aa550953e148854616d9eca54e877608395452c6c10e1819f16071849e0c1955a1e59efe523904604386064f2955253a95124329f166188e62799852216d905e2c69ee254f4b1b46791a62c6954222b8c7a285953a) (ReplayFast.packedGroup 6 0x3e5d85a1da9b013e2cc623d54f7f2789bc13ddc43a6724f5b45091d289991ad3d5c01e2b1a526436843d3d2d7226334e2f8ef883623a8c55361dae2697842e6cc46471ef9c6620c463f18f960a5b286465af463f361863e5c54d8759386425914c7735990a9250cdb270890e67f4474f2238d622489de625082b61d39e9d301cdb290090752e7ca7687d4b738ec8eed277d5c2309958126ac5ea17d951115fe3f66ce42e30b89b0a6c68cde6c742e30b88ce63389b290b8c9aa6c3414b10a993a24f9a4500ac02a16785a605294de4d595de54c85ea0b8867a0aba50a74d82fe1cba45a91b82c22988f5a52ba54e57942e300a9572052ddea169859e052867a0ab82f60bf89de05d8b9e2dca46e0b89472515947e0de94490b8c5a619e82ae0bf8b7291b82e2169867a0ab82fe2dca46e9168cca30c81761678c0615f94e252c9e960d483fe668457f91b867a0ab82f60b0859e3e58db2529857e7ed4c0757894aa0de95d12dcd25293f80de2dc4b9f0098ee27eb96f293f457f54a85ea53542e3169953654b948a54a83ae0b88176840414b1699dea9569b3683882525688db2279802638093c60528f8a40d8f7619790e243d9d2641fa4f27bb9bca50b8c6a8eb94290decc760ff96c21969e0d0b8e45a00a82e215f93424cc88ae0de42e35159d4a5198e020ff82e115fe45a36c90364388f9615f951d253ca8a24aa05232786b20568e4e38f88064b29969052d3c66cd814a838467f6bf995224f9b2117bc4426cc444b10a9a41101d9ae6648452663402b112802a1358e1e19f867a91b86ee150894e16785ee44f8d9a38b9bc63d2840669d494f167867a0ab82f6298872e840a46e916800a3d6467f253867e2e7494f1678d8519dcb4212b444b19d867e59d82ae19e802a13589d2494a50674c82f60bf85f236a8c22253a3ce297911e562929a44691164a183fe3588f7e751814611246771678e1e150867659d82ae19e802a13585ee44f8e2e73e911a7eb92524139d320bd9df64158fd68e88a5e22388ca23588b21b7933e4ce934220c9dde33e9ae119dd6760ab867a00a84d62748a76494867694182f60bf8daa25382c2562865a3014e2f3588d6e5364a1f83d86374d88c9d00ac59e00a436737d9d3d00ac5a600a8e1e15083627448746025c076949402b16983662878e1e44f8fd2025867a1508a7615a863600aa46e84086c61bba052327974a3028d0e44197764448e2e51d944e3f6947d18dce1e150863683d8c9e05a8bd28cc81262a182621059efa1c1a25225b463738783662878f5644f8fd202585420ab867a2ab9d361b19e362988d1633e8d0e814885e04f863605a899a22c97763699465025ce1e0259f7d44fc60217c94b9448c13240851078ee8e2a5788d6653851036f889068bf8d2e2eb9f8d361e0e29568f4236150ff10c9a5d3d0c6023d04ac383d9ce2327436716785a62e782ae19e8e1e150910237381521cb859a7268ac2792836643f5103387854219ea2612e7c59e2e7437f14e837d43fcc9e83d81264d884168fa8cb28a94b9f1698b9d43ac25e44050df6f89ba13f2cc227a64fbb5a892c13dde1163f2941d0a6d4fe50d829a5734f633d88ece5394df37659bca55741c7071830e3ee464f3dd950e19394452e7cd865688df20c3943e2e7940d37cd34e4d48df24c850bb27a9f05219d52a2319519132ca7636f84ca2199472234945d2d0c1b22d045ef54d935a17b94e1411c30e4f9466f8fc9d8e137466319b866140dc9f6786420f2e3820e67396fd40cd4b65094fb34c5925a0c38fb140ac7d66014f533d49531408d0de1044d073399ad11ced816604893e5e640eb03a873919bcd064aa866619b46634b792ba19892cd3e0d50e54d8f825384fdb4078b3d3f5df1e4924fd33d29525195c65659286565b186625bf4fcb197a369122c486122a4410dec65a46e420f0de90ee199820e78c912d3eed41250e941a0839445341c66a19b4b672949e7e2d9903132ec65e80b43170c58cba341431749883164ff45ef37f85ed3ecc3224ac4b3329ba021252cb320c39d7e51145ef17b89493e5e10205d89e636c8b8e37a99ce438857e5024f8b4c79352279a275195cf8a58f86565ad4f8b1939b513a6ce9a51b45c30d2917a1709ab13d6ca1e91d9971025d5723d6809617b8d667a9a5592e7cb9e359a2ae4f14f8390395e138bce2e51441cb0728f7b16a9321072ce2e4d5934a4ca8f964cc40df9418b8e3de92924d295ce27d99ce03794a207295993decb8e05d86762798e0236c99ce37a90e2749857e7bb958a0c8977207293410ebd3320eb95253ddc65e19494193d8cece521865a5434f5b4d6a05a4ca4f574a8929a49ea48281592713d4d5e654294de75f93553d2d52e54c953652e8f433599ea53b3cece192866654d4ecf522865252c4e9b57395ca53f94a213293493a4ce4e1b14e6321f88821cf9ced361c0964ca49db2769e1135cd7266634d074c6966932ec30e4ad43170c5936919bd2c6))))) (q (q (ReplayFast.packedGroup 6 0xdec4fe657418321d8126043837a2658a2e05b8fae060437b150801e04988764d8931205a82de0de82d602d884e002437b04389510b1c6c20168dd5096c0da3918541036c05a04385421b080da0968a8a39d8d968fa425b036810e09f40db1b0805a03685421ae96221b082c62a29d5e39d89a28fa9cf609685a665e86da26042c715086ba1b0800a096a3ea39d8a3e0b19d366cd42c715086c21ae800a096a3ea39d8a3e6cd901a0be425b2339b35016c10e31786c23928e7239a941613782c62fba0ee8c893121fc8c5a2389ec23e784d67b5800a4d2825a0de978e016897d0b1c47a1378c5e505934a0b1837b0d4946d0b1c10e11e9d120de82c6317941639a8e721b085da624859213593f2096851e35aa0e111ec37a1378c5e39a8e7204386ba00285a6588847a164898292a437b1378c5e037e43650595c2549934a5739d7e53fa10205d95c60de94a2169a46e037946d137c10e1b484de0029d11137c6d2135810e00a8c5e39a8e7239286c26ed84de2fba2321fc8c5a776802204c9ed62ca86ba00283b212c8cbe1ce8aa625f44df1b586d2043a07600a84de31794161b0816a1c486ba00296221b680b63d899791b6d5a219399791b5c6c262446d33178e7239a847a04386c21bc85921fc989111ed3fa8dd42c731794161b0a07604385da560951a00a84de53c84ba11e844e8789592194a1926d582c6263942911ed51a88c847a525464b86b98a5171da8a6a78f7268145036549aba3fe9afd09dc276467900e47044cb37383460d386960ab859911ec3fe68e44270d28342814427709d86c209d847a505834a0d084ca6729a5e140842683c9b3d132c34e6b0447b15082770d28342327847a4608aee5bda37e09d447b11e834a0d086be374447b464918217a834a0d0834e327847a698999a1408e9269d447b0d2834211e85c681c447b0d39aad11cc01e2f88b6279f8af634e8e7d0a2caba7684263007819e37e8046160905d07fca3a1d7416774480960d8404300e82920c993c6941954e90d95da7429fea44b94d63ea85aa51c80b642294a500ed3c6007802a54095d2575a40e535803a1928dfe17c854236e89e6473934e44290aa1358d5294180420ea9d5a6f695da02084c9010d5d6317958630ba1e500ed4a6852943a4d385aa02da2e900bc5ea864401f007a4d647297da45b8fd200e401f93591ca478802a47789e62b88ac6463801e00b8c6246b80424749bca41d901e7a3a38645d9185010c28a22288fa00ed1420c8916500bc02e0a286d21b68ae22b18041007c28a00786d600ea096058977e35340432a18e2d00bc166469802e45f81fe472828a1b5a33a11c914500bc47a05991ca0988a12010802e1f0426328488f2472828a098a2d247b832a45281ae1f0426328491ca280828a1b6826269e9dde21e8d6292f487b47288e6279887a2238ab241c9d1667a9222709922d098ca120a28ca6059847a2dc8c6a28091ca2398aea2b18d921b4826247a9bbe5db864240a4a134728a0227988f22848c6a2b591ae4749f5a33a4ad7472847a45a4a13472847a0598c12284802e010c32a455402f0a2801e010803a00b81ae8589201284cc1221e816611e8efa2b188f22b88c522808aea364828a2b58a1206b88f62ee91fa858930a35891f1284c47a05991ca2398a023be8ac623c8ae23148aea364a4be279887a2238ab241c9d163589d426f39226307832a4534a0323c91ca11e923a49192362748a024909bca41c9d166869231280d1ca454828a1f081ae47f48f3477828a07f88ea21e8c6a1b59f9611e801e010803a00b91e278f89da47a48e711e8a6e29d923d07fc1fe098c47a007804200e802e478a4e247741ff059847a3be847a2ba8ac63649b3d059d1ca28081fe0598c2247441672b8847a07f8ac63158aea3649b2e0598ae200e8af211e81fe2b18c560988ee628484120079212043939632742632ba8ac611e8d922b8803a6f39212043841636141672b88ac611e81fe3158a02007803a059816229d828a1b4883a23991de4748fca46a416707f803a00781662b88ac611e8c563d641ff2808ac611e828a0078ae201086d600e802e32181fe7e5826107fcac611e828a00786da2b8803a37c920610481fe0598f8907fc28a1b68df27778c6a7b788f21b4801e47a91de7d991425db883a07f8cfa6334df346a802a13591ea4508df24634c870a286d65eca33a3218d4f9319165280c47a478488b0a286da1b58d4e3d542630598c62098447b85d888a11e84d647a8fd2007803a05891ca00a918e4508a021b486da22388ca6e291ad3f4c28a0078ae201086d600e8ac600b977e009a09631682630988f5537cc8d6280ca2a41b9d26742919511ed1ca222828a007804200e802e47a91de78f91a636c89e629b832a45081ae321a46e678974e11e9195222c01e010803a00ba4fa78f91ca4698a6e3f491de279828a1b686d60ca91425df81ae5ec9d6222291d237c91aa31a8a013f4e4fa86f4f4b3d29ae1) (ReplayFast.packedGroup 1 0x2a287125a285161e4425b1b099c9060c2c603688762b782de15c40db01680da10f80da016810e1b09f2e6729d720de40db036825a06082c5)) (ReplayFast.packedGroup 0 0x36c25a06082c6036805a04385420b786c2726908e3528e76)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(2,55673513),(7,195),(9,34020360849),(10,50687585),(11,8735306836506),(13,42803341),(14,8882980374233659),(16,2217090332776114974233),(21,58556597),(22,16524537594557),(32,50680372),(34,6803594789076628),(37,16243074091653),(40,2272956331817728807556),(42,13693943545875974),(44,8422835583794838),(45,13286391234193),(46,2272956331814239162006),(50,13766481694729),(54,8458294028224565),(55,8918164766539360),(58,8177645701649031),(61,4403303646150344340),(63,8918855859934362),(64,13768093671561),(65,9024756740364988),(66,26887659657),(67,96949),(68,2678965453724169),(70,7009926146103710212),(77,32131618447),(79,14318928742480),(80,7224499296082059),(82,3536813637321914893),(84,17548072537759),(85,59853449),(89,12943465468069),(90,53551245),(92,4511425704497863851),(94,4265084945980945),(95,16588423123601),(97,66975412),(101,14317177346187),(104,29979923596),(109,6168419049741956),(111,3735818307338051204),(112,25546276484),(113,615269366113904258250485801),(114,33873481752),(115,58550948),(120,19095687185),(122,12938356226065),(127,17280318675652),(131,1680945804405505023529),(134,1182624552886484941225617),(140,14816682486278163),(143,14592735267477),(144,31856872077),(145,4511953607512106637),(146,12599998097555),(148,81040),(151,16797136145029),(152,1690801019808103863428),(153,8536936703509),(155,3843905110712587398),(157,92323),(159,55666837),(161,28367202948),(162,16524812590254),(163,16588409739397),(166,4582071647706576437),(167,25275996298),(169,27425315465),(172,8596276664101412),(178,3754291133480246404),(183,53552781),(184,16386971770993),(185,17624986626133),(188,21381065870),(189,25543128214),(190,25543128206),(191,25543126158),(192,13078081645710),(193,1894048284620626441),(194,12942122240038),(196,50412688),(197,33864360060),(204,10280715587439108),(205,3842322986454537),(206,1034912703362023575055),(213,11759150178276366),(216,24203315844),(217,4477019979292237),(218,30645766788),(219,31320001156),(220,30648912516),(223,7614488510817957),(225,1164166402237867499014),(226,7331287750703121),(227,8175373521340552),(231,5912987796056060433),(232,17624045013133),(233,6697561039654559),(234,3699754734366028405),(235,73786),(236,15829951401606),(237,15829952974470),(240,16792828319860),(241,1034912703361480397316),(248,31320526473),(257,6696735331081764),(258,45700746),(259,61430955),(260,31452649098),(261,61429386),(262,31855302282),(264,3429362083113761852),(265,49366668),(273,13010573009550),(274,13079533877773),(278,12942114310664),(280,4264468891607095),(281,53560973),(284,1211263790721767379663010),(285,4566454199212137643),(290,8984614079909535),(293,62740111),(294,15968196171880),(295,55624281),(303,1197068786651004311268002),(304,17686852877973),(305,28096404105),(306,34273576607),(307,6802631100274821),(308,8813030826404499),(309,55673428),(310,24474904210),(312,16654588274322),(313,31588443803),(314,32528492178),(316,31862131341),(320,2143359407663554547788),(321,6626366579560997),(322,8597929985124405),(326,10915891057026070),(328,33885880380),(332,32932980379),(335,98493),(336,129213),(337,16791892478100),(341,25410480786),(342,32932974757),(343,17626208774837),(344,7755433906367141),(345,34291417277),(349,58038973),(350,21318889915926),(351,17624190787697),(367,4186038427002631731),(368,1755833527432259595817),(369,571710386731345735981749257),(370,17419644021429),(371,6767377869733435),(372,4406370307436085),(373,22586137225),(379,34421635597),(382,55404723),(385,14179207291023),(386,27971623559),(387,12674016471191592),(388,50690612),(390,98321),(394,7084107420476039),(396,25817603135),(397,16243075139725),(399,8950048045432378),(401,2171499380150898100378),(402,8317003684153386),(403,17479216168507),(405,12530340118591),(408,4582072755561725456),(411,4620602808131479731),(412,25951499304),(413,2198591449457446429316),(415,8600956053803093),(419,24607800986),(420,16520376848465),(425,31855302285),(428,29979923620),(437,13288270809228),(441,529828845200978394488836),(442,22279225379337),(443,25547069087),(444,4566244124846549131),(446,16798344123028),(447,16796193466501),(448,7226081863346308),(450,3877714062514761),(451,3754289208930147460),(453,15696547383940),(454,31865277069),(455,2226460392798282130060),(459,49888915),(465,24204103845),(467,421482916497731359020322951705),(468,15969947823752),(469,14321487258247),(476,572496741619840273648708),(477,4602589859456320674),(478,5912387943879447048),(479,2183901752283402777),(480,25197109),(482,14389802781321),(485,21247107213),(486,34409105548),(489,15970888681608),(492,6838846670838916),(497,1145039491980287370429602),(499,16108059989642),(504,617715976588561605152034466),(506,5984763572326273548),(508,62215818),(510,2310120247737570400922),(526,16245767637132),(527,4259152724754768524),(529,32125834919),(531,7507628783386257),(533,11759150178276422),(534,28507712141),(535,8811377792983181),(536,11759150042745870),(537,16520080302650),(539,16451776092296),(540,4566453168409228433),(541,61429389),(543,14321487285390),(544,16383207117966),(545,16383207115918),(548,17626200897700),(563,25546276491),(566,8527698952273550),(568,17209454072986),(580,16868134976171),(581,8458914655447184),(582,4331843912084823175),(585,25854790888985),(587,16317441463973),(592,23450420048469),(593,11969020535539732),(594,4582071647840528921),(595,1215985543515443997785233),(598,2183901751477031449),(599,34017225417),(600,15147331848340),(601,6415532253543952),(602,16796599290004),(603,16797136160916),(604,7259957204163206),(606,4475091667943983),(607,8812409392309419),(608,17479216185407),(610,13378666921752635),(611,25954172462),(618,50362933),(621,14179607584389),(622,2365748391472712939570),(629,17624057346212),(630,8744182537301),(631,32265788000),(636,6839054574894724),(641,14251951205521),(643,2374738492431379021457),(645,2183725623458164249),(646,1197068967218921337354402),(647,31724756132),(648,17338545259061),(649,8954172278073887),(650,47270111824),(670,14175569232465),(676,8315765930383413),(680,3500750621911618697),(684,24202299093072),(685,7011619336587609122),(688,16243072508036),(704,8495681051632267),(705,2292234979666317849),(707,27567399557),(710,4477021458577493),(716,4265433515731536),(719,13238068087908889),(720,6168417304649348),(722,1792762621682010100868),(723,7660278695564446758),(725,17487962428086),(729,313806874611303352174091506820),(731,8915898636247692),(737,16796193483397),(740,3970782161138707109),(742,612852041217945619853317274),(743,2292234779155800126),(748,4367733621030212258),(751,16524007526565),(752,9024614859627691),(753,32273436840),(754,17692233142440),(755,8811238468959898),(756,37821063),(758,6597218146119605291),(759,7516304245514867754),(768,61164173),(769,24275053769301),(771,3626842835252187268130),(774,66665598),(780,22992986767),(791,33885903564),(793,24474904229),(797,2256100637999921205),(802,8460705126259886),(804,2291987044768715311),(805,4620603911939643018),(807,31724754084),(814,2292234984098654751),(816,17487022115502),(817,16731107859630),(818,17487022103726),(819,32123737738),(833,8175708781453884),(845,32932973188),(847,17351061129396),(849,4602237942708659886),(860,6414985181030950),(861,16593392058001),(865,34421700778),(867,15765402380948),(869,47262347),(870,33887201460),(872,8883330574543013),(873,16383207119558),(874,4405824854203963),(875,31182898824),(877,276164971490760289780518946),(884,34409108644),(885,34421688460),(887,50497644648),(889,17415074572453),(891,3887010409665836392521),(894,6838846670840452),(901,17556413734078),(906,26130208839740),(909,17620133003855),(920,2347067285604872574606),(926,17626207213756),(930,55636569),(933,26267917806654),(934,8954172292026464),(935,26267917540414),(936,34558303981),(944,17626477227246),(945,17626477227198),(946,17626477223102),(947,34136948279),(948,17557085609150),(959,4511425704496542861),(960,7081983121665035268),(961,7155734524663464994),(962,276136600307031751799606276),(963,30645766797),(964,25855600683096),(965,2039504470084979726),(966,25411275405),(969,5280754788997532676),(970,5857215541300956164),(971,62212745),(972,207631),(973,7473132545280558),(974,201493),(975,28506688165),(976,8744182530613),(977,215833),(978,34409108620),(979,4511953607518947994),(980,17488617760892),(984,34139102271),(985,30645766793),(986,6697079466695815),(987,32122949261),(988,3699591022661129),(989,34402785853),(990,25951490072),(991,47270107721),(992,8949361647614561),(993,217903),(995,31316855437),(996,4602589856089602210),(997,8316999112381001),(998,11702210941977),(1000,211767),(1001,5606774698519843866),(1002,215863),(1003,15147331820165),(1004,32253747312),(1005,211771),(1006,4582705660058685449),(1007,12529940123279),(1008,17626457265823),(1009,58133347387),(1011,213837),(1015,1044117357796921472559),(1017,222017),(1018,21244213821),(1020,32273436837),(1021,16796194523781),(1023,22995357327),(1024,32273978056),(1025,7588219999861902358),(1026,4475091667938863),(1027,42779201),(1028,215881),(1029,217929),(1031,215929),(1032,4006951485453448330),(1033,211791),(1035,217935),(1036,7508379984760862),(1037,13237654829421081),(1038,61429403),(1040,17626462255263),(1041,14034904848415),(1042,8988395661241998),(1044,62740109),(1046,2183901755377496144),(1047,23932512403),(1048,34421962916),(1049,25854793257527),(1050,24472538767),(1055,220001),(1056,17555867385489),(1057,17555863730335),(1058,10915890115400217),(1059,32930621074),(1060,6697421582707332),(1061,1792762938340823075972),(1062,4277589541349825160),(1063,28642218644),(1064,6505733887642307588),(1065,17557486935697),(1066,2256100638004920892),(1067,16795894581781),(1068,14316640475275),(1070,24206058496025),(1073,217969),(1074,50405440),(1076,17350255016613),(1077,2236405538076710489250),(1079,15147331840165),(1082,4403268461775637138),(1083,26267915415087),(1087,34404358669),(1088,2365533029099117038225),(1090,4406377427793979),(1091,27955369608),(1096,4006951485453448335),(1097,17626478013678),(1132,32409246288),(1133,4620674625356528802),(1142,8988604109504145),(1149,2226585613083045338250),(1154,4294759441364491396),(1157,6837817086647940),(1158,2217904083270107237518),(1159,7261746448605754),(1162,33885903591),(1171,22590070824),(1173,7046782918078473),(1175,13763254178313),(1193,27955371141),(1199,8918440048153236),(1205,2051487103508289498246),(1206,17555861104815),(1208,16314620021413),(1209,4330505730185798208),(1211,8988604113436305),(1213,16524007542981),(1215,53549703),(1216,13378667734673980),(1219,33885641449),(1220,104107),(1239,3501596492101919364),(1240,45700749),(1241,17549286530704),(1243,26491572901),(1245,31860279949),(1246,16386434642598),(1250,8948392313233929),(1251,9024610562558596),(1252,6415529971842584),(1253,15693992249988),(1255,13768098654857),(1258,24460979736),(1259,4477021460683864),(1262,34124382785),(1264,2183901752283927062),(1265,32253730913),(1267,5005812439456777),(1269,3607952854056443913),(1270,24453087798),(1272,17349573925400),(1274,26267918560815),(1276,108633),(1277,23380216818196),(1278,31859231381),(1280,11980184308365),(1281,33886689996),(1285,34007775796),(1310,8878992109140007),(1312,8175708781978172),(1316,4265433113081929),(1345,25461306),(1361,55617600),(1372,33864349793),(1374,14183622296145),(1383,16520352670281),(1384,41468474),(1402,8988539551313567),(1403,3699788614818142854),(1404,8495820638098089),(1405,4638616453147361936),(1407,17624045018276),(1408,34421626405),(1409,12530340134463),(1412,4367980190407951522),(1414,4620072972760415279),(1415,8493823476189841),(1416,34291942078),(1417,4620675452545362085),(1419,16035036089990),(1420,66134140),(1424,31733938340),(1430,8458289313798686),(1433,2217814681019461767318),(1435,3572702457211719815),(1436,8949360853286440),(1441,17276559788172),(1442,16240656590868),(1443,17626207213791),(1444,15828877396617),(1446,24474904235),(1447,23395353134),(1449,4602555293816155807),(1454,8949360842277439),(1460,2346201392622937601567),(1461,8988453895183406),(1462,2273262788112289967247),(1463,8949360842293311),(1464,4439931887864602281),(1465,14045251968653),(1466,6020791612624900655),(1469,17350255041204),(1470,8880504728508980),(1478,8953350879502959),(1479,8458018987737105),(1482,4582419226525726255),(1483,4186672297880359484),(1484,4619862287038059068),(1486,14250474810513),(1487,34141723711),(1488,27417975433),(1489,28642218677),(1490,14179603651209),(1493,33885114060),(1495,17349573925472),(1497,2183407864999603737),(1498,13219680297102),(1501,8175715633625129),(1503,14252498304657),(1505,16383072353937),(1506,5660923447164556314),(1509,31853726349),(1512,15965241806889),(1513,29703875726),(1514,8988677133917858),(1515,16447353732758),(1518,8811378313599627),(1519,8988393650863758),(1520,9024755113737870),(1523,8988393649815182),(1524,583823376988146763292809769),(1528,8386822136166447),(1529,17626205091995),(1530,21380014731),(1531,4259152931316112005),(1535,4403832707852853864),(1537,2292234987869616190),(1538,8386822673037359),(1549,11429480550953),(1551,1755833668441002243592),(1562,4186249528665739836),(1568,17350253701299),(1572,34404386956),(1586,34279874207),(1588,17546997218948),(1596,8248834508279973),(1598,12942094399023),(1599,3429362083382720559),(1600,1211282344353003178647202),(1601,16245767616140),(1604,8390120671074351),(1606,17280317884556),(1609,16042559885449),(1611,2273154701721228365991),(1613,16589230792337),(1615,17555867406990),(1619,14872049166469),(1622,16383069216415),(1624,16034633436815),(1625,8495405234754184),(1626,8601302889474189),(1629,955710432119877588556940),(1634,9023988857596467),(1637,17478126174783),(1641,29167006862),(1652,2328621563323759043738),(1653,25547327118),(1655,4566173758381432973),(1663,12392904609957),(1664,6626366581143599),(1666,2292126543291644975),(1667,16317849112744),(1672,12955628208951855),(1677,9059939213194382),(1689,31993716387),(1690,22962928652814),(1691,620176450224264432103019170),(1692,6696314800198183),(1696,31853726340),(1705,8601230931712085),(1709,25412063397),(1721,8390129542029886),(1724,32122162831),(1741,44121128),(1745,2143251675183973431355),(1746,2217905035173101117500),(1756,6169038598510728),(1758,1192272685755571589163061),(1759,6626091433228329),(1762,8915967357323404),(1763,31507009),(1765,31989778062),(1766,17350254516948),(1769,4403829684195877429),(1772,41756302),(1773,32274501324),(1778,24204447887437),(1780,22183746186),(1781,17557083487415),(1782,4600510672747176580),(1783,8811378329066123),(1784,51734693),(1785,25854794034713),(1786,32241664577),(1787,13213492346905),(1788,64309897),(1789,25199165),(1790,4566173758384342178),(1791,16868545252552),(1792,62740106),(1793,25543124622),(1796,8988599809293969),(1798,53575756),(1799,17626187254404),(1800,213845),(1801,7984500742729),(1802,8425243860378778),(1803,27425315460),(1804,8318657665518213),(1805,24202298040397),(1806,16524806543015),(1807,22624979182153),(1808,50617154620),(1809,31855302287),(1810,4331669436036655816),(1812,4620673727434933407),(1813,51728549),(1814,1097585026463819270525060),(1815,17693180526783),(1816,27432946341),(1817,8354875116201114),(1818,7331287482267665),(1819,64311461),(1820,16317162541221),(1821,24203315853),(1822,30651271829),(1824,17349582640293),(1825,26267918594622),(1826,17349583166180),(1827,8736113980983),(1828,16524545215656),(1829,16933634019990),(1830,32527967890),(1831,7085755747341444),(1832,4566455298993501326),(1833,24198325389),(1834,24206191245),(1835,47266868),(1836,8178677569393288),(1837,4511953607518925965),(1838,16243342526526),(1839,32273978024),(1840,16524545202344),(1841,9024610562560165),(1842,6768549334431375),(1843,7259960828305030),(1844,16868142848189),(1845,62215821),(1846,16868545252520),(1847,4511425704483954829),(1849,27419548298),(1850,17626477194911),(1856,4265431905122384),(1857,4620675245452675272),(1858,51304494647),(1860,31856873637),(1861,213885),(1862,2292129434739424793),(1864,17557486934716),(1865,211839),(1866,11759152459977801),(1867,14315835168901),(1869,25952075418),(1870,6836922120737924),(1875,16797136956100),(1876,17349582640361),(1878,32805067465),(1879,16797136956052),(1880,14252096437905),(1881,37558921),(1882,34289608370),(1883,8744182524478),(1884,27427678861),(1885,8989294401258658),(1887,8735306836505),(1888,31320002725),(1890,1145039690876508902609570),(1892,14252499091089),(1893,24204447889481),(1894,13237654154154551),(1895,25854794588745),(1899,47802420),(1901,2292092597885236783),(1902,8989020060222626),(1904,6626366560434223),(1905,2207815068129582718086),(1906,14041762306697),(1907,26267918560799),(1909,4511425704498375309),(1911,16593392080073),(1912,8606205913668),(1916,27835835019),(1919,8989358008655519),(1922,5912987796190301192),(1925,9024618898758332),(1927,9024618900871373),(1929,4566244057062393994),(1931,17557486927023),(1933,31859496607),(1934,19364385929),(1936,24204891813),(1937,5984586550283639308),(1938,33886691565),(1940,6677217972756),(1941,25854790905911),(1942,17345812687424),(1943,4476815299096638),(1944,50412640),(1946,17557486919327),(1947,4566174034208326818),(1948,17418838702235),(1950,8318657934755985),(1951,8918925657080994),(1953,12956179180864073),(1954,8953350884220480),(1956,2310084218940549589171),(1958,4265088844609609),(1959,298847063504384990979989998614),(1960,10915478740159513),(1961,4477021460677180),(1962,32677941928),(1963,3898336713567707784),(1964,11564236477062),(1965,13755324074554),(1966,5984586550283639364),(1967,8177645567419016),(1969,27417975428),(1970,16588827087505),(1971,11765270238502474),(1972,17350254516970),(1974,26873221656),(1979,26267917808238),(1980,8598475708082700),(1981,2337357418841753601169),(1982,20036262538),(1983,25815449643),(1985,24206058500176),(1986,612804715951486085588665498),(1988,17557083483807),(1989,98462),(1990,16245767637147),(1992,33201667738),(1993,14038138165892),(1995,16241731913778),(1997,16455824417484),(1998,13237654147853849),(1999,16524814698700),(2000,181071),(2001,28507736741),(2002,55667892),(2003,25854782762537),(2004,22967089928777),(2005,22994559117),(2008,16383207118025),(2009,19364911748),(2010,62215823),(2011,2328621563735804318860),(2012,14321480180360),(2013,30648912523),(2016,31852927625),(2017,26887657097),(2019,30648912525),(2022,9024756338229935),(2023,24203315849),(2024,1324406191591051335315990),(2025,7331287751751697),(2027,47259700),(2028,32123737741),(2030,17349582608037),(2031,32122949258),(2032,33855423041),(2033,17626204326588),(2038,17557084275375),(2039,9024755802143919),(2040,14594463795733),(2041,4620602260527876796),(2043,4476745910108752),(2045,26267917517371),(2047,32930615461),(2048,2356309657270708686985),(2049,31853726345),(2050,17418427662989),(2051,17615019597327),(2052,16243347245118),(2054,17418436313741),(2055,62741675),(2056,4265433515735120),(2057,64309909),(2058,14316377285260),(2062,31856872068),(2064,32930613892),(2065,27425327757),(2066,16792829892724),(2068,25277581452),(2073,17556546639550),(2075,1116400651202086797124230),(2076,13081978161214),(2077,32677944012),(2080,7049397632553526),(2081,8811378326978195),(2082,13287198375569),(2084,34139075191),(2086,13286388872337),(2087,32140284584),(2090,6625946055496231),(2091,14247790450827),(2092,55650955),(2094,13766483055238),(2095,9024618896923324),(2096,15968194599016),(2097,15965778661437),(2098,15968196184168),(2099,66125435),(2100,13766481682953),(2101,16524007557193),(2102,17416687291012),(2104,81016),(2105,26267918565943),(2106,16524545464485),(2107,16524537583269),(2109,31724750988),(2112,25952075406),(2114,24202299088457),(2115,31328406153),(2116,37782041),(2118,34426678943),(2119,14252496207505),(2121,16447352950406),(2122,45693998),(2125,17551302418065),(2126,24607800974),(2127,17338547094041),(2128,66141308),(2129,62995568),(2131,15829951401609),(2132,61164169),(2135,31320526470),(2136,98335),(2138,5916930096207273545),(2139,17692776320168),(2143,17692776288423),(2145,32930613901),(2147,29979920524),(2150,8598481078889020),(2152,4620604874010218661),(2153,16244152551492),(2154,31602348200),(2155,16244147783693),(2156,19352814104),(2157,4204722221812357253),(2158,32401315944),(2160,12392500368516),(2162,4602519490029769378),(2163,2292234987869616216),(2166,4566455164511287461),(2168,34291942063),(2170,4331843775197945998),(2178,34404333103),(2179,16386692306598),(2180,31322360469),(2181,8388202044415633),(2182,15902170780814),(2183,17350255041236),(2185,2328621563667356427418),(2186,26130208823861),(2187,24202298039885),(2188,62217387),(2189,2291987043023354927),(2190,16317309627028),(2191,6697629893874318),(2192,8987161398162573),(2194,33887213268),(2196,33887213236),(2198,8811378329081498),(2199,53304491),(2202,31856872085),(2203,31859758735),(2204,30645766805),(2206,8989227832695505),(2207,17623356334633),(2208,32273420451),(2209,32273436835),(2210,2051487103507484191878),(2211,2356526148842069253794),(2213,8988599809297550),(2214,16524545215688),(2216,3844293517493483153),(2217,17557083483823),(2218,16237697455636),(2220,4273677879862145104),(2221,4566279105339288226),(2222,2183407450398947383),(2224,17557084270255),(2225,4406377430949941),(2227,24202517129),(2228,33311),(2233,2356327461936969899682),(2235,14320673301132),(2236,26130208842293),(2238,8813030684322482),(2239,8495679036007052),(2241,16802415165),(2243,17212540022453),(2247,17349582637219),(2248,62215835),(2250,28493292685),(2252,38609037),(2253,15829951401615),(2255,17557487739597),(2256,12956179180855337),(2257,7367369375949453),(2258,24184390205),(2264,24203315861),(2265,9058976868408456),(2268,5987719060522049101),(2269,8600133716494996),(2270,4511425704498371204),(2275,2356363878522562372770),(2277,8495335842613384),(2278,11358212528261),(2280,23380216818244),(2281,16383207119502),(2283,16383072362129),(2285,8918235100058308),(2288,8883330581113012),(2289,9058976347293836),(2290,9023792653376197),(2291,26130208047675),(2292,24199899780),(2293,9024756742478037),(2294,65887403),(2297,26887408265),(2298,65885834),(2299,17557486923423),(2302,45700751),(2303,31320001161),(2306,17418833472196),(2307,4406374602403381),(2308,28507685469),(2309,21247109770),(2310,12519845161523),(2311,14179604701327),(2317,34291942047),(2320,17555458440846),(2322,8602973934139),(2323,4477021043056154),(2325,21380013195),(2327,33730407566),(2331,24607800977),(2332,34288004767),(2334,917894696594267584400516),(2337,3842321375841801),(2342,2183901753897950761),(2344,13766487249542),(2348,73793),(2349,17349179185317),(2352,9024618093459611),(2354,17626459618958),(2355,8386960789421713),(2359,8385307085921804),(2367,44113960),(2369,62988400),(2372,44124821),(2374,16173550358155),(2376,47270537),(2377,31724754060),(2378,50157199),(2380,8175701650066953),(2382,17418832677012),(2390,34132786273),(2394,11770663341188)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29203,get4 s29203 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29203 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28fa10219e82ae2b186d6043827616689be3718ad6009816a2f49f6625c807a1d64ad700a80dd2b2c6d68409d6674d82ce2988a3e043802a71d86c2726908e1618ad239da01a72497a251b4ac71b580b605a86821cb86c20438aca2b19c9a4238e0e7874acb1b58aa602d816a15d810e09d89f201c807a71d86c239a996a10fc43e1354ac71b58aa6043827627c807271d86c2505968a7cb84fe6724aa704382764d8887604989f202d8ace7be800e2a980891b5c10e1b59c56744847b8d89ffe1d1a53a135847a6a946d71b086d62a88dd52a9cffe84083b12a8de3627dc68288c48478cc9ca50ccc0b6287825767f8165086cf260cc41bf21183de347403b0ad803a06f821a5728df6095934a50d89f616a946e2a894fe19a9d1a75b9e5e35484d62e59d5a55a4aa3167825506fc256822859e16a8e99007c01e06f4a9f0078b65286c01e28649f300789f128bc01e8b9471f007871d289c01e42547e300787e1213c01e2134a1300799dd280c01e69b47770078775276c01e2d2498f0079c51262c01e91e495f0079975254c01e640494300795ed249c01e8e348f30079611239c01e46d488b0079e6d21ec01e2a8486f0078f91212c01e8a847c7007a2b51f0c01e74e47b300792151d6c01e1f1474f0079bd912fc01e12f4727007a28d1b9c01e7bd46cf007a1c919cc01e7c246670078df9170c01e1ec457b0078bb10eac01e79f426f007826d0e9c01e76e43830079d750cbc01e6fe42db0078af5011c01e0114257095821a4d294d275f9525095d34a534801e08695ca09d8d662cf860253f90e67458e2a8bc8c0a570890609594364d79d360579905095c9f632e952500ec2b600e802a3d4821a00a8f4276b403b007802a09589e60ad821a822803a84782da542918a52194f637e8c820ea93ad0b6c01e095810e0ad821a00e802a82285aa0e9a11e2798db20b6832e2e79c8675b912e135901e5d18f120ea8dfa45c85c2487432f095802a8228f610b6d4ae51e8666685403b0b6a08a00a8db2187a0ce3a5912e3ea803a5429ea216a947900ec01e36c861e8338e9644a9d1626382da00a8a760cb918a53985f2913a3ce00e93022628e320b084d635483aa3028a867568b0253b9d3a32482f206b94f50cbc61e36c89e62e78a763a5912e3ea901e44a9d160438a9e0a4857a6f989267a8908a3578d562d1832e17c86710cbce323058c220cb90061b3875a36d432f1af98010b6e08a00a82da36c86ae076932e45693564588df629d832e3d793264fa912a44c9d164cc85f24c0898a38c84d63548d5e3558c167568f064ce8c7e1c983822e08b4d095c2b6086825600a86e64ca932e4d5931e773912e407874e3548d621359d5a4ce9f4e3de474f00a932e4c79dce44b901e36c89e637846e7289931d095c2b61b99cae0ad957229d821a36c830e09593c630894922c694265d184d5095c2b608695720c3874e335825613585aa6cd8b065a7993650b87c24079be67d390311f0ca7641da10a5d194251d3c02a50646e7086828f3d09571086d5e6573935a0c3801e1b9810e00a8a764799446824828e54d8dfe17c910a42a84d635483aa24a8a86756957652495da241874e22895aa08681ae1c3a45d1d3c6be6e4428f007802a82491e629d85aa37ea11e51f83aa05795aa808a49a22895da0a395751b9c02a3e042b7564958e560933e1f0830e561942a09584d6007802a36c8df621b884e53c94962c180825184257358892229d89f60768c0625090ba4fda3a21d3888e09582b67a789da2c6884a30a86e521bc60231d47c33358ee61f08c2256347c35638cd6317805a6ea85f254647932b2a31d1d7d91a868473b72f84151c4dad266e843a6c646db6c69ad211098bd1b4c01e81b464b10b9a45137d756683443f137843d0f8c22685383e25d58d210acc2b266a45fb2ae8abe10580220ec45db27089a27ab459318085f6555457317396d2594456b92c90c9155d2e65c792e9147d7d642b9791137c3fa624996a0b984d5114d8f6639893e623443f6aa994624f9a8d0c1ca865bd896d060c5fa7a440db17c9631016c452036851e8849c7a0c1843e016810e75c827e155857215a86ba1b083e61cb8252085822a060895e8f5890e06c886e13795c22609ae5137e55a4f1830e3d8961a5044183036851e15581821ae872e137975d15cc30606085a65408c2653c451f0c1800a10f810e0369be294e8541137c30e596a13d0c1c10e036a3627e786c20c180da0438f1a8d8843e0609be201684de1359ab611e44df94e93e111ec47a696864a24f993911ec4327bc4453114818110fc18210f84534cf8c264d3443f0368182016837b043a1868098d3601a837a8aa82c63e6437b34d806a809810e86182c60ae8f9a10c98190c1d95e0ae985d0b1c55a0f3800a34d8016004a0260439312105a3ea022a25239b8de60b588e1096e1ae6ba9a1e6169b1a11481f61da8305070c6ee13381c1036c0da043941653596fa060c05a1b09b31) (ReplayFast.packedGroup 6 0x27086e61ef8eaa3ae830228f86d51efd5ca552893a54946e71ee88ee1d5826e2a38e0a21c86d70b48ae118bc62e549467b2cb9c89133dd624d0426f1ef826e133861611ccaa66b8426f133853e1ef826e1b5938e01d8f4909bc646010847219e86d61ef810e1b98b2e3d29ae2057826e20785e238d951d1b9c10e361467b11c87be19e810e6fd9ae119ec7be11c867a133853d19ee34a6b84473133954a133955a20f84722a384ce1ef86460d09be219e86e6057853e4e346e72db86e65544473133955a11c883f380951111cc4ce55486d62a387be191834220f835a0d786e623b81ae8e987ba5df875626689be09ba0ae2a7426f5df899a1ee9d6223b875604383420568472250826e3cf46e7279955a0109e8a5509eee22b913244d902e41f8a2a2ac954628286e674a953911cca8e0d088ee06ba3a61ee977e1d59e7a11c899a2a7ca9e2b8483f2a39c56516883e2db979679e483f55680427a295427bb88ae44c90c68d046d7133853e2a387be1918bb22ee8a5a38488761b5801220f8e7a2cb836a2f09b8a2408ad682c83ea0b984f66c94ad72ee8bc22a38ad606a8a6266981c12f0cbba1ef8a8e2b581aa2ec8e1221d883e39e880e088483f2968a8e3908d8a210883e3cf4bbb1ef8a8e2ab8e825fc897d2ecd38e00486d52b5ca8e1ef8bc20439e41133c6462b5834213387be3328b83010971a6ce4b4f16a83712b5c342133864623b81ae1ee977e1d58e626ec81422b589c25e944cf1a089f210f84cd1efc7be2d386460718ee52d3c7be2d2c6c202a4b3f2cf959a22995692cfc8d222b95612bdda3a6af843262a4aef1f082f1092c24a1a847bf1918ef519ccace1ef86712b2ca8e715836a3c681fe876414305682d2050464724186462b2815a0884acb24183421918aca1f082221b482f25e59c567c646d3241822205686d12b2c07601a821d1b4dbb247d46471b4864620b890680a86461b4882e2cb89063d982291b4c6462a189061b48826715a2ee3cf46d32b2890606783422b186d12b2c64628f89066f8883a7e39c762af8b222d38d21191caca2bb80166a082ce24d81ae06a89060d08aae715836a1918aba2c88d2234b8b4a1994aef241834206789420649d2e0114acb2bb8aca24183ea3484acb064819e0d08aca2418af62bb8b3e2978b4d2dcd3ba5734b670c993392d8c3264d04b4f06b81aa06789060d09be2440883a1b49f8e0a88aba0bd8b4b3ae8cd12cfc90620cdbe220c4af7064819e2fd8bf22b84af34c983265284aa72a9951217c95552bbc9062bb824274ba0392bbc19206783422b2c35a2b24aeb3bb8f492b8caae8218ad70d08046250808620d4acb2b1804509bc34209b837e4174ac715285264174aa717f85e254c49d31b38d1d25ad42a560831b0c6953d146d12e3ea8519010c94a570934e00a9502574804254a494b1f3954d24ec5e66b847cf6fa95c11e0c84e002463b88384a5146c63a146475f2999c661f3460325a847917ae45601144f756c95b62e29565130d7b65f1841e5e743237898126327429b1c4881e83041cb68a98666d89b6a9219b6d070c56243740ab0fa83e60f383ba16a800a02085a617a9be231984f66ab81c202aa41a54940ab0729ad21af893a02a9a2a6199b6202486ea014876a0c88f2902ac93a6129aca68486ea024856e02a8fed070cc6613d86be070a0e231984f61af81c237989fa3b68ee20a684c1070cde627e89a22a28ee26f882fe0bd872e29790ea8618e4e949884207084962479b490a6c29a193894a6da9eda4d344c331984f613095a254944c338784c117ac3ea16a800a02085a631984f617a860254b878256884c31309be254c8ee2379a53a27ea18639386da5458b8a54a44f76b885ea18089d254c938e2a280121b580761d784f664e842a62249d3809a26a39e953125cc93e64848478388b8e851475f62a842a68e46d71fc8c9515dc42e690450315d9b1911ec20e13541c771b80de9449c5694e84d6071847a0da8abe2cb8876083447b07180de9449c5694e84d600480761fc820f8669aa61109ef1071e512715a53a1b59622037847a1408022004836a7078aba2cb8b223b893f20ec9e72949811e0be84a26cda0e28518cc284a81c66b9820e5b745031b580de9449c560d08e1e1d78e7a3b88166949852601d8f8e6f4816e19987d26cda0e28518b8e1409b211d7c0de9449c5694e84d65e581491b5c0de9449c561af9cc6707854e004807694e8e7a13587f2052e04a866814a7bc41c71358252009a55a27481c6838447b11e859e744447b71b80de79c9d3611e457710b9a4d11ec59e72b84ee7159d1271d8479037c0de094810e1b080de50580266cd805a0d48576672867b7159d1271d875d10fc15e19940df1b5875a15d8ac62a9810e71da43609d86c2037867a1ae872e250884625c8e6a65a882a10f49733d89cb91d6e00a016467b04382760038bd21ae8665037cac61b5802a840867a02ba12658b80de1b0a01a347467b2b29d36)) (q (ReplayFast.packedGroup 6 0x91a17e25080e6141840519dcede3b88c661b08c523b88c860f8859e151a05250182de13a43e31af86c2814807232184c21ac8c5216a83e231d8c96056a41672d8e3e8898c2a83243e31b0859e16a8c523b78cfa3458ee23439b368328c6681484660b79ec60f886760c28f6269c4c9731d8c5e324ce3e8de4c872539cad31dce5a20b8c5d253c6c281484ee1ac8c5231d82de1f4894e0918e3e321494f31486c28148c760b787d200c84ee13086b2142a41609f9cb62538c87061833d31dc4ee1b0a052729850a1b0a05213b9ca63148c7665a800a31fdb360acc3520ac4c77396882e5019c99319c7d20cf4c531b08c9d30ac8466cd4c1f3088a767a694250c5cfea0c548b78f68ed1106cc1e29e88b656640f703d896d0c0e25e1068301307ca7a4a44c170719fb9304e3ea2994c072cba2712fdd4068874bd72fba4b51abe0521ab95467d1800a944814905ce25e8f681712f0d22a8a64b1b2c68dd12ecc12678e4b6f2078169106c41a004a0392dae23228745ef6b885ee6334b53059a0512bdcaf652f45b32bd85b252f4b472259eb92c6cd860908f4916cc08216c802a5344b0b3749f8e3d2470b30287092bdcaf64ca48df23188de23488ae53192725309d925324a0b42f90ce409907e5ba8a0a7654af70c994d12b6d7ea6ec88792b5c0ee199455b0d1855919ccabe19c4ad30d8a05129fc40e32745c72b685c50a5ca7e2c640af0d180ad08cc29608c4a0301d882a05b424724d8245254c10e25449b77ad9521265c07a05848eb116982521ad7b65f1842e5f7483709e8545198c1da834463f7159a8220e46179499bd232745c72b48aba762455b90780ad07bd79e5f1843a5f74143050985207b982114cc38e16b443310c9b0d050c14218f437b616837a609443310e99b50dec43a61242c713a854502bc11e02b8045096c53e003c55a0fa83ce074800e34d806a0439be28618b360d08d5200286ba169892a1508e4639b8de658882c626589a223882f6094a0e2009821608a805a21a888e1f4867226d863a1138c6a100934a260837a61e98e209685c5100dfee956433f00ea0e1074ce6a150400f34d806a004800e0439be2861855a28f8a5e298833e39aa3224348d3a5019e4a20da27a3458cfe24188ea185810e6f886ba0f385a600284a607081d226881e20bf86626bd433f14f8d3628f8a5e70c85320b1855a0f385a60fa86ba34d806a0439be2861a0260cf8af686b8a0210c84026904a030969a51100c43267e87de3e6856e4e9433f34d806a606a026622804a004855a0439be262d86ca6308b0a2b58ade34c8d4262a833e08b83ea0f398be6268a020248b4611384126278bd61008f092b5d0d239598cd280c54e6fc9be2606a48662d49db1258221232e00e645489f55f928e232889e5d84367556955654f954a0d9954126accfa7c48eed07bc1e6606414307b814118fd3ce64345cf33d8d0e280457318f857217386268b496151efc1de39a8e5e1ef489b0619ce9205cb420c447fb20587f9184c58616084a512bc61212b459b37385991efd98a67687be6d7483f2d48b5e12947bf145996d1c9c8ca22e92811b9d57a560889a56646d70439699184c58a12a45772409f850c0dbe221041df077810e18494bd077c6ae14f414364381de62e410709b864605081063aa8eba807853e0c0867a5a9863211c430309b81063ae8646050830214f8eb20d086e633186d62dba03a0cb80162da9c9a15d859a16b46d709b81063ae83020bf85770ab85ad0c0c142807810e09b81063ae83420c0835a19944736b185766ba430309b81063ae81420c0883e71586462cb867a39397960da8a8e1b9825e01f814a51a959655195b654895b252788ae2e385e23f7410709b8646041867a2a38e0a14f8e7e1538471159c87a3d944bf1f0966e011447314f9ae2111c9aa52f85e252e4107050826e1918446041810e18585662a386e639d8ec63318b365898d9d041c26e0418446050826e2db8aa693286326dd444709b8ebe14f9e1611c4143050826e32c8cb61a681aa19183422ab84462cb867a74497aa0e0836a2a384be24c800e25f9dc5111c44609b8cb21a681aa0d08726056815e1b5472709b869a94988ce105444705081aa111414314f834206a826e1a68cb27018646050867a1c988768e6826e0d081aa1a685c10c0c6460c0853e27681423be87bd1c9e5263da8941050c26e3828a8e32d83420508e862cd87260dca18670c9312949414309b8e0a2a3869a06a9c060d08aae2cb832e26389323939d6a05084da25fa23d050c26e3828a8e1a681aa70183422ab835a25f81423da8045276cad616d46d72768a3e297826e1a681aa0d086d52b5e46e0c0c53e0c046d770c85c10c0c26e19183420c08cc61b58ad63ae94a22a78bb21258b6e0cb8b6a2eeddc26b14bb3807990a6b1845e68f4b6f125883d2b5dae22a7dbf6552493b572a30655246d71b587bd20fc34210fa5251b5c6463be430309b88ee06b87ba5df8756) (ReplayFast.packedGroup 6 0x164c5922bd4b1307784d635b8d6a577465b4e693b219693d12b8c25a861a5252b2c2e2010492f3dc9a2520dc87683d4553003853d108c7b26ec400f1508e5639a855209d86ba878800e0378dd6169807227c9af6260864e568401b0d3801a00f8835107c41e10844ef0d0834a32743bf2078c5d086c3d2853409304384ee86999be68787660ef99be6878b120248219222e0f62b097ee05a443310c9acd0e8c3a262e46633a18e7e2228ef50a5cdbe358829677887d624b40cb198924a4a080d20324a333ee8a324c180c64f7401f007920928ccfba4e280d2492414f49f814e54f4a232719769264c0762b2492f36c8b311bcc07627546eb6b2984a6b48f7268446cb5de97c610d979d0a1ca7e046cbfa2f88c9d017c6ca01786ea0468fed0a0c2820218b3a275892a1bc9f450a0c28215282851ead77a5f184425f742870a0854e0a14373344a0ed0a1c282147828624a954617895210a1c10e5f14283948899226987aa2c887a20a182820dca1b6760428301d89a626482820db87a90a0c9a6264a3fe1e7821205a892a24d8a22240892e28c8076861828214784d615a4a3324b8a2229389a628c8992210a03a89a9d1201aa1b61ea492f29389a628c899231488422cb892e05587a924bc10e2cb8ae25ed892e2e99c71314ca22207810e2409f5621a4b4f5ed8ae35de842a5f14a2326989921e8894f854879d1bcca562948a4e26b8a3215a9f1624097ea0bc819e2b8428701f8285107c6f2667843610749130e5a20d1c9c3aa25f46f3108842a10746af560814e4a4441f10898a21079895138e2321fc81325f044df0e88ce26b6843667043a36b3843666d425f1378c5e0e8825e1388d160d2a2321fc801204c89f20888251138c4e21378541138c25e2fb84de3188b2e13844df09784de01686ae0978bee1378c5a2c5a0ee01683a283086f22a88c291bce18e38f8e5a002892a25f46af83b84e11a4c8ce09444df0978bee10584de0048c422758ee2138c3a21e644df043891203786f2002425f137894e09744df25383a21388b2e02a89d67449c6e1378b861ab44df25386920e884de3458f49137c4e225380aa2cb8f660e8822a13780da1c99acd137c4e225380aa1378b2e3d99c560e880da6b39c6a61a92f91c9c72655788d64a144e325384e1036c0da0eb49d74e58371253c692275894e30d8541275c6c20e8989126fca228388d66572494f734810e4fe8b2e7449be24af8c611a4c05a317825f0e8a0523d28b2e0718e5a3938b4e814825e021807e05284d5138c3a2814446f02a81c50e8c3a2018816a0a9846611b93761af86660c2446f0e882a611b83e34dd8dd10e8c46e4bf816a4dd83a2806975650183e21388b263188bee2f98be25bd859e0ec894e4218ede1a48ec26cd816e26789be5e897d201e87a2137494f0e8a01a5d592fe0f89406138816a11b84664dd8b263188bee2f896f616783b21548dd21afa16e0c2845a43597a235d935a4e093864df93aa4dc967288d44e30e8816a4dd846e13880727b19c2e8d98dd11a4d3764219b365f4910d138c3a280694064dd846e0b7894d0f1c76e0f143e3501937611b82de16a80821699d721389b790e8d37611b8c5e0e885aa0029d722a2a23a65a8c5a39389d50e8dcd611b937613086b2730816a0e8820a6ed8c5e4bf83e221680722a28c9622443e3832845a0f8a10230a43e30ec97a24c843a36ed9c92317846e05a83a21a486c64dd8e4e0899f7206b86a60f843a34dd846e1af83a11a4d37605a846e0899ec601e87a61a49cd604f4bf71429cad253c94e16782c5253c5b27268509212c54614285b120cc6be1cb445b116883264882ba609445b212845a0ae9949212d92a0ae982919de19a19d88331078f9919dd9220ae983224f982d11bc75a150440711b9ea10c5e03a20c430b314831639384063b7830a19d97561f4833f0cf82510c2cc521018d0e3b7831639386c23668bf631985aa0c246771b08c521018ede0c58e4e130a0521ac86762128d7e2538c861f488f200e91d5321cc521b086b281484c20c58e4e10186762128ede2c98d523028c627198a6a3218cb257395ca601a0e132cc59e2604c87314831639386c21ac84c219d8b263189c6629a8d52302a0e22798c868739571321c40620fcede95642b70ad883d253c16a35f803623c484b2c996f634f9cb6501467719d82510c2c30a493467719d86c281481220b782d520fd75a411965d19dc4063b78c520c58e4e319440731483162c98e4e1b084c281486b21e48c5e48a850619d84066ff884a6e644071b0a05231483163938c5e207813e3a8a0ca101a14519dc6c28148c520c58e4e317881e04f9ed22f9922a31d8ea213086b27379b9a4279bfe8328fb2101cce269584066b6450731d9c666748c5a38f9cb5101c41e67043170f882510c2c3ba832a0520c5977682a9eb202983090f8c6c2314894e32183e215186be02086766cd8c2a8329c922f19cbe730883e84a9d520d3a0521ac8e3e))) (q (q (ReplayFast.packedGroup 6 0xccda4a10a98b90c3c25e00d86c2814830a09482b62a1892a203890223b856226789ce0c385aa071430f838a1461b0a0522cb81a209787d2674867a0cfa1422f08a623b4849a1a18b8a0c38c1e595430b1b08036814846e00d86c28148b2e06882b60978a8624a99d219e8a623b9868a3b4899e152994e27542b71b080360978ede3b88c460ada0520c289d61538ff50c2e05202a8b510adc25e1f48aa20cf403700d82b60eb80410adc30a00d9cd6097881e0cc86c23b6868a1e493760ad813d0ebc30a2ab8036735825e207882e1b08ee638f8e4e0eb841a24a996a756867619a441b3938e3e0c29cd613586ee10688328ca441b2ab825e207882e20a83321b0851e6f7841a09b854614294d1106c6c26f4841a04f46ef1358e4e38f830a2ab9cd6097882e20a83321b086ee147874e6f79bd278e845a4d243af00d8ee63938e3e0c28aae735825e207882e20a83321b083ae19d84d61bb851e6f7874e6f4813e151850a237474f09b87561c1c54609d46ef01ca32a82c81620b3887119dcaae20b882a24a996a7539cde266977d0ebc30a00d8ee63938e3e2ab9cd6097881e20b86c20eb892a65a9d5a19adcde2cf826e04f43af00a9f4a0c29cd6097881e1b0937604f801a29e86be10f430b73593760c2430f85083ae568830e36a93410ebc6c2528809617c98f900dc25e1f48ede3b8833e3b88ede735825e20787d20cc86c21af937604f82b600d8c5247542b710f83ae036866a01c806211682b660f466b7d985c115dc5462fd453b3b78c5114dc27e756939d14bc25e4c4852e7ee8c16393853620385aa89a92bd14dc25e4db9b8914bcb2e345822a01a8f6616aa03908fc53608f452b1d3826d112dac611298b10ccc03a149803a0978332744a03a139cff600243338098d4214e8e4e3689be20c1403b1b0803a0cc84e683d433300e8332139ce4e14b98810ccc03a350834e1b08c9e59081ee049852e0cc931221da3ea139828d10ecce66b5433300e852e35082de72640c749580c64f5428f2af8a6619c8a86364403b00e825e0a38a8624a86c20cc830a10ea32220a87fe203a18e299825242ca3e910eca8625b852a36587f10ccc25e2a183328c889f60be82f61bb87b2268870675343330978a86814996a14a9ca90a3c03a0a3833273583090ccc28e1af872e8ca800a00e825e0d3843e2f49eb220a84d60cc86c2036a1990ccc28e1cba32a00e825e0d3843e207882a201882e13586c238f8bce8c888ea04f86760adc202492428f00e825e1b0a0521af800a024c7f204c88ce094822215d8215012ca3e25f403b0d3828e14a85aa1b086be83d87a210e833200e866601e80f500ec6c20de86be16785aa1e881da327a0f60499b3600e816e4bf804a01e8b8694ea14219a8bc62f2a15e3b784320ad8c2e024403b16a86c26cda0e2327a0f604987d22a19746789a14200e866a3b78bc50ccc5aa327a0f6049806213182a619987d22a197468389e2625b803a8008c2a0cc443b1358a1e1b082b28388d6210ea1410acc2b26cb443b1b08c9e83d81260c88a8e05b807a8699aa686682b210e8971287c6c28228a1d1e8c6c2327a0f60498ac2094a4fe01e80f613587a278996326a9a19a38882b11e8e0f6327812678e837a2b0807a094816a28f881a0bd843226889c208087a249280d24a0466b0de87125dd83ca66f8e2267141834c4818221d42b3671843a6b7428f1b0a0f672a828e0ac82510cccbc61c442b30a39fae1b0a0f60a38ac201e86be03d800a93f86c20ac428f1b086be327a0f60498cbe0a39e2619a872e0cc85a6136466b332866a850a55a3d0a0e10a3c6c232f8a3e3308cca19aa55a00a9f4a8388a8a0a3466b1b08cca1afa012573943619a8c7e53f4ccb1b08eda3b7a14226f9ba68514c7f1b085a631f4cc38268a1d32fc0820cc9cad32ec9da3484cb71048cce819465b19693925ae4cb30c98b724c99342402932d325ceb25b64c8731a9ecd319c7ca0114c6354986265284b9f4f694fd2c3c1066f5826d2c1d9965b3972a5c3429733698c5025c3ae0a595260258b062c395292c1e1e21508b052c3c296025a1e254c952e00a8a765398dba524951684d951e22ba49a8b1808251540970a5952e4648b9e3b78eda54a854254c95263088a767a695161af95a21bb86662c3825e0258a1d2e7c2965498b9e90d95a12e7c296549854241095a12c1d0865684867312825d1e0c0de15042970eb8782318951a549952e279953600a94e636f802654c93320a5830e135941e2138ece5228b9e2c188ba5159eca5454783549952e54d802a5398dbe464952a319927a4cc95a21e087565478c7222b8a167fb95163549d5a1358a6e926800a515478354a89e600a94e636f951a2198a726f29d0241b8b8e749945643b87825224c6707683ad318d52e1f483ae314c02600e47571ee88ee06b87566ec894208847732e289ee1dc436f01d836d166c6961664ba70e98ed12ccd4362319429166c2ae16646c31b0853d) (ReplayFast.packedGroup 6 0x43815e02081c62018e6a20a8e4a002a40a25ba3d223840830408542009805a0578a8e04382761b0a1860909f8e6f8836e14a968e0208e7679e8aba2948a5a8518b9a0224103040828e040810e07281be0969d1214f84e60974103043856a8cc9ca604081c607484da1ef8541074c5a61e0410305a8f1a01d8701019c00e04382761b081de040806214f86ba6bd9d6617088ca01983520a59b35019c53e040823607186c201981d2097882a67b993220b996a7f899f5071c00e1b081c66974237043a2cd040c00e1b0810e040406700386c20438066040e522624406704382b616b9f16729823609f80668f4868e6ec9092081974a1639c9604042b70439ca600386c21ae9d666ec9af623282b6154a1290addd6600386c204386ba6bd88ca7299bb275c85360a5c3da128a1290a3c00e1b09891072c10e80e81bd071c6c258099c906fc00e1b09b3243f98cd063c4960bf84925eb408b0719b25003c53e043800e00280de3668b121b09b3d003c6c25fd800e0978a8624a897e3928541003c6c215087821ae800a2a2800e01680260228e761a4a3e9022c6c200385421d6825a375400f15087820028a8a16986d64c486c20438252072812621d90524d8a3ea2b39e1e003909e0a3881225888e2063802606f808a1e5418f6ff818e010428f3499bfe2b241cb04385422a281ca094d3126f89c32210812687041cb1b08dd5063c6c2077818e0719b5a13f99f1071db323369b39063d9826618cda65f418b88c841d03ddace5209ad9036cb26031cbee31540b38209501024ced639e408328fa4c100ec0b227240374c48c1100bc09200b80822ec803a00b809200d86c2031408300e802e02486c200d8082031e0f63d98b362af9c56944847a1be9f8610540831af802e018803a02486c200d84ee1998081001c18a001818d020c2b61b082a61f49b36049a0e214e88461ce871100ec02e1b0803613b86be02085a60f683e60fca01200ea0f61c4806203180da03e82121998432838843a3398b8a35c9abe15b94ed036c02e1b080360f9a0f60188ac1031c02e1b080360f9a0f60188ac200b86c200d83e683d80621af809213b86660a9a14683887d214e40b73369ada110829502ad9125f88442937402f03180b61b0803602a800a020802e0ac89be83d8a8a0c8402f1b0809202a931200b80b6020800a2de80da031803683d812659080f63b8a3ea03f88760b5a416400909e0b740f7354a0e28508dde4399d168bca22a14ea14500bc0f603680c602d80921b0803602aa0f6049803a0e380820fd86be00285aa7ef839641a8226838888e00b89060c39ce62a4402f1b0803a4c4a01283d812659084ee851a3ea21d8ade00b82b215d89be2869ce500be0e2354a2523b680fe26082c20b5a55a10095a20b7802e1978c728eb963903dc0921b080aa2da40db09480c702d80921b0803602aa0f604984ee2da868227c931200285aa01c807a03d884e05a9c0221d8a86427995a89495f622240b702486c200d80aa83d803a13b81ca2da89f201c884a1b0809202a803683d81268fa86c2072809202a803683d81262da84ee27c80724c480b607b96420de9c0221d995a2b7816a0a38a3e22286c2590a0f693f80c63b881c694140c789289163548ede3b8a24a217a4fe036963227e925e0319ea628c41cb6cd803602a86c20de83ca07281c685141cb09483ca00d809202a86c283d81263b88ede2b3803a1b0a0e20c3a1420cf8a821f492fe7398576354a252072859e44483b2407983637743cb00d809202a86c220d41cb3898df630641c70469cbe1c483ca66f8cda67040ab07186c202a86be02486c200d84ee7159c6e94480f611ea04610f9f55071c6be02480361b0846e2d281c67159c6e94482b611e860225b899e094a14228e821608a81321258bca0a68ffe3b4840a1d1844e167809619381c90addc6e0718c0271da0460ad87d2135833e6cda0e28508ede2118d625ffa14511bc09200d86c202a849a7159c6e94487a611b86fa11ea3467d5446f9449c6e71586f211b89d5126c3ea3008b227159c6e944836a11bc20e1bf84d5106c442606440f102a51a10343c3692842e6b343af10b99390d8c11e7d9819e011430f3b8853a30ba1410c2cd066b340931b080369498c9e300830a16a80921409ad10c2c0aa05942b71bc854a363429b17c8095052dade6cb842e69640931b080369498c9e01d83621af84721678f0e2ae84ee024802204783b217084a230a8656581883d024c6c29498c9e01d84ee185816e14a87d2838853a30a40371b080360a684d600280928148b2e89c9c5671b8149024c25e0a6800a1af8036024429b0ad825e2a180361b0830a2fb93120c383ae7b49f6e75483c20a68aa226f8c2a16a9cad0ebc0361b0830e863825e0c28a8624a8e3e25f430f097830a0ad8a8624a803614b9fba0948e3e2ab897d0c2c2b600d825e1b0a0522cb830a80e8ff6393a252315430b00d86c28148b2e0c282520c3822a01a89d5)) (q (ReplayFast.packedGroup 6 0x2b0467700289b919ac00a5dd465f00298fd195c00a60241eb00281e9194c00a866464f0029e7118dc00a3d2462b0028799182c00a2b44607002a525180c00a5f945db0029a0116fc00a21b450b002850916bc00a74845ab0029fe5169c00a869459f002a18d163c00a1ac4583002964115dc00a830456f002a0c9158c00a16f455b002a011154c00a29f4543002a0bd14fc00a7f1453b00298dd14dc00a6da452f00298d914ac00a6d8451f0029b8113fc00a6b244e70028e85136c00a39e44d70028e8112fc00a6b6449b0029949124c00a5f1447b00297c911bc00a6b1446b0029b65117c00a6d0443f00297f910ec00a6ab441f0029ad1106c00a6b7440b00299a9100c00a6b343e300298ad0f4c00a61243cb0029a3d0f1c00a64243b30029b910ebc00a6e7439b00298750e1c00a6dd436f0029c827ee8be62fa81a22d38a650cfc00a0cf99490d4d85a10b98390cfc3ae655433b10698590a6c00a0868c261ba42476c3800a6b3844262e402f00287a900ac02e00a41c700286d900ac00a09184ee17b8d8621d8abe2b38ade00a81c681180970c38f766cc402b0c3829a002833a0918d8617b936221d8bfe2fe9f9a02595ca579802a54286528048682850433b002824636185ee21d8abe1bc4247002802e0919cd61fc879a0048b2e2754247002802e0f88f49073c00a2a383aa0718d7a39f41c700283aa0cb9e1500fc00a0db801b0198c4e0d4833e15a81be3938e3e00f83a2207882a057815a07381c675687a6039801a01141c70d4806606f83a215a81c67c541cf07389360918505071c81e04f81c6283978509ec9360b3850504fc00a04f41c72cf894900fc00a01981be38f8e4e15a83520cf81ce81484c20e181c60579cb600f8246250827a2f1a29a21e839a2d684be7c5427b393815e00f8e3e0918942182882a30f9d5a8ca80e615185da3bd827a82785b657a82d509ec0e6727857a0f785a218a84be1a78d45091c1ce08e8246151403f00fa2860ce974609e43a3002a0510e3c7ba886433f06f8066312833d0e1c00a814881e32743530028c4a327433f0d4833e3bd436f00b8dd10d4c02e06f433f002833e3b68dd10cfc00a382a05232781c6130833e06f8e4e2bd8aaa72d82d6002824608e85090cfc00a8148c9e1308aaa3829cb62079d2209d82ce16b86967c49cea2bd8e4e15a815e72985ba0d882ca142a23e33188d902bc72e0d180ae170433b0d387050cdc212772432300290610addb16097db061d9985d044c3aa0e08eed013ccd60058caa3268ca609783ba0cf8d023428eba0c89fb2002821a6b49ace6b198ae1f6804e6429fa60ad9a125a4984a1db81110adc46a49b404f002821a2be98ae6b386060ad9a126129c6a01383c50c8c00a0cf8eba3428d020978ca632a8016335821a94980766b49ace2be833a15682b60c89a120cd98490cec00a68f9ac66b383ba642845e49b838a0f49a120ce88aa23596d50cfccaa00285ee7ec8d85097cca632a825e0cf9af20ad800a6b89a126128d0294c433f0028caa005830e3428eba6429ace6b1833e684846a07c926d0cfc00a32a8c9a6b1990a5a4a1260e2802249b845e3339a3d0c3c00a6b8425f0029ae23298c9a32a80163428eba0979af20c3940251283230028bb90c3c00a0ad9c6a49a42b7002809e5d29cce949425f002926a7e9838a5009692680967a59f88b26b34017002a0f6005825d026c00a6df4017002a0f6327812602681ee8fa9fda005936632a81268faa2a62aa84b23b4899e2718bd28a240170028caa327a0f6049a3ea8a980160268aaa3ef848e78b8ed2267885e8928639026c00a2aa805a09f8caa327812602684861239e2e005a3ea3858ed2267828e2eb885e364428f75983f5026c00a09f8c9e32a8e8e086828e1209ada002990a00283ba3359a1202683850a5c00a13b8eae274428f002827e13b8caa0a389d23b2428f3b7827e32a828e3b48a620be83110a3cede288427f0978059024c00a024425f0028635096c02e3ba405f24f805d08dc02e252421b0029ad5077c06a08683d22ae8369074dc4608841cb00283a1071c00a04981221ac84c272d41bf0028dd1060c02e3be412f0028932130834a2fb82d9043c00a2a280fe238805643786b1040cc4a01d816e0488866090805605a97960d08c420a08bb605f80fa242a0da4268efe1cd83a9037c00a3459ae1032c00a81c408b1258225020c00a3bb8dd100dc00a3bc8dd1009c00a3be8dd1005c00a327800a016816a8cc80160499efa058884a01e808200d9f1a0c4868e0094037002805a0499e3a0de81ee5909efa212a33205a881a23f8036298802606085a20324037206812600d40834d8805b002a0f5005c00a83d800a2b0800a019812600b801601c884a01686c5019c00a327405b160802713a8ade105400f7d08f7d002c53e040806600386c20438542009805a00281be5fc97f6085822a6248e4a1fea03a04b80160b5a43609b400b1508102009805a2a380de) (ReplayFast.packedGroup 6 0x6759f3a0a48a161dc90f24f08c6a1b790165518ed29339e0a2a2899e2718dca0e480c22589c4a262827201f85310ebc02a13695ea00e95521ec873a2e283ae1d6886a1c88c6a1a582ae0bf81763c543af00a803a1a582ae08b973a49f403b00a84da02c803a1ec885e21183ae13d843e53f95ea0ab89fe2aa82fe20c82f510fd5c22e289ee10f44f721187b2136803a5708b8a0eb95ae27b80b21a5869a3ae94fe5288dba79590f24319a22566934a844877e5e1958100ec3ae21180b2136803a1a5869a3ae9bea1ec853e41d901e13d453f234832a3df8a2a4a3957e527978621b959513dc7b22e289ee79594fa5218a6e21b9e9a53d8c260ca94f25e1927500ec85e178803912ec5a220b403b21184da1ec803a2e29be900ec02a136885e1ec84ba11b86266fa88d20c984f628a907a431803a52195ea31a8ced00ec02a13683ae12e83262aa89fe4cb868e0ab8dce57a8a5600e44f70eb934512ec7b2211847727b885e10fc6227958fc643e43af1ec885e13688460eb847612e843e13d88d22a2892a3828aaa14f86261509e8633c8c6a3028ed2139899e2718d82599841d150c8d2430832637b89a20bfa4b206a932514fc7b2211847612e843e11b84f718786964f69c42766443f12e83ae1ec884627b885e10f8c6213d86968ae94fd13dc85e1ec88460eb84ba10f8c6211b443f1a698ca1d5959a91b934a2a6872253f862210f976512ec5e2217447713687cd0ebc84613687b22e287cd02cc02a1368e0a21787b273a84762a2855e14f8af619b84ba21185de0eb80b219d44bb00a94ea1ce955212e8b8a6d6447700a851e136885e1ec847616a8b8a13d85421f49585150d1ce3828542263883652945ab14f85e20eb447700a84da14f8e0a2178aaa1ec873a2e283ae16a874e11189521f784760ff9aa116ac7b216a87a26ee85af1b8954514fce0a14f9d0502cc4ba02c451f2119551136de6a2178ed616b827616a84da1478f3679a8ed620d42773b58e0a157827616f44db21c885e1ec860213685e2551460316b885e17887a1136c5e200a844600a919e3b5860231a8c9a3238ca61f1886a1c284d9180c02a3b5919e1b88776449809218089c6354a3a240f90260bc817669a9542429856921cc02a1ec885e16b8ed647085be16a954a47085be16b95823b595ae1b885e2147486f2e28a0a688486b00a9541219c02a4cd485f2179525013ccfa013485f00a9506544455b5418caa1a685fe29d87b237f885e84290727458e32302886691084b25efa4b221a83264cb8622156486b191a0468f99b71219c1aa0c9a1b1217d8ca2d8484f0f9a4a1212c46e3ae830d211db8e57147d317887d1210ca260048cb520dcfc288247b320d87b1146e0e60a4851920fc02a73a9f123be89aa01348372d9956920cca56325482f20b946e0c9932120bc02a51647d31d287d21b885aa147481b06a8225201cd0e344808d1ffc4020f4876613f453b1da85391fec65608286051f7c02a523452300a85211f6c06201a80591efc02a55547b300a9539138c02a01683a216786ca183804a138897e3968eed138c4e233ea2321a69f223b4460f00a83a20168bee1b2859e1098a3a05c8416004862a38f98d23bb456f34583bd10ec13e15b876e1ba43b300a8c5e5d583a205a92fe02083b67049f150e6c05a21d806508bc02a186408f147839a1d983b1017c3ca0f481da107821a34884be242820a71883c613f808e014876a18383ba71d9c6e149a512106843a126822e017460f428860d1e6c05a1e686051eac02a706805a1f487da1c4961e09147a300a953d1e6c22a8548cb91e5c8c6234955d1e0c02a2778a9e086475b2cf959e55b475700a856918bc02a18b95491aec02a16d430700a954a18b95267fd913a3f99bf61ad425300aa161036c0da0949c6d036c62a0e8805a39380d9094c54e094430300a8d8a3be86367ee85ed094c02a8099be281080120c183022a186ba0948ef91aec7f217b43038099be20c1a04201a87d23668a8e0c0844e1ae83ea0f39b06617892e6c946bb8099be20c18d9a2a3825339382510c1c6ba1818e4e79283068f0474f00a83420d280191d1c02a2a7473b00a954d1cdc02a7c547131f7844213f46c31b080951c1c3220254703715a51271b820d1bfc42a695400b00297e103dc00a03d46fb002972d0c2c00a0c246f3002883502ac00a02a45ef00285ed062c00a06243c300283c102dc00a02d414b00281491bbc00a2d342b300282b113bc00a13b428700282851bac00a23a46cb00286c907bc00a07b44df00284dd116c00a11646db0029b45198c00a19841a300281a11b5c00a212411b00281191b1c00a21a438b00283890dec00a0de46c300295fd185c00a18546bf0028b091aec00a2c644c300284c11acc00a5cc444b002844910cc00a10c420f002820d11cc00a11c469f00288911a4c00a2ba425700282551a2c00a1c441670028165109c00a10946870028d850a7c00a0a7466f002866d1a0c00a)))) (q (q (q (ReplayFast.packedGroup 6 0xa39c562ce9be20d0823220a881234b8d220448eaa32885a21a884722c1865a6fb831e259428f20a807a1a0423320a823207b827724a82823cf423300a882a200882629980566f88581045c7a216b87b1035c02a41b9d26035800a04540d700a906e74980d6045c2727429511035c02a4cd8dba27990764078dea2de9be63548f4641c8fce0a4856a035873a420890a09d80928cf886a5518c0a1e89fa22d140d700a933636e89e641d901e37a8b7a6f98afe41c856a40d8b7e20b80fa035886a28189a27af40d700a856a20b80fa3828d523f393360a48dba18689e62a588ae0a395462488d5a401872a03582ba24f8116706890261441173098b45035c02a1d28f467088fce0a4919a46882be2519fa2014890203587a23c78f2254487b62ad8c0e08c8e0631b8bde1fb81163c0428f2a289fa75684e690287a2302a3710a1c02a467427f00a942109cc02a55641b710e818b1e987b102ac02a3be863617b9fba18a40a764f8009013c7ba006df621ec400b00a801a21787b2029800a20b804e21189ee2e580aa24e94fe188a2b902ac02a006804e1ec80a600e885e02a950a179855a29d86321ad832a3f8927641f908284294f502ac04e211800a20b87b22e58475013c02a002882e029803a00687b21ef94ea0058a760348b9611888d622888ba49f886a4bb87a1005c02a552400b00a80a6006885e0028af603480161ef94ea9039549005c02a0028af602980d2006885e00595ca17494fd005dfc21748185002c02a0068aa6013869a18780a602c80160bb884a195840e0024017034804e1a6861e029803a1ec80aa0dd83ce0f683de005810a13c840e0e8410b1ac8d161be401700a80a600e801a21787b20a18066005805a34883fa08289060bc82c2061810a1ef818a4cd410b00a9c1a04295ca4d2818b37f8fa67a8410b3df832641b93563ed978902ac85e013869a02c803a04283420d6835e149854e0fa83fe24980aa88c83c902acd2202a85da1fe9f6618140ab4d8a52a02a410b013869a042827d061c02a2e794e9042c04e1a680b200e86c288c8d0e176828e0e8404f029803a0068aaa013810a32a872e0bd9a662958a623b48dc213a818612ca4ce12981b60d6804a005418732a82f62988ed2370899e3b28a3e699872e0f3839226284e23eb80721b5a21e8928399042c02a029863211b40b32bc87dd013c02a029803a21789c227180b218c83860138ed20618e1a0d383420d284ee117810a3438561013c7b23238d0a33e8d02013846a154853619187627188529061ced238686ce14d810a0d783ce2dd8381042c7b21548d1611a876214a84f206240b327189c200e801a1ec8caa6999fde3b48e1a1b396e20e0835e02c801218e84e2105839a0f6856e10e40b332a82a20aa81b601197be04984e1029c186168802a20b87b2217801a00e80d202c8dce1a582ae0b480a60269dfe0429f8632d83a208182fd029c2d2029a1aa2d79a0e019848a15440a700a82d220b82721ec885e006803a03480b237386960ab866a029a0ba161905e77f88421b642d306181521498599061c2721ec885e006803a03480b2061889a7c48d02107427300a87b2217801a00e84ca03480b21a58b7a2e5882e16881864b6889a7c4883e26a8d0a2b582861be8b0e718417b23c816902cc02a16480b22e584b9034c02a14740b300a893a27885921a580b21ef817a7c1907640481ba21a877a168882e034933506ecca691c417b00a88d6228927e476886902cc69617980b223588a24a791da56940b31a5a4728468caa3428d0252b86266eb403b00a801a217803a02c85e67f0893900ec03a02cc01a148403b00687be17c885d006c02a00e82721f787b202c9552136873a2aa839e49f817a21a81ba006a25e0b48a3e29581710b4ce0a0be8eba728a1e9006c02a06e803a136873a09c87de02c95521ec839e49f817a21a85560eb8b8a3828aaa00682d23029a36728891e87a888628d8a4e26689c21d0873e13992d66ff9a9268c845664742d300a803a136873a55487b20e785560eb94ea36e89ee2e29059006c02a06e803a136873a09c87de55487b20e7927e05e886a15583ae53a8dba27b8b8a0b382d28ac802a2978a3e1ec89ee2e2864e3548dda43c90c633b8c6a220a1ea246874e0069c3201141bb00a84da00e873a55487b22e282720eb839e1f7927e05e886a155843e43c90c633c8c0a06ea3fa185443f00a873a10f87b10e7c03a09c87de0eb84da0e7886a00a87b21ce95522e284f643c90c668844f700a87b21ce955210fd06653a439f00a803a55483ae53a8dba1ec84da1ce9d9e00e827210f90f641f839d10fc02a5e1810680780190e7c02a1ec87a23df954909cc02a00e95520eb94ea36e87b2136873a632886a09c882e256933509cc02a00e95520eb94ea36e87b2136873a70f802a13698ca09c803a49f87b221a95521ce839e4cd427300a87b200e98ca21a8722136875a1a695520eb94ea36e873a38281aa4cd872e) (ReplayFast.packedGroup 6 0x3fc83a107ac22a03f41d7396830d054cb163448902316414f7da81e104dca8e8fa84e5041c32a05340ff0f481360d7405f0178042124847a01780060fd807603f821a15b881e31d8c9103fc05e00183f630980ea03f81061cd40ff00183f6082a04617694960b484a103ac3a612f405f03a80fe0548d0a24180060fd8d16811805d054c0fe05483f6001415303a835e07a80fe01d9f262048151012c3d2012841d04dc1f60f840ff03a8d16016821a07180fe1ec83d21da875624187aa718852d03fc90a1d540eb07e822a0e5808600183f60e580ea4438a0103ac2263488c6a00183f60e59c627d189fa1eb89b203a9cb2659827636b807a047813671682aa07586660ba8eba3348bf270a80fe255835a098905e12d81862dc82c232c95ca146934907ec3960d7838a07e96e6021839507ec3d210081fa0f841f3016a26e0e841e308581e20d741671008cde12f40bb34687fd028c0220478385001c75620b8006028409b0e18735001c0ba00187da01d866a026806634699624a940a300181f208192fe13b80ba05b9ec6049806605986c63e380561cd838626889c227180a20848d0a01740a3443879e0284207715807a080dc2e01941f302e80061d5815a05789061cd80867c6864620b84ee01987c20bc9d663ff8099054c3d213f820210088fe34687b21da841d02ec75620b80420f687368a08bc602e806208180e607c838502ecf8e20b800602e89a20a585220268b5e0549cda8cd864e0bc40bb02e81f30ab86b902ec82e1249eaa0018066026996202e82fe1658eb62d540bb2ab992e0aba46e02e400700181f1012c76a13f400700183d6124847a0f797962c58506298804a00f80250f7c04220b83db1078b8e03443d75e5800601883cb70b816e31d8c5e16384c238f9bdd09ac00a0a5405310684fe014849a19482ba14582690f1c40208083d107cd79607c882e85f809907cd7960f140075e58d0e00181f208183c719a882d07cc0060d781f208085d60f441f33458401001ccfa3438d16100841e73583c607c84be2148cd60f286562f690b63cc825200143af100841e1d884fd042c80604243a7336841d0e7c4fe1929b010e5c7a61be87b10e4c90a1ec427f094827d0e1dbb217a438321a88ae005437f1cc87b10d7e4b20d7401b22388be00640bf00286ba0109eca02f817d079d8ce46c81e664540372e5850100ac02a00d408300a8081009c02a009410f00a810d0ddc02a25a431b00a83190d9c02a198414f00a814d0d7c02a49f435b00a83650d3c02a111424b00a82490c7c02a796410700a81050c4c02a2a942fb00a85710bdc02a79842ef00a9efd0b6c02a5cf42d300a9c5d0b0c02a706405700a80550a8c02a53a429f00a85b90a5c02a3bd429300a86a90a3c02a1a841630d1834204cd7a20fd882d044c1560e8408700a8086312882a02f81122988a4a295804a1a4408700a80be0448a6204c990601688fe6f88b3a02187161728eee17b41330448a4a2958a3e2048162019828e04c8292348873605c839a2b3992620642930198122700413300a81120a3807a04c9f161b482ea199428f04481222654163044807a05886461cd423300a8eed058c12205840bf0448a4a2958a3e04c80be7158232019817200a8a628b085b508cc13202f9c56044882a30e903a0e8413313b882a10940bf02f8c3a32395f2002873502fc0be31182c102fc11240e80be18d882a1a140bf044903a04c882a0199be202f8caa3ae8472168819700a863102fc02a044903a04c882a0199be2048881201e83a62988d2257c8ed20fb83d62e88f3e0b68d7e8bea30e134837e011899a26880be0ba8816732413318183a21738cfa6f8880e0448a3e15281560f385261539d6a23c937a0a79d5e3cf411300a823206582922ca8c3a312813233e84260a39be20a881123bb8eae0a5844a17185a218c42973ab8ea688c87e2883428f00a82320a481321098cfa3128c3a2ca81960a383a20448eee0a5a2310aac1aa1cd42970e58eae88341330a481320a582a300a9be209d80563d3429704c82320a341330a4832200a82923128b2a203819608c83421d582968f283ee1b3869208781328fa429700a83420a589da1a4429f4de9cb10a4c02a06582320a79be209d80560a888fe20287f6299829217b42973af88e50a4cf3e2ce9be23468d0a181802a0d081120a582928f683964de854a75742972ff82963a9891222d42a308c879a1d5429f08c8059065c23271581962038059065dc5608c81960a3c59e01686ca3d341970658232715802a1838311065c19671582320e88a462948a3a4488221065c2320659c560a78233209882a08c828e2c082a271582a90a8c82a0a88abe0b0cb3a0e642a30a3882620a8b0208c82a20aae3ea01942a300a882a0a384ee2098b0208c881219182a234b8d220448eaa328a3ea1aa857211c42a313ba3ea0a8429300a8e3a3bb428f0a39f560a39c562ce834208c882a0a482a300a8ba204486850a4c02a)) (q (ReplayFast.packedGroup 6 0x81186860e78e520528152084805e00085b2178854a0cf893e54841530f09b0d02fc2122428d1a00083521ec8152140409305e842602f8ed60248e6617b40bf29a8a8a05e80d23a280be2ac906e74998ba0348a8a2a3890a1ec81b204f95be7fd952106cd5927fd951904fde52709824e354813d02fc17a02f82f5024ced602498ea33f877502fc0d23358306573a3ee02f417b05e98ce2a38e5a1e0417b1cd80422a28a8e29a8a361278ab241c8fce0c982c24d18c261fa87ee1ec87b6133413f2a28a8e04f8e5a0169f46083413f18a9f46114411b04695c904bddb6034411b7f087bd032c43666c405f17d805d01cc2fa0a480c900ac3e61ae40270e880660099d66000802a30d831100ac0660e88026759817a082813e00081b22b78ae62b380420958311009c0662af8ace04b802a2aa8be60468ade2b983a25ef807206f8c761419bde0b581fa009407304684aa2b78ae62b3806623c8c3601c402b05e80662fa811a2b78ae62b3820208e8042885806600a813e095c32e1b9423b08e8065080c066080823b30d8081080c0662f98ade2b98ace08081be085c3a20198e4e31d8365080c3a20ef806507ec32e0b7407301c83b201941ef0f281bd05ec0660e8817a2b78ace284802505ecade2b98ace05e407304683a201c9d6612b4073046861212b81ee01c41f70d3800101cc3a204780662f980020d38056151807224d823a72d9ce507bc066000831239381bd01cc0722b9811e2d09ef907adbb21cd41db1f0818d061c0420948b31033c066016812613b80ce0de87da0a984c6759818602181d77c68aee1cd418701680ce0de8066131804206182e204686f1073cb8a034418701680ce0de8066131843275982a6073805a01980ce0de84c60a99f1a0168066033837a0a981ee06181d62a3a241073c0421e38b3e0e392f5033c0c200080ce0c441870608095033c0c2019805a0499c0206180ce073816e01e85a6076843234887661ec8bb61ae41db030805a0198126073816e01e85a605a818624287b21da868a3468095073c0c201981860e68ace2af931207b84ee015808607386727c685a68ed8d1a1ec876a1a240cf030806606193120e681ee13b8056168882e076808619c9f1a8ed89061ec80ce0d741db016816a019936291b8735061c186075c29602541870e68abe2b78ace01680664d884ee28b80d20499c028fa85ca0758b7a40081da1d580021d182262238902904846206141db121848e1cda4ce1d541d70e68abe2b78ace01680664d884ee28b8126700813241a84823b489c60bf8735074c9a60a09219059c6a607441531da839d053c76e1d8987e10b9841043c0865a140df27089a2715894d036cf966c6408f6be876a6c2404b07d835d000c0da012800201e882a2ca871a05a846605b9c2e048812a02e808e44340bb3179bb60ea810d023c0de0124003036804a02380ba0c380020d080762cb82420158736042cc7609e8362089881e0ef92fe05b8e3e5ee8385000c0da01280ba0c380060428e4e000839620782de81d83ca01c814e16882c5053c5b27268509014c58a0bf400301280da735804a02e830e0428e4e38f80da31d808e00186ea130858e00f9bb6775845a8a683ba076874a0008f223ce8052102410b02e852103ac076443816d02ec08e01280da04287b2242a39603a817e0e5a16e1c1408f0d783c60128b6e036404b0128755022ca420158315012c21a017804a010830a059808a05380d9012c05e036804a02180ba023870603a87b102ec05e0128086036800605f80b9012c05e036804a0548d263488bb6001415305480660178089054c04a01780da03a9eca71540eb0e5817e3e3405f0178906242804b03680ea01280ff1c1a0461a140eb01e9c62080405f03f804203a80da0c380060f3805d03fc0da086804230980fe05489020c3826a1cd415305b8126053cc0201940ff036807605780720de933e0ae849903ac06608680da03a8f6e017830d02ec7fe1ec404b1ec80ba01287b1036c0fe053821a0f4815207587b207a85ee036a2fe1ea8d1a14e852d036c14e17b8152086804230881fa64680da085825a572814e0868c22075800a55c42172a384e507ec14e08680fe0108c2607a81d624389de07881ae08541d703f822a03f890a01080fe23d890a054814e016860608681d607e8256760844e03a9c3a0a641fb07580fe23d890a054814e016860608683ea0f380ea0a68bfa11384120a29f75075c14e0868c2603f89020168606075957e078849603a83ea07e42170c6942907ec14e1c08059075c14e0868c2630880fe2428902054805a27e8302902958d054c14e086860603f815207a890a1e1804203a84960784153053805a71880fe1cd800a09b414f05383a207a81d64b881d61ec815201241d7078814e06881ea03f890a0e88b2e2408c5a1bb8c5e0759c660c39f361cd82060a5415307a814e0e880fe34481fa0548ace0fa8bbd081c1aa0baa472065844907ec1ea344814e) (ReplayFast.packedGroup 6 0x28032241804224087b20048022033802e00080d22e28c02140403300b8012002815e13b822600c83621cd4037153813500cc01200880ce2b1873500bc01200880ce002815a13b8212759899207a8879008c00a056801213b801a00ba3ea00884d607d887a0d3800500bc00a004801a0198ae26f884e607f834e0848001008c00a057801a24d80120568136810858205c84221cd4013002802205687f2008800a0049f8200f40230028012018816e70b9f82006858e1309bde38f81bd004c00a0089cd600440231d38465004c00a00b84f20048022312816e01d87063438d1606d4023002802e13c87b2008881e0ad802e1ec8042008803e0348b8a002815e006881e022824231384f2393810a152825265a9432300867d008c042004802e000800a05b9bb601d87b2034a29a2e2a0c5004c00a004815a00881ee002815a008910e048811e04a801a0908b2e015a0ea7cd81d27194023443800a047815a004802200b84f2000801a3108d161af81be6c18032002815a04585e226d82c100ccb92268809900bc00a00b882a1c6807a2ca846605b9c2e04a8122443890a02e402f0029cd600b800a00c8e123838e3e06f834215e979500cc02e0028c020068002002858e130803e775845a21985e24cc402f006800a05887a61d4820a207890a4bf9bb600b86a600d803204c83b6014873500dca6238283aa0bc8b2e01c402f00287a6207890a6ed87520589cd600b8e3e0ea8b2e06f402f002881e2429bb681d801a00b80330a0803500bc00a242820a05881be1cd82fe1a68215002c00a181802e012801a1cd8aae00c84e62cda25a109813a0b38c3215981e100cc73600285ee181804a109801a382a3da8fa8e3a09b8c3200880325fa822207889a21e281c282c820e4d1803a1c7884d00ec7820c99545002c04a002807e312890200e873501fc00a01f804a2cb801a7cd80922428282316a0ee3848bea0688a661cd809603e8f65025c1e20ba82060b68449024c00a01f87360128b2e10980923458c5a83b890e2fa81ae2578f66078409388c8635002c07e0128b2e109801a08a8222059806a3d980fa06886361bb873638f81ae064866600282ea09b875d01fc7360128b2e109801a2ab81aa91b822207881de854806a3d998d22b6826e26b89c22719f362dd872612a404b1b2859e01683a2006897e38f869d00ec03a09b403701d8242015a379006ca8e01280b601f875628d8036181888e32e8222006804100dc0b62a3804a0258a8a7d1807e02487da1d58342223816e00d87b203e80de028873500dca8e02d80fe025a0460128a8a7d1807e02480d20f9882e00d8005024c88e00087a61ec80da811814e140407f1d580b62a28a8e0259f46012a15201f87b202480db00080da1d98339036d8b61109b01024e15222380e901fc0961d58a8a2a39f460128a3601f817e01086e6758818501fc09685480022c880b62a28a8e7d1804a3878f8e0da85ee01f8e52083809255f98b61f598c102dca8a2a380960128a363968e6602d835e05a80da1ec835e7d1888e18da0ee0408d2a7778bb630182e6227410318d849607940db23588c256040b70258e5a01280b603683e618d888e7da821d036c09639680b62cb9c7218d40b70258b2e3968a8a2a39f460128a3601d97967b180b604087b20f9825d02dc88e0109f3e22086e5025c04a2238a8e28d80b6016809613b80ce019816a0b792fe0a9812601182260de807a169801a1d982361ec817e0a740b73968321017c7b21e588be560401b1b9849606b801a0dd404b017814604f805a2a28a8e017813e0518e1e17b804a0418e521f6a15201081461819f460d081c6036871202d837655f81da82c820d036df460368219041c05e051813e17b8e522a28a8e7d18e1e0008442036db2e024823e6af84fa15285b1024c4426cb9b02655851209985b21499abd012c05e051813e17b8a8a2a39f460248d1a034810600084420ce80da0124107051810624287aa1eca1ba2e583e620b41070d781061ab413f0178146396815204f8f2e18a4153396805e0518a8a2a39f4618a413f0178e5a051862a0178e5a02481462a39b0604f837218d413f0178e5a02481462a386366179b2683b876a012c7b22428049024c1560178146091405f2a3805e024813e054814a017809204f8152055ce5a6c541532a3816a2a28a3e084820a0bc885a21981523969cd61c69b0606f81163008751054c0022a380fe394815281183520ae833d054c0020de82b203382ba16c850e648414b10ca046054413f017827d024c7560248a8a2a3805a7d198b60528042091805e29a815655187a2005813e28a87b241c88f63f39e4621a415730987a1052ca8a1d58092091890a0178a8e04540931d58a8a2a38e5a63a863618a83727d1a0ee2cb98ee639890a1ec876a055981d017c7560248a8a0178e5a399871a0c385f617885b2052854a0b99521052dcd606f405f2a3814a10c80ce019833601785b1052ca8a2a39f46))) (q (q (ReplayFast.packedGroup 6 0x27a87a229c801a0a8805e21aa22e41d901e03480d60109be6015831d010c002005805e1e8886627a886a88b8a7200682a201080d6046405f00b8286041807a0529bb2018805e3194043000801a0a88dba1e8801629c802e051886a01087b688b9d02808906e41c8b7a4098fce1f987ee1b78e22062819a01b4067742885d00bc0021e8800a046801600b815e912885d00bc01604f802e01081061cd400f0039a69006c0d209f885e0ab801a09c816a1f7801600087a229c9db601088ba04182f2297888e052401b000827e846a4720198016006801201080e501ec12605f40430008041014c00a014811900ec10600e40734c9897a4d640431e8889621a402f000800a00b81ca2f58245007c01e010406f0598041019c1ba010404f33580a900ec0a6010403733580b5009ced601040233458041006cd0a010401333e8041000c22e002800204a80ba1484003006802200d8002009829600481aa00e401300d80220a5801206c403b06b8b82369873e835401b004883a0088036000801a0a58635008c02200dc012021883a3118026050a232044402300487362aa8426009802204f8142045810201b80461f0803224d82ce06381f220880e9008c012000883a008801a0e84023004804220e8736000802600d8106036802100dc01204f403302781021cb8045006cbee06180ca0678019008c08e23488a656640030048026000808620e80220e89c4604f40230008012021883a30e8c46009802218da3c6022813601d863d008dc4600c98f1000c00a04680120098042000802200d80f601385fe06998c66c7842a13781866954037009801200080220258c8a0368be205b83a203c8411008c01220e805a181817a715849600c4003010800a0468c22000883a1818246086806600d849617f80bd000c042002811a2c58092031804e0e8a152000805206986fe6314013004803a028807a01c8f0e0088191028c03a004800a04680260108c220289b0e024804e02340a300e8026010809a002811a308801203e80be33380920bb9a51026c00a046805217f8076058408f002811a1009b1217f81a500ec03a02e840100ec01203e813200e8086023813a854802213b81d5023dd66055403b010800a0468c22004803a17f821a2c58096835403b0688041004c012010800a0468c2200e808e20a81ce6c6408f00e80ba0eb40130218012759808600980fa026801204c808e02e80e21cd9bb201183461769179026c6a63338d21023c08e004403b00e808604d8076023c1b6020c0ba001403b04c803a028882a004808e759805e026403b01080ba00e40271cd8026033811e05580e203b813e002811e03e9bb295a80460d183428a58081009c00a009804202a818203e81ae02e9c0200e80da06f40cf20b811e034802600280ce043823234b870606d979600d410f32a97be1a6a4425f3817a6e58bee17e88760438ba506dcd2e8018705033c00a010818289f40270338026854815502fc016234804e0e040272c5802202f80c600940cf06d81c203383f207d41c30fa81b706d8f8e064c0ce0d3819106dc83a715805906cc5ee0368629006c1ca006876215d408b01f808a062410b1d0810a21f41af15f8d2a010403301d803106acb2a2c78179069c7de31e8869068c8d2005418f181818e408880a2a181428438179067cb2a02f419b01d8005064c0061c141872cb80c5007ccae007408f26889c2023417f0418139049c126010417b0b88d2201041733a780d105bc7ba052416b047a139059cd2a321808d053c11e053869a4124163001830d04dc136062415f04d8041056ccae010415702e8001054c00a046414f1a6811e0bf414b0df887d050c22a0d7413f088835d04ec2260d7407f01f835d04dc3920d7407701d835d017c05e0d74133057835d04ac9060d7412723e835d048c2120d740ef03b835d047c1aa0d740e3038835d045c19e0d7410b069835d041c1ae0d74103064835d03ec15a0d740f3066835d03ac00a0db40e7052824502ac00a02a40df0b38249031c00a03140db0028679032c00a75440bf0028c5502ec00a0c440b70028c5d028c00a1e440970029229024c00a4c3408f1e787b1022c6f61ec407f03c87b101ecbb61ec407703e87b101ccbaa1ec40671e387b1017c0e61ec405727e87b1014c5fe000404b335818100fc28e0b2403b0c2821900dc14200cc21e0d7402f0cc8401008cd0e1c1400b0028755004c7a61ec8012008808e61440231d8876e61340131e980121ec401b13f80ca62d40136c298561d99afd002c00a004802e019803608480020d3854a002801200b8036084800200c806601d80221b1801a0d380568de8e3a8dd803a382829500ec022004802e0199f4600d803202f800900dc00a004802e0198076008816e7b192fe13b910e0528036010803a019807605b83e67e1403b7b280de02640370179df21b94033008801203f800900bc01200280220a9a04600080ce0d34023004800a05680220338036) (ReplayFast.packedGroup 4 0x573811e5288c82190811604091c205d8142030807601f934a00c804611f82be0fe824e0378609002c00e573800e005801e18b800a84e885e72394fd006c052005400b0008016470801a566862e56094a2002811a37d9a0a057809a04f401b049807a04f80621c3801a0bc8a5e042401f0bd800f000800e0b0401b1c38385003c736003801a007811e6ec812601e815a04f80626e59209006c016006802e049810601e9bb2018803a3df906e0c99d262dc915e4c9920a1908c6a05c403b0418126005814a29787ca4038aed00bc00e007401b003801a041801f2d88015006c00e04f812656a813e049949a2238a7204b885d003c00e05d801a04f815e3df906e749801621780d27fd8b71006c01600381760068122014401b225801a04e9b1601d8081003c896005800e05783261cd8072047990d006c9e204f814601540171cd8002005886627a801a0a887a2007888e049815e70d886a41b87b600387223e89026749885631a806609c814e034819610187dd007c002005886627a802e05182861e8801a010805621a810601e803a6ec8062007803d015cf7e41d901241c8fce41b902622e8a721ed800e7d487ee05d8c6a302813a85a8179010c0020058866)) (q (ReplayFast.packedGroup 3 0x3f40070138005003c00200d8005002c04a001c22e1cd801621780061798151001c30e0068012217800a009801604685e600386961a68eba001802a07c4013006885e0028026005811a179800e1a5869a3ae800604f802200a8059001c0025d080620019bb203880b295a8655003c0022178016002802604685e6006800e5d0806217080ae0d299d61979179003c01a0028426003806a00c85c1003c05a0e88bee00488ce0538411002c00e0bd80020039582573800a05d8016041811e56694a21ed8642320817244b91323d1902e3e183562189a6a223898625d809a041959a) (ReplayFast.packedGroup 1 0x548e1e003800a0018002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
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
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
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
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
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
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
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
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2600:=zl 50 0 [51,54,58,34,18] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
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
  intro h14 h16 h22 h24 h64 h76 h78 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29203 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 34 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u22 Z1045 22),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z1976,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z1976,Z1976⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R Z189 u76 76),(m.conC 1 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1316,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78),Z1316,Z1316⟩,⟨Z2088,(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2088,Z2088⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R u16 Z371 16),(zp true [14,61] [16] 1 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u22 Z1537 22),(zp true [14,22,25] [] 0 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk45.1.2.2.2.2.2,(zp false [18,20,30] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z776,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z776,Z776⟩,⟨Z1774,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1774,Z1774⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u22 Z1115 22),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1994,(zp false [3,20,33] [] 0 0 (by decide)),Z1994,Z1994⟩,(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨Z244,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),Z244,Z244⟩,⟨(R u92 Z1345 92),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2176,(zp false [9,20,39] [] 0 0 (by decide)),Z2176,Z2176⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1581,(zp true [14,26,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.1,(zp false [24,29,30] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 10 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1185,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z2046,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2046,Z2046⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z317,(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),Z317,Z317⟩,⟨(R u92 Z1387 92),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R Z509 u76 76),(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1606,(zp true [19,22,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk45.2.1.2.1.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z954,(R (zp true [11,19,38] [] 0 0 (by decide)) u76 76),Z954,Z954⟩,⟨Z1869,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1869,Z1869⟩,⟨Z2636,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z2636,Z2636⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 55 2 (by decide)),Z141,Z141⟩,⟨Z1267,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z1267,Z1267⟩,⟨Z2062,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2062,Z2062⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z343,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),Z343,Z343⟩,⟨Z1471,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1471,Z1471⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z618,(zp true [7,19,62] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u92 Z1664 92),(R (zp true [22,28,38] [] 0 0 (by decide)) u93 93),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk113.1.1.1.2.2.2,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z993,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z993,Z993⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2678 u124 124),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 35 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z1091 u86 86),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1982,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z1982,Z1982⟩,(zu 53 0 [52,61,37] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 61 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1326,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1326,Z1326⟩,⟨(R Z2097 u112 112),(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z392,(zp true [25,41] [32] 0 1 (by decide)),Z392,Z392⟩,⟨(R (R Z1568 u78 78) u93 93),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u16 Z785 16),(zp true [7,38,55] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1780,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u124 124),Z1780,Z1780⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1159,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨Z2006,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2006,Z2006⟩,(zl 53 1 [52,55,49,61,37] (by decide))⟩,⟨⟨(R u22 Z266 22),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u92 Z1349 92),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2195,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2195,Z2195⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z469,(R (zp true [7,11,26] [] 0 0 (by decide)) u76 76),Z469,Z469⟩,⟨Z1585,(zp true [14,31,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R u22 Z894 22),(R (R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u76 76) u78 78) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1840,(zp true [37,38,55] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.1.2.2,(zp false [24,30,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 48 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1189,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1189,Z1189⟩,⟨Z2050,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2050,Z2050⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z328,(R (R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78) u93 93),Z328,Z328⟩,⟨(R u92 Z1395 92),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1616,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1616,Z1616⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [20,39,51] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨Z968,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z968,Z968⟩,⟨Z1880,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1880,Z1880⟩,⟨Z2647,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z2647,Z2647⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 57 0 (by decide)),Z161,Z161⟩,⟨Z1290,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1290,Z1290⟩,⟨Z2066,(zp false [5,24,53] [] 0 0 (by decide)),Z2066,Z2066⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z349,(R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u78 78),Z349,Z349⟩,⟨Z1489,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1489,Z1489⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,24,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,25,26] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,31,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z1018,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z1018,Z1018⟩,⟨Z1943,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1101 22),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1986,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1986,Z1986⟩,(R u22 (zu 53 0 [55,61,21] (by decide)) 22)⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 62 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u92 Z1334 92),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1573,(zp true [14,25,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨bk43.1.1.2.1.2.2,(zp true [31,35,55] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 42 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1163,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78),Z1163,Z1163⟩,⟨Z2021,(zp false [3,24,29] [] 0 0 (by decide)),Z2021,Z2021⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R (zp true [11,13] [32] 0 0 (by decide)) u14 14) u76 76) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1353,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1353,Z1353⟩,⟨Z2203,(zp false [9,24,29] [] 0 0 (by decide)),Z2203,Z2203⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z480 u14 14),(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1589,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1589,Z1589⟩,⟨bk109.2.1.2.1.1,(zp false [20,24,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R Z930 u86 86),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u76 76) u93 93),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1849,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.1,(zp false [29,30,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 51 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1195 u88 88),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2054,(zp false [5,20,30] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z332,(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),Z332,Z332⟩,⟨(R u92 Z1441 92),(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1620 u93 93),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z980,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u93 93),Z980,Z980⟩,⟨Z1885,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1885,Z1885⟩,⟨Z2661,(zp false [29,53,54] [] 0 0 (by decide)),Z2661,Z2661⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 59 0 (by decide)),Z173,Z173⟩,⟨Z1304,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1304,Z1304⟩,⟨Z2072,(zp false [5,30,53] [] 0 0 (by decide)),Z2072,Z2072⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u22 Z1521 22),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z750,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z750,Z750⟩,⟨Z1742,(zp true [25,26,37] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.2,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z1025,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1025,Z1025⟩,⟨Z1964,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1964,Z1964⟩,bk113.2.2.1.2.1,(zb 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1105 22),(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1990,(zp false [3,17,57] [] 0 0 (by decide)),Z1990,Z1990⟩,(zl 53 0 [52,55,49,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1340,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1340,Z1340⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z429,(R (R (zp true [28,59] [32] 0 1 (by decide)) u93 93) u124 124),Z429,Z429⟩,⟨Z1577,(zp true [14,26,35] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u76 76) u78 78) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 47 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1168,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78),Z1168,Z1168⟩,⟨Z2038,(zp false [3,29,51] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1375,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1375,Z1375⟩,⟨bk43.1.2.2.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨Z505,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z505,Z505⟩,⟨Z1597,(zp true [19,22,26] [] 0 0 (by decide)),Z1597,Z1597⟩,⟨bk45.2.2.1.1.1,(zp false [20,29,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨(R Z934 u86 86),(R (zp true [11,19,22] [] 0 0 (by decide)) u76 76),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1858,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.1,(zp false [29,30,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2058,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2058,Z2058⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z336,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z336,Z336⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,14,55] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u16 Z1628 16),(zp true [22,26,38] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2456 u64 64),(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z986,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u76 76) u93 93),Z986,Z986⟩,⟨Z1889,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1889,Z1889⟩,⟨Z2670,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z2670,Z2670⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 59 3 (by decide)),Z180,Z180⟩,⟨Z1312,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1312,Z1312⟩,⟨Z2081,(zp false [5,53,57] [] 0 0 (by decide)),Z2081,Z2081⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R u16 Z362 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u22 Z1528 22),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [7,35,37] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1768,(zp true [25,35,37] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩,⟨⟨(R u92 Z1035 92),(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1969,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u64 64) u88 88),Z1969,Z1969⟩,bk113.2.2.2.1.1,(zb 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 34 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u22 Z1051 22),(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1979,(zp false [30,53] [46] 0 1 (by decide)),Z1979,Z1979⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R Z191 u76 76),(zb 61 0 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1317,(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2091,(zp false [6,20,29] [] 0 0 (by decide)),Z2091,Z2091⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨Z380,(zp true [14,61] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1558,(zp true [14,22,26] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨bk45.1.2.2.2.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R u16 Z782 16),(zp true [7,35,62] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1775,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk49.1.2.1.2.1,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u22 Z1117 22) u24 24),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨Z1995,(zp false [3,20,39] [] 0 0 (by decide)),Z1995,Z1995⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z247,(zp true [7,14] [32] 0 1 (by decide)),Z247,Z247⟩,⟨(R u92 Z1346 92),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2177,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2177,Z2177⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1582,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1582,Z1582⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1833,(zp true [35,41,55] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.1.2.2.2,(zp false [24,29,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1186,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z2047,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z2047,Z2047⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨Z320,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z320,Z320⟩,⟨(R u92 Z1388 92),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1607,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1607,Z1607⟩,⟨bk109.2.1.2.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z959,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u112 112),Z959,Z959⟩,⟨Z1875,(zp false [6,30] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2639,(zp false [29,39,51] [] 0 0 (by decide)),Z2639,Z2639⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 55 3 (by decide)),Z158,Z158⟩,⟨Z1279,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1279,Z1279⟩,⟨Z2063,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2063,Z2063⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z345,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),Z345,Z345⟩,⟨Z1477,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),Z1477,Z1477⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,22,26] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z999,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2679 u124 124),(zp false [51,53,57] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1983,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1983,Z1983⟩,(R u22 (zu 53 0 [52,61,21] (by decide)) 22)⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 61 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1327,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1327,Z1327⟩,⟨(R Z2099 u112 112),(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(zp true [14,22,62] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1781,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1781,Z1781⟩,⟨bk113.1.2.2.1.1,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 42 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1160,(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1160,Z1160⟩,⟨Z2017,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2017,Z2017⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86)⟩,⟨⟨(R Z269 u14 14),(zp true [7,61] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1350,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),Z1350,Z1350⟩,⟨Z2199,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2199,Z2199⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨Z474,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u76 76) u112 112),Z474,Z474⟩,⟨Z1586,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1586,Z1586⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [20,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨Z907,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z907,Z907⟩,⟨Z1841,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1841,Z1841⟩,⟨bk113.2.1.2.2.1,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 50 3 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1190,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z2051,(zp false [5,17,30] [] 0 0 (by decide)),Z2051,Z2051⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z329,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),Z329,Z329⟩,⟨Z1404,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1404,Z1404⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1617,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [20,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z969,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u76 76) u93 93),Z969,Z969⟩,⟨Z1882,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1882,Z1882⟩,⟨Z2648,(zp false [29,51,53] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 57 3 (by decide)),Z164,Z164⟩,⟨Z1296,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78),Z1296,Z1296⟩,⟨Z2067,(zp false [5,29,30] [] 0 0 (by decide)),Z2067,Z2067⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z352,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),Z352,Z352⟩,⟨Z1490,(R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78),Z1490,Z1490⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zp true [7,25,37] [] 0 0 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z1019,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),Z1019,Z1019⟩,⟨Z1955,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),Z1955,Z1955⟩,bk49.2.1.2.2.2.2,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 Z1102 22),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1987,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1987,Z1987⟩,(R u22 (zu 53 0 [55,37,21] (by decide)) 22)⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 6 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u92 Z1335 92),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [9,17,24] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1574,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1574,Z1574⟩,⟨bk45.1.2.1.2.1,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.1,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1164,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78),Z1164,Z1164⟩,⟨Z2022,(zp false [3,29,30] [] 0 0 (by decide)),Z2022,Z2022⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86)⟩,⟨⟨(R Z296 u86 86),(R (R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u76 76) u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1358,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1358,Z1358⟩,⟨Z2204,(zp false [9,24,30] [] 0 0 (by decide)),Z2204,Z2204⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1590,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1590,Z1590⟩,⟨(R u109 Z2328 109),(zp false [20,24,30] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R Z931 u86 86),(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1850,(zp true [38,41,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 51 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2055,(zp false [5,20,33] [] 0 0 (by decide)),Z2055,Z2055⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z333,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),Z333,Z333⟩,⟨(R u92 Z1444 92),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,14,19] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1621 u93 93),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z983,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z983,Z983⟩,⟨Z1886,(zp false [17,24] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2664,(zp false [29,53,57] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 59 1 (by decide)),Z174,Z174⟩,⟨(R Z1305 u93 93),(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2076,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2076,Z2076⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨Z357,(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),Z357,Z357⟩,⟨Z1523,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1523,Z1523⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨Z761,(zp true [7,31,35] [] 0 0 (by decide)),Z761,Z761⟩,⟨Z1754,(zp true [25,26,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u92 Z1029 92),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u76 76) u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1965,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),Z1965,Z1965⟩,bk113.2.2.1.1.2.2,(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u22 Z1112 22),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1991,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1991,Z1991⟩,(zu 53 1 [52,55,61] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1341,(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1341,Z1341⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [9,18,23] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk49.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1578,(zp true [14,26,37] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.2.2.1,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.1.2,(zp true [35,37,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 8 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1170 u24 24),(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2041,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2041,Z2041⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z300,(R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78),Z300,Z300⟩,⟨(R Z1383 u28 28),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1603,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1603,Z1603⟩,⟨bk45.2.2.1.1.2.2,(zp false [20,29,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z936,(R (zp true [11,19,25] [] 0 0 (by decide)) u76 76),Z936,Z936⟩,⟨Z1859,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1859,Z1859⟩,⟨Z2626,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z2626,Z2626⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1254,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z1254,Z1254⟩,⟨Z2059,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2059,Z2059⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z340,(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),Z340,Z340⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk43.2.2.2.1.2.2⟩,⟨⟨(R u16 Z566 16),(zp true [7,14,61] [] 0 0 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R (R (zp false [23,24,33] [] 0 0 (by decide)) u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨Z988,(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u76 76) u93 93) u112 112),Z988,Z988⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2673,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z2673,Z2673⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z183,(zb 59 4 (by decide)),Z183,Z183⟩,⟨Z1313,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1313,Z1313⟩,⟨Z2082,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),Z2082,Z2082⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u16 Z364 16),(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u22 Z1530 22),(zp true [14,19,31] [] 0 0 (by decide)),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R Z773 u80 80),(zp true [7,35,38] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1770,(zp true [25,37,38] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R Z1038 u88 88),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1970,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u64 64) u88 88),Z1970,Z1970⟩,bk113.2.2.1.2.2.2,(zb 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 35 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1089 u86 86) u93 93),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u124 124),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1980,(zp false [30,54] [40] 1 0 (by decide)),Z1980,Z1980⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R Z192 u76 76),(zb 61 1 (by decide)),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1324,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1324,Z1324⟩,⟨Z2094,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2094,Z2094⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨Z383,(zp true [25,26] [16] 0 0 (by decide)),Z383,Z383⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨bk45.1.2.2.2.1,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u16 Z783 16),(zp true [7,37,38] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1777,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1777,Z1777⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 41 3 (by decide)),Z35,Z35⟩,⟨(R (R u22 Z1119 22) u24 24),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z2002,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2002,Z2002⟩,(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨(R u22 Z257 22),(zp true [7,37] [32] 0 1 (by decide)),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u92 Z1347 92),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2178,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2178,Z2178⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z455,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z455,Z455⟩,⟨Z1583,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1583,Z1583⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u76 76) u78 78) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1837,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 48 1 (by decide)),Z87,Z87⟩,⟨Z1187,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1187,Z1187⟩,⟨Z2048,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z2048,Z2048⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨Z324,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z324,Z324⟩,⟨(R u92 Z1391 92),(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1608,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1608,Z1608⟩,⟨bk109.2.1.2.2.2.1,(zp false [20,33,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z960,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z960,Z960⟩,⟨Z1876,(zp false [9,17] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2645,(zp false [29,39,53] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨Z159,(m.conC 9 (by decide)),Z159,Z159⟩,⟨Z1283,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1283,Z1283⟩,⟨Z2064,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2064,Z2064⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z346,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),Z346,Z346⟩,⟨Z1487,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2241 107),(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [7,22,28] [] 0 0 (by decide)) u93 93),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z1005,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u76 76) u124 124),Z1005,Z1005⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2680 u124 124),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z1094 u93 93),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1984,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),Z1984,Z1984⟩,(zu 53 0 [55,49,37] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 61 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1330 u28 28),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2100 u112 112),(zp false [6,29,30] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R Z401 u80 80),(zp true [25,61] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z787 16),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1782,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 42 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1161,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨Z2018,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2018,Z2018⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86)⟩,⟨⟨Z277,(R (R (R (zp true [11,13] [16] 0 0 (by decide)) u14 14) u76 76) u78 78),Z277,Z277⟩,⟨Z1351,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1351,Z1351⟩,⟨Z2201,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2201,Z2201⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z475,(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),Z475,Z475⟩,⟨Z1587,(zp true [14,37,55] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨Z923,(R (R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z923,Z923⟩,⟨Z1843,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1843,Z1843⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1191,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z2052,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2052,Z2052⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z330,(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),Z330,Z330⟩,⟨Z1412,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1618,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z972,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z972,Z972⟩,⟨Z1883,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z1883,Z1883⟩,⟨Z2651,(zp false [29,51,54] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 57 4 (by decide)),Z166,Z166⟩,⟨(R Z1301 u93 93),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2068,(zp false [5,29,33] [] 0 0 (by decide)),Z2068,Z2068⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z353,(R (R (R (zp true [13,59] [32] 0 0 (by decide)) u14 14) u78 78) u124 124),Z353,Z353⟩,⟨Z1519,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78),Z1519,Z1519⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z724,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨(R u92 Z1023 92),(R (R (zp true [11,35,59] [] 0 0 (by decide)) u76 76) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1959,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),Z1959,Z1959⟩,bk49.2.2.1.2.1,(zb 31 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 38 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u22 Z1103 22),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1988,(zp false [3,17,29] [] 0 0 (by decide)),Z1988,Z1988⟩,(R u22 (zu 53 0 [49,61,21] (by decide)) 22)⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 62 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u92 Z1336 92),(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,17,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1575,(zp true [14,25,55] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.1.1.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z797 16),(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1165,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨Z2026,(zp false [3,29,33] [] 0 0 (by decide)),Z2026,Z2026⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1360,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1360,Z1360⟩,⟨Z2205,(zp false [9,24,57] [] 0 0 (by decide)),Z2205,Z2205⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1591,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1591,Z1591⟩,⟨Z2329,(zp false [20,24,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R Z932 u86 86),(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1853,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.2,(zp false [29,30,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 52 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2056,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2056,Z2056⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z334,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),Z334,Z334⟩,⟨(R u92 Z1450 92),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,14,22] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1622 u93 93),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z984,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u76 76) u124 124),Z984,Z984⟩,⟨Z1887,(zp false [17,30] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2666,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z2666,Z2666⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 59 2 (by decide)),Z177,Z177⟩,⟨(R Z1306 u93 93),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2078,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Z2078,Z2078⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u22 Z1524 22),(zp true [14,19,22] [] 0 0 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z764,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z764,Z764⟩,⟨Z1755,(zp true [25,26,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩,⟨⟨(R u92 Z1030 92),(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1966,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),Z1966,Z1966⟩,bk113.2.2.1.1.2.1,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 39 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1113 22),(R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1992,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1992,Z1992⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1342,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),Z1342,Z1342⟩,⟨Z2155,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2155,Z2155⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1579,(zp true [14,26,38] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.1.1,(zp true [35,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.1,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 47 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z1171 u24 24),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2043,(zp false [3,30,53] [] 0 0 (by decide)),Z2043,Z2043⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z310,(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78),Z310,Z310⟩,⟨(R Z1384 u28 28),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1604,(zp true [19,22,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk45.2.1.2.2.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z941,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u93 93),Z941,Z941⟩,⟨Z1862,(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1862,Z1862⟩,⟨Z2628,(zp false [29,33,39] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 21 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 54 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1255,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1255,Z1255⟩,⟨Z2060,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2060,Z2060⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z341,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),Z341,Z341⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u16 Z576 16),(zp true [7,14,62] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1652 92),(zp true [22,26,62] [] 0 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z989,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u76 76) u93 93),Z989,Z989⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2675 u124 124),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z186,(zb 59 5 (by decide)),Z186,Z186⟩,⟨Z1314,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1314,Z1314⟩,⟨Z2085,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2085,Z2085⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z366,(zp true [14,55] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1532,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1532,Z1532⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.2.1.2.1⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1771,(zp true [25,37,61] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨Z1042,(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112) u124 124),Z1042,Z1042⟩,⟨Z1972,(zp false [29,30] [40] 0 0 (by decide)),Z1972,Z1972⟩,bk113.2.2.1.2.2.1,(zb 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z1090 u86 86) u93 93),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z1981,(R (zp false [33,63] [40] 0 0 (by decide)) u64 64),Z1981,Z1981⟩,(zu 53 0 [52,55,37] (by decide))⟩,⟨⟨(R Z193 u76 76),(m.conC 7 (by decide)),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1325,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1325,Z1325⟩,⟨(R Z2096 u112 112),(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨Z386,(zp true [25,26] [32] 0 0 (by decide)),Z386,Z386⟩,⟨(R (R Z1567 u86 86) u93 93),(zp true [14,22,31] [] 0 0 (by decide)),(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [18,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u16 Z784 16),(zp true [7,37,55] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1778,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1148,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨Z2003,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2003,Z2003⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨(R u22 Z263 22),(zp true [7,55] [32] 0 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u92 Z1348 92),(R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2179,(R (R (zp false [9,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2179,Z2179⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z459,(R (zp true [7,11,19] [] 0 0 (by decide)) u76 76),Z459,Z459⟩,⟨Z1584,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1838,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1838,Z1838⟩,⟨Z2600,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z2600,Z2600⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1188,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z2049,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z2049,Z2049⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z325,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z325,Z325⟩,⟨(R u92 Z1393 92),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2225 43),(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1615,(zp true [19,26,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk109.2.1.2.1.2,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z967,(R (zp true [11,22,25] [] 0 0 (by decide)) u76 76),Z967,Z967⟩,⟨Z1879,(zp false [9,17] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨Z2646,(zp false [29,39,54] [] 0 0 (by decide)),Z2646,Z2646⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 55 4 (by decide)),Z160,Z160⟩,⟨Z1284,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z1284,Z1284⟩,⟨Z2065,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2065,Z2065⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z348,(R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u78 78),Z348,Z348⟩,⟨Z1488,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1488,Z1488⟩,⟨Z2242,(zp false [17,24,29] [] 0 0 (by decide)),Z2242,Z2242⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,22,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u92 Z1017 92),(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1939,(R (R (zp false [23,30] [40] 1 0 (by decide)) u24 24) u88 88),Z1939,Z1939⟩,⟨Z2681,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1100 22),(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1985,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z1985,Z1985⟩,(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 61 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2101 u112 112),(zp false [6,39,51] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨(R Z402 u88 88),(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1572,(zp true [14,25,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1784,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 42 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1162,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78),Z1162,Z1162⟩,⟨Z2020,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2020,Z2020⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86)⟩,⟨⟨Z286,(R (R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u76 76) u78 78),Z286,Z286⟩,⟨Z1352,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1352,Z1352⟩,⟨Z2202,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2202,Z2202⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨Z479,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u76 76) u124 124),Z479,Z479⟩,⟨Z1588,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1588,Z1588⟩,⟨bk109.1.2.1.1.2,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨Z924,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z924,Z924⟩,⟨Z1847,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1847,Z1847⟩,⟨bk113.2.1.2.1.1,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 15 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1193,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z1193,Z1193⟩,⟨Z2053,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2053,Z2053⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z331,(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),Z331,Z331⟩,⟨(R u92 Z1440 92),(R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk107.2.1.1.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1619 u93 93),(zp true [19,31,62] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [20,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z979,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u93 93),Z979,Z979⟩,⟨Z1884,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1884,Z1884⟩,⟨Z2660,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z2660,Z2660⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨Z167,(m.conC 2 (by decide)),Z167,Z167⟩,⟨(R Z1302 u93 93),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2069,(zp false [5,29,51] [] 0 0 (by decide)),Z2069,Z2069⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z354,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),Z354,Z354⟩,⟨Z1520,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1520,Z1520⟩,⟨bk43.2.1.2.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u16 Z732 16),(zp true [7,26,62] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1731,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨(R u92 Z1024 92),(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1962,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),Z1962,Z1962⟩,(zl 52 0 [53,54,60,36,20] (by decide)),(zb 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 Z1104 22),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1989,(zp false [3,17,33] [] 0 0 (by decide)),Z1989,Z1989⟩,(R u22 (zu 53 0 [61,37,21] (by decide)) 22)⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u92 Z1337 92),(R (R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,17,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1576,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1576,Z1576⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1807,(zp true [35,37,38] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1167,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1167,Z1167⟩,⟨Z2032,(zp false [3,29,39] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 54 0 [55,52,38] (by decide))⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1371,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78),Z1371,Z1371⟩,⟨Z2206,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2206,Z2206⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z495,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨Z1592,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1592,Z1592⟩,⟨bk45.2.2.1.1.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z933,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z933,Z933⟩,⟨Z1856,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.2,(zp false [29,30,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 53 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2057,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2057,Z2057⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z335,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z335,Z335⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk43.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1625,(zp true [22,26,37] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z985,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z985,Z985⟩,⟨Z1888,(zp false [17,57] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2667,(zp false [30,39,51] [] 0 0 (by decide)),Z2667,Z2667⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z179,(m.conC 8 (by decide)),Z179,Z179⟩,⟨Z1307,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1307,Z1307⟩,⟨Z2079,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2079,Z2079⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z360,(zp true [14,37] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1526,(zp true [14,19,25] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z767,(zp true [7,31,55] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1756,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨Z1031,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z1031,Z1031⟩,⟨Z1967,(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),Z1967,Z1967⟩,bk113.2.2.1.1.1,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u22 Z1114 22),(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1993,(zp false [3,20,29] [] 0 0 (by decide)),Z1993,Z1993⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u92 Z1344 92),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2175,(zp false [9,20,24] [] 0 0 (by decide)),Z2175,Z2175⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [41,61] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1580,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 47 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1172 u24 24),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,(zp false [3,33,53] [] 0 0 (by decide)),Z2044,Z2044⟩,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z314,(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),Z314,Z314⟩,⟨(R Z1385 u28 28),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1605,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1605,Z1605⟩,⟨bk45.2.1.2.2.2.1,(zp false [20,30,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z953,(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),Z953,Z953⟩,⟨Z1863,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1863,Z1863⟩,⟨Z2633,(zp false [29,33,51] [] 0 0 (by decide)),Z2633,Z2633⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 55 0 (by decide)),Z139,Z139⟩,⟨Z1266,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z1266,Z1266⟩,⟨Z2061,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2061,Z2061⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z342,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),Z342,Z342⟩,⟨Z1467,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1658 92),(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z992,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z992,Z992⟩,⟨bk109.1.1.2.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2676 u124 124),(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨(R Z188 u76 76),(m.conC 0 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1315,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1315,Z1315⟩,⟨Z2087,(zp false [6,18,29] [] 0 0 (by decide)),Z2087,Z2087⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R u16 Z368 16),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u22 Z1534 22),(zp true [14,19,62] [] 0 0 (by decide)),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(zp false [18,20,29] [] 0 0 (by decide)),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,bk45.2.2.2.1.1⟩,⟨⟨(R Z775 u80 80),(zp true [7,35,55] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1772,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1772,Z1772⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u22 Z1044 22),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1975,(zp false [29,30] [46] 0 1 (by decide)),Z1975,Z1975⟩,bk113.2.1.2.2.2.2,(zb 33 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
