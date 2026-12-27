import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s20974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006115321614434320) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 1004399483322499084) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206729) (lf 103364830920760) (lf 15101206729) (lf 15101206729)) (lf 2089087)) (node (node (lf 110512261243017) (lf 116553870049308) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770743847) (lf 6494019600652427411464) (lf 34637770743847) (lf 34637770743847)) (node (lf 761931) (lf 6936777503711955402790) (lf 761931) (lf 761931)) (lf 3211569)) (node (node (lf 114908697043081) (lf 100066832859176) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558541550665770) (lf 765688909715030028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15369543845) (lf 855781792983531570) (lf 15369543845) (lf 15369543845)) (lf 3342703)) (node (node (lf 10478164998020038606860) (lf 927847081589604398) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11953940565910645915652) (lf 738671706507608084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040730801) (lf 12215148598))) (node (node (node (lf 1089541) (lf 83566776385560) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 1004406082405629994) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762089264516544363790356) (lf 1099005863165591656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3187075)) (node (node (lf 11476885643) (lf 13825064988) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622121) (lf 7674692286165279014920) (lf 35737416622121) (lf 35737416622121)) (node (lf 794719) (lf 6936768498711723900970) (lf 794719) (lf 794719)) (lf 3375425)) (node (node (lf 117108257235091) (lf 136347495284780) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356211759) (lf 8560145011103226118156) (lf 35738356211759) (lf 35738356211759)) (node (lf 1908841) (lf 1044938474891575356) (lf 1908841) (lf 1908841)) (lf 3211649)) (node (node (lf 106113677910169) (lf 116560447045686) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120437257) (lf 855765300309114900) (lf 44535120437257) (lf 44535120437257)) (lf 1675403390463279188) (lf 954873083104755784))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (node (lf 128654337392778) (lf 116011228299326) (lf 128654337392778) (lf 128654337392778)) (node (lf 1827033) (lf 7010555471708161441828) (lf 1827033) (lf 1827033)) (lf 3440913)) (node (node (lf 113810124972175) (lf 86865311268894) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089971177395601554) (lf 639588120148426764) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 843877) (lf 8560136020396645777450) (lf 843877) (lf 843877)) (lf 3408207)) (node (node (lf 10671546515) (lf 1116992771199516716) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117047) (lf 6936714440123032567822) (lf 140200686117047) (lf 140200686117047)) (lf 15638012073) (lf 89620801224734)) (node (node (lf 417827) (lf 116561655005256) (lf 417827) (lf 417827)) (node (lf 1663115) (lf 91270202982438) (lf 1663115) (lf 1663115)) (lf 16712130791) (lf 711647908914774032))) (node (node (node (lf 40133852274697) (lf 86864505847836) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477755949) (lf 747685508200841224) (lf 59927477755949) (lf 59927477755949)) (node (lf 8120967257) (lf 846766897147379748) (lf 8120967257) (lf 8120967257)) (lf 3490079)) (node (node (lf 44533509398537) (lf 136350046027806) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 6272631652368769122316) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929278100447367282850) (lf 1071953475719856176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408225)) (node (node (lf 720660063086346376) (lf 1144037459110920236) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691421857) (lf 8560136005003482988558) (lf 106115691421857) (lf 106115691421857)) (lf 1639370194860933164) (lf 109964249595948)) (node (node (lf 127005875314855) (lf 927847081589604410) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297862) (lf 1044928582776586282) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905708437736) (lf 1143993478645383184)))) (node (node (node (node (lf 1204357) (lf 83565970948120) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 116009483894820) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712273) (lf 10738303032) (lf 1712273) (lf 1712273)) (lf 140204578824383)) (node (node (lf 7379454317793767399558) (lf 376860) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61027123585067) (lf 6936768480020026228744) (lf 61027123585067) (lf 61027123585067)) (node (lf 614427) (lf 936839987327336486) (lf 614427) (lf 614427)) (lf 3359031)) (node (node (lf 7674638247921714299016) (lf 123156577386536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1548349) (lf 7010555458514021908492) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 855787287454646328) (lf 7449927751) (lf 7449927751)) (lf 3277173)) (node (node (lf 10551960965571011592206) (lf 954873077803057198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15369674949) (lf 6494019607249497178132) (lf 15369674949) (lf 15369674949)) (lf 130857454665904) (lf 12886237248))) (node (node (node (lf 4630585349) (lf 1008889885857513496) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957384) (lf 116010288349232) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1098997070630109380) (lf 7010510435711887654948) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326211)) (node (node (lf 9887652990688889487364) (lf 17046683676) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416572945) (lf 7674701293364533772296) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843423) (lf 9002803834970951778346) (lf 1843423) (lf 1843423)) (lf 3195205)) (node (node (lf 116558434312338) (lf 12885426220) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956079) (lf 738678309348737038) (lf 69823350956079) (lf 69823350956079)) (node (lf 13282128667113555558440) (lf 9003056047545201262654) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878307490117713936)) (node (node (lf 123708011454623) (lf 12885426234) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877768) (lf 801730904363253796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16712114405) (lf 684626311150501904))) (node (node (node (lf 1006706695) (lf 7822239225953552613400) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131661) (lf 6936606350433440595976) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023635) (lf 7010564478907416199204) (lf 2023635) (lf 2023635)) (lf 3408153)) (node (node (lf 927828394321764490) (lf 10603577374) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339772796967) (lf 738678309214519308) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 855777394937020458) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829)) (node (node (lf 1253401) (lf 123151745237036) (lf 1253401) (lf 1253401)) (node (lf 139650863194294) (lf 6936741461720796839950) (lf 139650863194294) (lf 139650863194294)) (lf 7449976939) (lf 954852741804097566)) (node (node (lf 1466531) (lf 136353267253326) (lf 1466531) (lf 1466531)) (node (lf 13960298636) (lf 936839992696242214) (lf 13960298636) (lf 13960298636)) (lf 17114783975) (lf 92368640737296))) (node (node (node (lf 79791760533807327459983364) (lf 1008893184392282140) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 846764700003172360) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901657) (lf 1044925280752042020) (lf 8120901657) (lf 8120901657)) (lf 3309861)) (node (node (lf 10035389090457605734408) (lf 1116979577060016158) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524279136281) (lf 7010501415318493364236) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 846773494217146416) (lf 7047258181) (lf 7047258181)) (lf 3162467)) (node (node (lf 972865490711134344) (lf 12885426222) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115624304800) (lf 738678309751390228) (lf 106115624304800) (lf 106115624304800)) (lf 1957999) (lf 123158389325868)) (node (node (lf 8486322021408760414342) (lf 954876376337989690) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412361) (lf 96767761121328) (lf 53331750412361) (lf 53331750412361)) (lf 136905574121688) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 1143997876691763224) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 122607358967856) (lf 97318121824421) (lf 97318121824421)) (node (lf 696403) (lf 104464342941758) (lf 696403) (lf 696403)) (lf 1148553160883421374)) (node (node (lf 2885804043) (lf 113254932529180) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 792708308456046600) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056403) (lf 7231970444888118886438) (lf 2056403) (lf 2056403)) (lf 3277113)) (node (node (lf 1204243) (lf 9371765736944066543656) (lf 1204243) (lf 1204243)) (node (lf 35738221912093) (lf 846753699786588172) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 882809985133166648) (lf 15638257863) (lf 15638257863)) (lf 3187075)) (node (node (lf 105014166282395) (lf 1144030862041055278) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 792714905525813268) (lf 1630279) (lf 1630279)) (lf 16846332147) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 83566776401944) (lf 4630683653) (lf 4630683653)) (node (lf 25841543503883) (lf 950363986791481392) (lf 25841543503883) (lf 25841543503883)) (node (lf 1098995421161226388) (lf 6567806592340562624548) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 25840603766799) (lf 1144019866924613660) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 8560226073697495678984) (lf 11879653521) (lf 11879653521)) (node (lf 1843297) (lf 801734199408476202) (lf 1843297) (lf 1843297)) (lf 3342661)) (node (node (lf 1677910035) (lf 15033172012) (lf 1677910035) (lf 1677910035)) (node (lf 34638576082975) (lf 846764700405825550) (lf 34638576082975) (lf 34638576082975)) (lf 16712016103) (lf 1144021517937393688)) (node (node (lf 123708011454609) (lf 15033172026) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560226109437932765320) (lf 882795697656070180) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1117027414004498644) (lf 756683904920027152))) (node (node (node (lf 9597689991) (lf 1143997876692008984) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 6936615357632695353352) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630359) (lf 855774093315080228) (lf 1630359) (lf 1630359)) (lf 3391773)) (node (node (lf 9346855575561) (lf 954849988058660894) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 87970325921804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 7010564485504485965872) (lf 1876163) (lf 1876163)) (lf 3424599)) (node (node (lf 10330573028832560988180) (lf 1117002666804314156) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592317) (lf 792711606990929934) (lf 4362592317) (lf 4362592317)) (lf 16846282987) (lf 11275624488)) (node (node (lf 125905424130181) (lf 139652204838996) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535523139599) (lf 1098969579281874982) (lf 44535523139599) (lf 44535523139599)) (lf 2039929) (lf 9371702673355143708688))) (node (node (node (lf 79791760605869320014209028) (lf 11274616860) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 34637904994347) (lf 87970057912328) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564368537) (lf 6936741474914936373286) (lf 14564368537) (lf 14564368537)) (lf 3309863)) (node (node (lf 88520417992841) (lf 9371900839435329765406) (lf 88520417992841) (lf 88520417992841)) (node (lf 11511056563710617518104) (lf 6494001588452941152268) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7315693605) (lf 9002866888664269963312) (lf 7315693605) (lf 7315693605)) (lf 3228009)) (node (node (lf 3959660571) (lf 15033172014) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 87970862792724) (lf 614467) (lf 614467)) (lf 17114718443) (lf 1597486)) (node (node (lf 31338833174565) (lf 9150512907644345892928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1513254010252492816) (lf 1044931881311469616) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2056427) (lf 116557896908816)))) (node (node (node (node (lf 1597579) (lf 92369177608216) (lf 1597579) (lf 1597579)) (node (lf 128104984289447) (lf 950363985986175012) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728659) (lf 1098986071956291652) (lf 1728659) (lf 1728659)) (lf 8523620417)) (node (node (lf 11476770955) (lf 12214255644) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 7674647250169005228040) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1126021966727823514) (lf 8781496947082539794470) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3473723)) (node (node (lf 12013707411) (lf 100059182383148) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 7674692288364302270476) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 8560145037491505184828) (lf 16040911015) (lf 16040911015)) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 12214288438) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 936830091722686484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9224480056519836713138) (lf 17046986878))) (node (node (node (lf 13221568645) (lf 10201022488) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 122607492759602) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 581655) (lf 765702103854563364) (lf 581655) (lf 581655)) (lf 3162383)) (node (node (lf 81604190059559036492267526) (lf 92369580261406) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 63225610002451) (lf 720654015100207116) (lf 63225610002451) (lf 63225610002451)) (node (lf 1013431976446263456) (lf 93465736577066) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457353)) (node (node (lf 10268893331) (lf 900819985864507436) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672815) (lf 1044923084010487822) (lf 69823216672815) (lf 69823216672815)) (lf 15638241481) (lf 1335324)) (node (node (lf 1008911880453030032) (lf 116561118134336) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663051) (lf 1071946882005975076) (lf 1663051) (lf 1663051)) (lf 8523800679) (lf 927820693310242832))) (node (node (node (lf 11208417415) (lf 9150512885654113337368) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350181) (lf 6493920521460625080328) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510288981) (lf 7010609514903689986084) (lf 6510288981) (lf 6510288981)) (lf 3359007)) (node (node (lf 44533509398543) (lf 109961766567966) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107989974220161174) (lf 1044923083876270092) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990891) (lf 855780690384846896) (lf 1990891) (lf 1990891)) (lf 3490139)) (node (node (lf 88520954929289) (lf 1144027563506122796) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362575929) (lf 936826793187803150) (lf 4362575929) (lf 4362575929)) (lf 15772246187) (lf 1597484)) (node (node (lf 125355399856260) (lf 954863182198292534) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929465358) (lf 846770199171924010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121032761) (lf 79168729874448))) (node (node (node (lf 84122371432581) (lf 1144006672784883740) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 7010501413119470108680) (lf 61026184060967) (lf 61026184060967)) (node (lf 16711885001) (lf 7010555472807673069606) (lf 16711885001) (lf 16711885001)) (lf 3309867)) (node (node (lf 114909770817679) (lf 819747494782418984) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638710399019) (lf 6567806579146423091212) (lf 34638710399019) (lf 34638710399019)) (node (lf 15638241477) (lf 855781789896474674) (lf 15638241477) (lf 15638241477)) (lf 3195245)) (node (node (lf 86871821664394) (lf 954863182198259758) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613893) (lf 1044923084413141012) (lf 1613893) (lf 1613893)) (lf 17114718415) (lf 116559171977262)) (node (node (lf 31338833174537) (lf 9372062992111659581512) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448521) (lf 97867272749106) (lf 14027448521) (lf 14027448521)) (lf 2048244) (lf 864770297587777552))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150449830861283524624) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 1004399483456716814) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712329) (lf 104464342564920) (lf 1712329) (lf 1712329)) (lf 8523833407)) (node (node (lf 6198790635083801870468) (lf 123151745122332) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841409253391) (lf 6936741458422261956616) (lf 25841409253391) (lf 25841409253391)) (node (lf 761883) (lf 8560090982201348735014) (lf 761883) (lf 761883)) (lf 3244337)) (node (node (lf 97317584773261) (lf 11274764328) (lf 97317584773261) (lf 97317584773261)) (node (lf 94905178124558541550665754) (lf 6567833600744187363340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 9002866889763781591090) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 85837127663780156267462668) (lf 1008911876090232878) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295834821) (lf 6936714443421567451156) (lf 14295834821) (lf 14295834821)) (lf 15638077617) (lf 13087719478))) (node (node (node (lf 872488965) (lf 900803493190008856) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 122606955888682) (lf 128104984289417) (lf 128104984289417)) (node (lf 102762974726248130400632852) (lf 134151156957292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3219847)) (node (node (lf 13624500363) (lf 14227767324) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 8560136001704948105224) (lf 26941189333009) (lf 26941189333009)) (node (lf 778319) (lf 7010555475006696325162) (lf 778319) (lf 778319)) (lf 3440961)) (node (node (lf 117108257235077) (lf 139646432821292) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356211743) (lf 855760902262603788) (lf 35738356211743) (lf 35738356211743)) (node (lf 66527500509225) (lf 8781695117560772362300) (lf 66527500509225) (lf 66527500509225)) (lf 107212047613968)) (node (node (lf 123705863954585) (lf 123157516910646) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259970569) (lf 747687708834709540) (lf 57729259970569) (lf 57729259970569)) (lf 1675405039932047444) (lf 1008922877850550356))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (node (lf 128654337392778) (lf 122608298065982) (lf 128654337392778) (lf 128654337392778)) (node (lf 1777863) (lf 7674638258362913259556) (lf 1777863) (lf 1777863)) (lf 3457297)) (node (node (lf 113810124955787) (lf 900806791724892190) (lf 113810124955787) (lf 113810124955787)) (node (lf 133052920774802) (lf 8781289767206029213708) (lf 133052920774802) (lf 133052920774802)) (node (lf 876645) (lf 846770195682263082) (lf 876645) (lf 876645)) (lf 3457359)) (node (node (lf 12282159251) (lf 1144014369366392876) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 738668411462385678) (lf 140200686117023) (lf 140200686117023)) (lf 136904835670185) (lf 107212987269150)) (node (node (lf 1351843) (lf 123158724870216) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 846768000148668454) (lf 15772278987) (lf 15772278987)) (lf 16712130743) (lf 86871082516496))) (node (node (node (lf 40134926016521) (lf 10603446300) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416781) (lf 765699906710355976) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510288921) (lf 8781496945983028166692) (lf 6510288921) (lf 6510288921)) (lf 3178789)) (node (node (lf 10035389073414974177288) (lf 139648580960286) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023607) (lf 6493992581253686394892) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 1098975073886732336) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 7969714099905612644488) (lf 1144050653250650156) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691323553) (lf 846754802519474190) (lf 106115691323553) (lf 106115691323553)) (lf 200118431989804) (lf 116559171977260)) (node (node (lf 819747502366670982) (lf 954873077803057210) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8191291231262545068174) (lf 93469226663978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905708437720) (lf 9664053264)))) (node (node (node (node (lf 1335429) (lf 10200776728) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 122606553661476) (lf 31339370061833) (lf 31339370061833)) (node (lf 15101206729) (lf 134151156957240) (lf 15101206729) (lf 15101206729)) (lf 1148555360443678942)) (node (node (lf 7379454317793767399556) (lf 100059182383132) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049810447) (lf 7010555456314998652936) (lf 61026049810447) (lf 61026049810447)) (node (lf 1007643) (lf 1044926379994841126) (lf 1007643) (lf 1007643)) (lf 3424567)) (node (node (lf 7674638256168252850316) (lf 136350717116456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35738222026797) (lf 792710507479302156) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449927719) (lf 1044938474622779448) (lf 7449927719) (lf 7449927719)) (lf 3342709)) (node (node (lf 10551960982613777399830) (lf 954876376337989678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14295801989) (lf 765693304271880212) (lf 14295801989) (lf 14295801989)) (lf 15973613744) (lf 13087801408))) (node (node (node (lf 2483134469) (lf 1116976278525018136) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915941000) (lf 122607358115888) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 972894631594852500) (lf 7674593222366639472676) (lf 972894631594852500) (lf 972894631594852500)) (lf 3350935)) (node (node (lf 9731940485) (lf 954868679756480540) (lf 9731940485) (lf 9731940485)) (node (lf 11215908654132681343016) (lf 855758703239348232) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1827023) (lf 801734195918815274) (lf 1827023) (lf 1827023)) (lf 3227973)) (node (node (lf 116558232961156) (lf 13422362668) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576148527) (lf 747685508603494414) (lf 34638576148527) (lf 34638576148527)) (node (lf 108807751456828358694338600) (lf 1098982770468552766) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 10939990040)) (node (node (lf 106113677861009) (lf 13422362682) (lf 106113677861009) (lf 106113677861009)) (node (lf 128106595147913) (lf 90170691354660) (lf 128106595147913) (lf 128106595147913)) (lf 16712114389) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 8264961083723387158552) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416811) (lf 7010393326728413020168) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728663) (lf 8560090981101837107236) (lf 1728663) (lf 1728663)) (lf 3424537)) (node (node (lf 927828394321764486) (lf 819741997224280094) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638441930791) (lf 747685508469276684) (lf 34638441930791) (lf 34638441930791)) (node (lf 1892581) (lf 9002866885365735079978) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 31337759285257) (lf 136347495383084) (lf 31337759285257) (lf 31337759285257)) (node (lf 139650863194270) (lf 792711603501269006) (lf 139650863194270) (lf 139650863194270)) (lf 7315742763) (lf 1116979577059827742)) (node (node (lf 1351717) (lf 139651802185806) (lf 1351717) (lf 1351717)) (node (lf 13557596300) (lf 1044926383753330726) (lf 13557596300) (lf 13557596300)) (lf 17114783927) (lf 7379454313390888255504))) (node (node (node (lf 79791760605864921497911300) (lf 1116979577059786780) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723149) (lf 882793497022201864) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101272277) (lf 6494019617145101828134) (lf 15101272277) (lf 15101272277)) (lf 3326245)) (node (node (lf 79724190736521) (lf 1144001175226892318) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953443865) (lf 8560027917512914272268) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258149) (lf 7231979457584931782704) (lf 7047258149) (lf 7047258149)) (lf 3309923)) (node (node (lf 972865490711117960) (lf 13422362670) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115624206496) (lf 765699907515662356) (lf 106115624206496) (lf 106115624206496)) (lf 69826438094895) (lf 139648916504620)) (node (node (lf 1035927981061849222) (lf 1117005965339246650) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523123217) (lf 846773497706807344) (lf 44535523123217) (lf 44535523123217)) (lf 8523833403) (lf 9664151568)))) (node (node (node (node (lf 1597575) (lf 711652306961285144) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 14161281132) (lf 92919941079177) (lf 92919941079177)) (node (lf 1745107) (lf 936856485370658884) (lf 1745107) (lf 1745107)) (lf 9408965512754617893054)) (node (node (lf 5033517067) (lf 123151745138716) (lf 5033517067) (lf 5033517067)) (node (lf 61027123585039) (lf 8781442887394336833544) (lf 61027123585039) (lf 61027123585039)) (node (lf 2056395) (lf 7674692302657953431590) (lf 2056395) (lf 2056395)) (lf 3359035)) (node (node (lf 3422724115) (lf 1144006672785031208) (lf 3422724115) (lf 3422724115)) (node (lf 1423172670715281452) (lf 855760899175546892) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15638257831) (lf 936853181466918968) (lf 15638257831) (lf 15638257831)) (lf 3219847)) (node (node (lf 105014166282383) (lf 1117015860944044078) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302198343) (lf 8781442893991406600212) (lf 5302198343) (lf 5302198343)) (lf 16443662515) (lf 15033983072))) (node (node (node (lf 9463472261) (lf 954846689523777560) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 1004407182319927344) (lf 58827831894059) (lf 58827831894059)) (node (lf 729159) (lf 765702100364902436) (lf 729159) (lf 729159)) (lf 3326217)) (node (node (lf 43432789811215) (lf 1117015860944044060) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460881) (lf 936823496532164616) (lf 12953460881) (lf 12953460881)) (node (lf 12986944728738600517712) (lf 846770192461004842) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375433)) (node (node (lf 2080579607) (lf 16643981356) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705583) (lf 855771899660582926) (lf 69823216705583) (lf 69823216705583)) (lf 15638257833) (lf 10939105308)) (node (node (lf 864779649745617040) (lf 16643981370) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560262138234951729288) (lf 936838893184614436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8121147507) (lf 79167924437008))) (node (node (node (lf 11208302727) (lf 7822320290746845429784) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 7674485120582419595272) (lf 33538124898317) (lf 33538124898317)) (node (lf 2023575) (lf 936838887815708708) (lf 2023575) (lf 2023575)) (lf 3440925)) (node (node (lf 26939175854093) (lf 100066161770526) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642841255) (lf 846764700271607820) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925351) (lf 801737497943359536) (lf 1925351) (lf 1925351)) (lf 3473751)) (node (node (lf 10330573028832560988168) (lf 1144024264971190316) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592313) (lf 801718802756026382) (lf 4362592313) (lf 4362592313)) (lf 16040943819) (lf 13087604776)) (node (node (lf 92370051022980) (lf 136354475212896) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535523106831) (lf 792727003643379754) (lf 44535523106831) (lf 44535523106831)) (lf 8121131113) (lf 79167924568080))) (node (node (node (lf 84122371432583) (lf 864783491727163420) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189349391) (lf 1098966279136378888) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101272265) (lf 7010528451209908797478) (lf 15101272265) (lf 15101272265)) (lf 3326247)) (node (node (lf 97316511015049) (lf 9372062969021915398174) (lf 97316511015049) (lf 97316511015049)) (node (lf 11511308769138242404392) (lf 6936723446222775697420) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7852564549) (lf 9003056039848619868208) (lf 7852564549) (lf 7852564549)) (lf 3260777)) (node (node (lf 3959676955) (lf 16643981358) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 846764700808478740) (lf 1614019) (lf 1614019)) (lf 16040943823) (lf 100066497314862)) (node (node (lf 22542605918217) (lf 9150539929242110165056) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448521) (lf 96767761547312) (lf 14027448521) (lf 14027448521)) (lf 17114816755) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 83565971079192) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 1004407181514620964) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 1044949473497514064) (lf 1744981) (lf 1744981)) (lf 8120967233)) (node (node (lf 13624254603) (lf 475164) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 846751500763332616) (lf 1450033) (lf 1450033)) (node (lf 6510321749) (lf 7231979452087373643814) (lf 6510321749) (lf 6510321749)) (lf 3506491)) (node (node (lf 12013756563) (lf 3892690988) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244527) (lf 8560136003903971360780) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577781927) (lf 855787290541670460) (lf 16577781927) (lf 16577781927)) (lf 3408255)) (node (node (lf 8191210140627843072142) (lf 105565330604086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 846758101054357524) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 17047249022))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (node (lf 11476942986) (lf 104459175182392) (lf 11476942986) (lf 11476942986)) (node (lf 974871) (lf 6567833613938326896676) (lf 974871) (lf 974871)) (lf 3293455)) (node (node (lf 81605370723237347941498886) (lf 86864505962526) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11289920813158002606098) (lf 6051171644292049518604) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709958062240) (lf 7010609518202224869418) (lf 123709958062240) (lf 123709958062240)) (lf 3539273)) (node (node (lf 10671562903) (lf 927841584031383596) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672799) (lf 87970460565518) (lf 69823216672799) (lf 69823216672799)) (lf 15638241449) (lf 107215269134364)) (node (node (lf 303139) (lf 123158187999296) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 1098968479770247204) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8523800631) (lf 1008885487810871312))) (node (node (node (lf 13356032135) (lf 8265096191712208519192) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 7010429355525432049672) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973385289) (lf 7231970443788607258660) (lf 5973385289) (lf 5973385289)) (lf 3408159)) (node (node (lf 26939175837705) (lf 113260301500446) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986125593821334) (lf 87970326347788) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925315) (lf 936845484885475376) (lf 1925315) (lf 1925315)) (lf 3539291)) (node (node (lf 88520954912905) (lf 1008922871206674476) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543153) (lf 1044913185855307790) (lf 4362543153) (lf 4362543153)) (lf 1126030764498567338) (lf 100066497314860)) (node (node (lf 30239724216359) (lf 7822347328837284118582) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 855777398426681386) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905775554793) (lf 900799095143497744))) (node (node (node (lf 92919001325701) (lf 360476) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637904994319) (lf 6936723444023752441864) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564270233) (lf 7674638259462424887334) (lf 14564270233) (lf 14564270233)) (lf 3457325)) (node (node (lf 114910844559503) (lf 92362869424168) (lf 114910844559503) (lf 114910844559503)) (node (lf 33539064487979) (lf 765688906225369100) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241445) (lf 97863783088178) (lf 15638241445) (lf 15638241445)) (lf 3244397)) (node (node (lf 10478020865789331144716) (lf 1008906378532012078) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940565910847266882) (lf 87970863218708) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1144045712696983758) (lf 123156241842222)) (node (node (lf 57728185999399) (lf 9372062995410194464846) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101206735) (lf 855781796473192498) (lf 15101206735) (lf 15101206735)) (lf 16779215036) (lf 1116971880478621712))))) (node (node (node (node (node (lf 1106053) (lf 9371810759746200797200) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 1004407180038225934) (lf 31338833158153) (lf 31338833158153)) (node (lf 1843409) (lf 107762877497400) (lf 1843409) (lf 1843409)) (lf 8523735103)) (node (node (lf 7379382255801213173892) (lf 136347495268380) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 7674611221371986198536) (lf 61026049810471) (lf 61026049810471)) (node (lf 680011) (lf 846767993437749286) (lf 680011) (lf 680011)) (lf 3162419)) (node (node (lf 114909770817677) (lf 113260972589096) (lf 114909770817677) (lf 114909770817677)) (node (lf 94905178124558541550600218) (lf 792710503989641228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449944167) (lf 1044932977333436466) (lf 7449944167) (lf 7449944167)) (lf 3178869)) (node (node (lf 10478164998020038557708) (lf 1116998268757737518) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13490495621) (lf 6494001592850987663380) (lf 13490495621) (lf 13490495621)) (lf 15973810384) (lf 1335354))) (node (node (node (lf 1409359877) (lf 927825091356885016) (lf 1409359877) (lf 1409359877)) (node (lf 792726454291169416) (lf 950357389721616432) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 134704738771141) (lf 6494001601647080685604) (lf 134704738771141) (lf 134704738771141)) (lf 3252619)) (node (node (lf 1155085) (lf 15033171996) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 846751503984590856) (lf 35737416622097) (lf 35737416622097)) (node (lf 1040479) (lf 792727000153718826) (lf 1040479) (lf 1040479)) (lf 3547567)) (node (node (lf 83572884127876) (lf 12214255660) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956087) (lf 1044912086612508684) (lf 69823350956087) (lf 69823350956087)) (node (lf 13282196222757368004680) (lf 1071960072790048828) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 10939924496)) (node (node (lf 106113677910161) (lf 136351656640566) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729796874249) (lf 765702107344224292) (lf 57729796874249) (lf 57729796874249)) (lf 16712114419) (lf 1144030866671910996))) (node (node (node (lf 13221798021) (lf 136349643374616) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1071979319612260414) (lf 26941055131685) (lf 26941055131685)) (node (lf 2023641) (lf 792723701618835492) (lf 2023641) (lf 2023641)) (lf 3522833)) (node (node (lf 711647915559436422) (lf 1116979577059901470) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1499191) (lf 720657313635139596) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 8781496949281563050026) (lf 876647) (lf 876647)) (lf 3293521)) (node (node (lf 10671546503) (lf 113254932627500) (lf 10671546503) (lf 10671546503)) (node (lf 140200551833759) (lf 8781388847497343172622) (lf 140200551833759) (lf 140200551833759)) (lf 9150634525732254580904) (lf 10940039198)) (node (node (lf 1368227) (lf 139651399532616) (lf 1368227) (lf 1368227)) (node (lf 14027366541) (lf 855775199403425830) (lf 14027366541) (lf 14027366541)) (lf 17114783987) (lf 711647909854298128))) (node (node (node (lf 40134926082057) (lf 86865311154204) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124849165) (lf 792721504474628104) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120901705) (lf 8560145024297365651492) (lf 8120901705) (lf 8120901705)) (lf 3195173)) (node (node (lf 10035389090457605750796) (lf 819741997492781086) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339772715033) (lf 738667308461096972) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315726437) (lf 7010609521500759752752) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 972865490711134356) (lf 12214255662) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115557105825) (lf 8781496933888400261134) (lf 106115557105825) (lf 106115557105825)) (lf 1639370194860933164) (lf 116561319460908)) (node (node (lf 1035927981128999074) (lf 1117002666804314170) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8781650092566125297806) (lf 1071950180540858410) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1121531563521933528) (lf 79168729890832)))) (node (node (node (node (lf 1597573) (lf 900803493189877784) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 116009886548010) (lf 57728186064937) (lf 57728186064937)) (node (lf 123709085524113) (lf 1044938478381236284) (lf 123709085524113) (lf 123709085524113)) (lf 1148555360443547838)) (node (node (lf 1006739467) (lf 3892690972) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 7231916385199915925512) (lf 34637770711055) (lf 34637770711055)) (node (lf 104576584825608356753915930) (lf 91266713321510) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211577)) (node (node (lf 7674638256168252850312) (lf 139649252048936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35738222026781) (lf 8781442889593360089100) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 103361341259832) (lf 16040927463) (lf 16040927463)) (lf 3252619)) (node (node (lf 10551960982613777399822) (lf 1008922871206674478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15369543813) (lf 6936741465019331723284) (lf 15369543813) (lf 15369543813)) (lf 15570960560) (lf 14228414548))) (node (node (node (lf 4630618117) (lf 1143997876691894296) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 950362887279837232) (lf 1400875) (lf 1400875)) (node (lf 1098997070630109332) (lf 747687705345048612) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3547567)) (node (node (lf 79174300680324) (lf 1008911876090232860) (lf 79174300680324) (lf 79174300680324)) (node (lf 11215908654132547092496) (lf 9002866866674037407752) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2089183) (lf 7010564482205951082538) (lf 2089183) (lf 2089183)) (lf 3260741)) (node (node (lf 116558434312324) (lf 13825065004) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638576148511) (lf 765699907113009166) (lf 34638576148511) (lf 34638576148511)) (lf 13282196222757367775272) (lf 13087473688)) (node (node (lf 123705863905425) (lf 13825065018) (lf 123705863905425) (lf 123705863905425)) (node (lf 128106595131529) (lf 846766900637040676) (lf 128106595131529) (lf 128106595131529)) (lf 136905641205973) (lf 7084234350616960499728))) (node (node (node (lf 2617368583) (lf 954846689523875864) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898341) (lf 7674476113383164837896) (lf 33538124898341) (lf 33538124898341)) (node (lf 2023647) (lf 801730900873592868) (lf 2023647) (lf 2023647)) (lf 3522841)) (node (node (lf 927828394254614662) (lf 86865311285278) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638307680295) (lf 765699906978791436) (lf 34638307680295) (lf 34638307680295)) (node (lf 1925349) (lf 1098971775352274986) (lf 1925349) (lf 1925349)) (lf 3539285)) (node (node (lf 10330428896601853558792) (lf 139646432919596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139650796011678) (lf 6936768483318561112078) (lf 139650796011678) (lf 139650796011678)) (lf 7449960491) (lf 1116979577060089886)) (node (node (lf 24741763391493) (lf 123159530176596) (lf 24741763391493) (lf 24741763391493)) (node (lf 13960249484) (lf 91270203408422) (lf 13960249484) (lf 13960249484)) (lf 16577781943) (lf 8264898028930557345808))) (node (node (node (lf 79791760605869319544422404) (lf 1144001175226662940) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90671650296583557193433100) (lf 936836692550746120) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564368585) (lf 6567806593440074252326) (lf 14564368585) (lf 14564368585)) (lf 3162407)) (node (node (lf 97316511015053) (lf 7600923336363444011038) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524816023577) (lf 738667311950757900) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 8560145030894435418160) (lf 7852630117) (lf 7852630117)) (lf 3178857)) (node (node (lf 1269787) (lf 13825065006) (lf 1269787) (lf 1269787)) (node (lf 106115489988768) (lf 792721505279934484) (lf 106115489988768) (lf 106115489988768)) (lf 13503584176538450182190) (lf 139651063988268)) (node (node (lf 1384489) (lf 1144050653250650170) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 882802294725836848) (lf 53331750412305) (lf 53331750412305)) (lf 2089211) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 86871619387416) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 14966587500) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728707) (lf 1044942876427747396) (lf 1728707) (lf 1728707)) (lf 8523817057)) (node (node (lf 9597722763) (lf 136347495284764) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 6936777487219280986120) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663131) (lf 8560136018197622521894) (lf 1663131) (lf 1663131)) (lf 3391803)) (node (node (lf 10134659219) (lf 7600959370658021179432) (lf 10134659219) (lf 10134659219)) (node (lf 1573053) (lf 76973062160396) (lf 1573053) (lf 1573053)) (node (lf 16577847527) (lf 104460852903992) (lf 16577847527) (lf 16577847527)) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 1144037459110920238) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 7010564470111323176980) (lf 13893181639) (lf 13893181639)) (lf 16577880243) (lf 16644333688))) (node (node (node (lf 10000343173) (lf 1116976278525034520) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 1071979318672736304) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 729111) (lf 6936741473815424745508) (lf 729111) (lf 729111)) (lf 3178765)) (node (node (lf 43433863553039) (lf 1144037459110920220) (lf 43433863553039) (lf 43433863553039)) (node (lf 105564995911824) (lf 8781587002582412951560) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709622460577) (lf 855777391849963562) (lf 123709622460577) (lf 123709622460577)) (lf 3408201)) (node (node (lf 3691192343) (lf 17046683692) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705567) (lf 882793497424855054) (lf 69823216705567) (lf 69823216705567)) (lf 136904835915945) (lf 13086588956)) (node (node (lf 1008894837821472912) (lf 17046683706) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769480) (lf 1044925284241702948) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523817079) (lf 9663905808))) (node (node (node (lf 13355786375) (lf 9150485864056349065240) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 720657313366704136) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002143725928598) (lf 90167201693732) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3490077)) (node (node (lf 26939175854089) (lf 10603675678) (lf 26939175854089) (lf 26939175854089)) (node (lf 855784546461073558) (lf 855771899526365196) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990887) (lf 8781451916583824146480) (lf 1990887) (lf 1990887)) (lf 3539287)) (node (node (lf 10330573028832560971784) (lf 954876376337989676) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592305) (lf 6936777490517815869454) (lf 4362592305) (lf 4362592305)) (lf 16040943787) (lf 1144006675268616232)) (node (node (lf 125355601207458) (lf 139653010145376) (lf 125355601207458) (lf 125355601207458)) (node (lf 61028331806735) (lf 801734202898137130) (lf 61028331806735) (lf 61028331806735)) (lf 8121131065) (lf 9664036880))) (node (node (node (lf 92918464454791) (lf 1008898681950502940) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060971) (lf 6493992579054663139336) (lf 61026184060971) (lf 61026184060971)) (node (lf 16711950553) (lf 792724797640802342) (lf 16711950553) (lf 16711950553)) (lf 3162411)) (node (node (lf 114908697059465) (lf 11274649640) (lf 114908697059465) (lf 114908697059465)) (node (lf 11511308765289750265880) (lf 747674511205515276) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7852564517) (lf 1071953475720282160) (lf 7852564517) (lf 7852564517)) (lf 3309929)) (node (node (lf 10671579283) (lf 17046683694) (lf 10671579283) (lf 10671579283)) (node (lf 1630403) (lf 855771900063236116) (lf 1630403) (lf 1630403)) (lf 17114718439) (lf 10939220014)) (node (node (lf 57727112241189) (lf 9371900858127027437632) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206735) (lf 1071953479075741744) (lf 15101206735) (lf 15101206735)) (lf 17114816747) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 10200907800) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 1004399485067329574) (lf 97318121808009) (lf 97318121808009)) (node (lf 64327135043605) (lf 1071971071261786192) (lf 64327135043605) (lf 64327135043605)) (lf 211114689232960)) (node (node (lf 10403045515) (lf 12885426204) (lf 10403045515) (lf 10403045515)) (node (lf 26941189365801) (lf 936823494652919816) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510321693) (lf 6567833617236861780010) (lf 6510321693) (lf 6510321693)) (lf 3178813)) (node (node (lf 1220629) (lf 113254932529196) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 846753703007846412) (lf 35738356244511) (lf 35738356244511)) (node (lf 15503777959) (lf 882808888305942588) (lf 15503777959) (lf 15503777959)) (lf 3473791)) (node (node (lf 8191210140077751713934) (lf 109963377180726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 7231979442191768993812) (lf 44535120453701) (lf 44535120453701)) (lf 1675405039932162148) (lf 1144014371850010678))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (node (lf 15704875170) (lf 116011094081596) (lf 15704875170) (lf 15704875170)) (node (lf 103367511432038938879508502) (lf 792723698129174564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3375377)) (node (node (lf 87420906365067) (lf 10603560990) (lf 87420906365067) (lf 87420906365067)) (node (lf 100067571941522) (lf 6493893502061884063756) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709957996704) (lf 7231970447087142141994) (lf 123709957996704) (lf 123709957996704)) (lf 3244363)) (node (node (lf 10268893319) (lf 954863182198259756) (lf 10268893319) (lf 10268893319)) (node (lf 69823216607263) (lf 1071944681774759950) (lf 69823216607263) (lf 69823216607263)) (lf 16712016073) (lf 123158389325852)) (node (node (lf 319523) (lf 136352327729216) (lf 319523) (lf 319523)) (node (lf 1695947) (lf 765703206855852070) (lf 1695947) (lf 1695947)) (lf 16712130803) (lf 1116971880478375952))) (node (node (node (lf 1122313) (lf 9371954879332323426328) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 7674512142180183867400) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973385241) (lf 7674692301558441803812) (lf 5973385241) (lf 5973385241)) (lf 3440927)) (node (node (lf 44531361882121) (lf 116558836432926) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220062870) (lf 1071944681640542220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925283) (lf 1044931877552980016) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 119307280490633) (lf 1117009263874179116) (lf 119307280490633) (lf 119307280490633)) (node (lf 11806208975238779568176) (lf 7010609502809062080526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 200118431989860) (lf 107214597963820)) (node (node (lf 88859811084653856798556166) (lf 9371954895824997842998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644899552838074382) (lf 882798996190953514) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905641238745) (lf 927820693310373904))) (node (node (node (lf 92919001391241) (lf 100059182366748) (lf 92919001391241) (lf 92919001391241)) (node (lf 61027123601455) (lf 7010510420318724866056) (lf 61027123601455) (lf 61027123601455)) (node (lf 16711884953) (lf 792724801130463270) (lf 16711884953) (lf 16711884953)) (lf 3408175)) (node (node (lf 88520417976457) (lf 900812289283047464) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638576115755) (lf 6936741460621285212172) (lf 34638576115755) (lf 34638576115755)) (node (lf 16443547845) (lf 8781496953679609561138) (lf 16443547845) (lf 16443547845)) (lf 3162479)) (node (node (lf 10478164980977407000588) (lf 116553870164014) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940559313576148996) (lf 1071944682177413140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040927441) (lf 136350381572142)) (node (node (lf 57727112241161) (lf 9371954912317672259668) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573265) (lf 1044932980823097394) (lf 123709085573265) (lf 123709085573265)) (lf 2048188) (lf 1143993478645497872))))) (node (node (node (node (node (lf 1138821) (lf 9372062961325334003728) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 1071979316391034894) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101206673) (lf 127554087092280) (lf 15101206673) (lf 15101206673)) (lf 115457101795695841518534718)) (node (node (lf 7379454313395251101828) (lf 139646432804892) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770743823) (lf 6567833598545164107784) (lf 34637770743823) (lf 34637770743823)) (node (lf 1007691) (lf 855775192826708006) (lf 1007691) (lf 1007691)) (lf 3326259)) (node (node (lf 114910844559501) (lf 116559507521576) (lf 114910844559501) (lf 114910844559501)) (node (lf 94905178115550791936065562) (lf 6936768482219049484300) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7047274535) (lf 1071954575231909938) (lf 7047274535) (lf 7047274535)) (lf 3195253)) (node (node (lf 1302559) (lf 1144019866924613678) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 7010510426915794632724) (lf 125908377215173) (lf 125908377215173)) (lf 15973810352) (lf 1597498))) (node (node (node (lf 2483101701) (lf 954846689523761176) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915957412) (lf 1004400585250062384) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 134704470204565) (lf 6936723459416915230756) (lf 134704470204565) (lf 134704470204565)) (lf 3285391)) (node (node (lf 24740957921293) (lf 16643981340) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055115281) (lf 8781496930589865377800) (lf 26941055115281) (lf 26941055115281)) (node (lf 778271) (lf 8781442906086034505770) (lf 778271) (lf 778271)) (lf 3178821)) (node (node (lf 954846693886673028) (lf 475180) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356146207) (lf 1071933684510982156) (lf 35738356146207) (lf 35738356146207)) (node (lf 13282196222757368004648) (lf 1098981670956924988) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 13087408144)) (node (node (lf 123705863954577) (lf 139650191573046) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135164195684672269221896) (lf 792723705108496420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443662549) (lf 684626310076760080))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (node (lf 33538393350187) (lf 720652915320127496) (lf 33538393350187) (lf 33538393350187)) (node (lf 1777815) (lf 8781442902787499622436) (lf 1777815) (lf 1777815)) (lf 3375385)) (node (node (lf 927820697673220230) (lf 1144001175226777630) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638441930803) (lf 6493920523659648335884) (lf 34638441930803) (lf 34638441930803)) (node (lf 942183) (lf 8560145027595900534826) (lf 942183) (lf 942183)) (lf 3375445)) (node (node (lf 12282224791) (lf 116553870164012) (lf 12282224791) (lf 12282224791)) (node (lf 105565935550622) (lf 6936723447322287325198) (lf 105565935550622) (lf 105565935550622)) (lf 1925227) (lf 13087522846)) (node (node (lf 1400995) (lf 123159127523406) (lf 1400995) (lf 1400995)) (node (lf 13960298692) (lf 882796797167697958) (lf 13960298692) (lf 13960298692)) (lf 16577880247) (lf 7084261372214724771856))) (node (node (node (lf 79790579942186610048679940) (lf 927828389891653660) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 87970057486344) (lf 59927477723173) (lf 59927477723173)) (node (lf 5973286937) (lf 855774096402137124) (lf 5973286937) (lf 5973286937)) (lf 3260709)) (node (node (lf 10035389090457605750792) (lf 7822239229252087496734) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279136297) (lf 6936714439023520940044) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 8560136023695180660784) (lf 7852597349) (lf 7852597349)) (lf 3539297)) (node (node (lf 972861642219094152) (lf 475182) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304816) (lf 855762001774231566) (lf 106115624304816) (lf 106115624304816)) (lf 200118431940652) (lf 123156241842220)) (node (node (lf 1035920284480454790) (lf 1144024264971190330) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 1098971778305130538) (lf 1712209) (lf 1712209)) (lf 136905708339416) (lf 864770297587679248)))) (node (node (node (node (lf 1138823) (lf 927825091356753944) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 122606956314666) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206673) (lf 103364831313980) (lf 15101206673) (lf 15101206673)) (lf 1148555359906676926)) (node (node (lf 2885787659) (lf 105557411610652) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585063) (lf 7674638242969750470664) (lf 61027123585063) (lf 61027123585063)) (node (lf 2056415) (lf 7010609516003201613862) (lf 2056415) (lf 2056415)) (lf 3227961)) (node (node (lf 7674638256168252833928) (lf 819747495050919976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33539064438813) (lf 801717706734059532) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577798375) (lf 1071960072789655608) (lf 16577798375) (lf 16577798375)) (lf 3449251)) (node (node (lf 10551960982613777367054) (lf 1117009263874179118) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 7010555462912068419604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7852679219) (lf 14228676692))) (node (node (node (lf 2483200005) (lf 10200924184) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 1004406082808283184) (lf 32438747504683) (lf 32438747504683)) (node (lf 9002984002601856041108) (lf 6494019616045590200356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178761)) (node (node (lf 1171471) (lf 1116998268757737500) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 7674728314962298044424) (lf 12953460905) (lf 12953460905)) (node (lf 1826975) (lf 8560090984400371990570) (lf 1826975) (lf 1826975)) (lf 3293509)) (node (node (lf 1237015) (lf 14227767340) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 792721504877281294) (lf 69823216705591) (lf 69823216705591)) (lf 13282196222757233557544) (lf 1144003925751349272)) (node (node (lf 123708011454617) (lf 14227767354) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035209) (lf 855774099891798052) (lf 128107132035209) (lf 128107132035209)) (lf 16443547861) (lf 9150269686876188377104))) (node (node (node (lf 4764852231) (lf 1116976278525132824) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 720654014831771656) (lf 24741897609229) (lf 24741897609229)) (node (lf 2023623) (lf 846766893926121508) (lf 2023623) (lf 2023623)) (lf 3375389)) (node (node (lf 1187857) (lf 864777994169073694) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 792721504743063564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 801737494453698608) (lf 1990885) (lf 1990885)) (lf 3359063)) (node (node (lf 10330573011789929414664) (lf 954873077803057196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 7010555459613533536270) (lf 1581121) (lf 1581121)) (lf 7181262891) (lf 1144003926154002462)) (node (node (lf 10773348921001831055364) (lf 136353669906516) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 1071947981517602854) (lf 1695823) (lf 1695823)) (lf 9372063017957968363702) (lf 9150341744470226436112))) (node (node (node (lf 79791760605869320014209030) (lf 92362064068636) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941189349415) (lf 1044923083607834632) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711885013) (lf 765703199876530214) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 114908697059469) (lf 9150539910550412492830) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279021593) (lf 8781388846397831544844) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 855780693471903792) (lf 7315693637) (lf 7315693637)) (lf 3211625)) (node (node (lf 2080612379) (lf 14227767342) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 801728704534691860) (lf 565315) (lf 565315)) (lf 13503516619794991923246) (lf 1335342)) (node (node (lf 26940786663461) (lf 9150485886046581620800) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 936845490254381104) (lf 53331750363153) (lf 53331750363153)) (lf 2056435) (lf 113259361976336)))) (node (node (node (node (lf 1335435) (lf 9150296712871999160344) (lf 1335435) (lf 1335435)) (node (lf 97318121824393) (lf 1004406082002976804) (lf 97318121824393) (lf 97318121824393)) (node (lf 1990867) (lf 107762877825092) (lf 1990867) (lf 1990867)) (lf 8523817025)) (node (node (lf 10403029131) (lf 139646432821276) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 7010564463514253410312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2056347) (lf 846767996659007526) (lf 2056347) (lf 2056347)) (lf 3440955)) (node (node (lf 10403094675) (lf 376876) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 7010609501709550452748) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 130849266565176) (lf 16040911047) (lf 16040911047)) (lf 3359103)) (node (node (lf 8191210140627843104918) (lf 1144050653250650158) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 855765297222058004) (lf 15503843527) (lf 15503843527)) (lf 16846315699) (lf 16644595832))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 116010422992946) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 679959) (lf 7010528450110397169700) (lf 679959) (lf 679959)) (lf 3195149)) (node (node (lf 43433863667727) (lf 1144050653250650140) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 9002947931467330224136) (lf 1466419) (lf 1466419)) (node (lf 123709958062288) (lf 1044928579018096682) (lf 123709958062288) (lf 123709958062288)) (lf 3424585)) (node (node (lf 3691241495) (lf 100059450884140) (lf 3691241495) (lf 3691241495)) (node (lf 34638307647519) (lf 936836692953399310) (lf 34638307647519) (lf 34638307647519)) (lf 16712016101) (lf 10939121692)) (node (node (lf 1008911880453079184) (lf 109964048269376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262142083443753096) (lf 90170691780644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8121147447) (lf 864770297587531792))) (node (node (node (lf 11208351879) (lf 7822347312344609701912) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 6051198663690790535176) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777753) (lf 1071946878650089508) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 44531361898505) (lf 105563719991326) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161190) (lf 882793497290637324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892547) (lf 846773490995888176) (lf 1892547) (lf 1892547)) (lf 3359067)) (node (node (lf 84122774184073) (lf 1117005965339246636) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222010417) (lf 846754799298215950) (lf 35738222010417) (lf 35738222010417)) (lf 16846250155) (lf 1335340)) (node (node (lf 1026913085091496068) (lf 139654620758136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100948774286038799349235726) (lf 93469226237994) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 66528306077753) (lf 819734300642869264))) (node (node (node (lf 92919001325703) (lf 1116985074618007580) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189316623) (lf 6936714436824497684488) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101272217) (lf 6936768496512700645414) (lf 15101272217) (lf 15101272217)) (lf 3195179)) (node (node (lf 97317584773263) (lf 11274666024) (lf 97317584773263) (lf 97317584773263)) (node (lf 94300641436780481776779288) (lf 6494019602851450667020) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 16443580645) (lf 1098975073887158320) (lf 16443580645) (lf 16443580645)) (lf 3342697)) (node (node (lf 10671579275) (lf 100059450884142) (lf 10671579275) (lf 10671579275)) (node (lf 1663171) (lf 882793497827508244) (lf 1663171) (lf 1663171)) (lf 16040911055) (lf 13086703662)) (node (node (lf 31339370061863) (lf 9150593972437638709312) (lf 31339370061863) (lf 31339370061863)) (node (lf 1712335) (lf 1098975076840013872) (lf 1712335) (lf 1712335)) (lf 16846332093) (lf 139647641436176)))) (node (node (node (node (lf 7158066364012550996100) (lf 819738698689380376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 1004407181648838694) (lf 128104984289445) (lf 128104984289445)) (node (lf 102762974726248130400632900) (lf 127554087125096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3162371)) (node (node (lf 11476787339) (lf 13422362652) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 7010609499510527197192) (lf 26941189365777) (lf 26941189365777)) (node (lf 6241820701) (lf 792726996664057898) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 46731190542357) (lf 116553870065708) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956091) (lf 8781496932788888633356) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870068535266164902) (lf 936852083834486844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506559)) (node (node (lf 88521357598865) (lf 113261912113206) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729796874309) (lf 8560145015501272629268) (lf 57729796874309) (lf 57729796874309)) (lf 13724918087124272316500) (lf 139648916504634))) (node (node (node (lf 13221601413) (lf 113259898847256) (lf 13221601413) (lf 13221601413)) (node (lf 128654337392778) (lf 122608163848252) (lf 128654337392778) (lf 128654337392778)) (node (lf 1777875) (lf 6936768495413189017636) (lf 1777875) (lf 1777875)) (lf 3408145)) (node (node (lf 87420906365063) (lf 819741997224263710) (lf 87420906365063) (lf 87420906365063)) (node (lf 133053122240674) (lf 6936615359831718608908) (lf 133053122240674) (lf 133053122240674)) (node (lf 1013431976446263456) (lf 7674692304856976687146) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359055)) (node (node (lf 12282175639) (lf 1008906378532012076) (lf 12282175639) (lf 12282175639)) (node (lf 106115691372703) (lf 6493992582353198022670) (lf 106115691372703) (lf 106115691372703)) (lf 16712016041) (lf 139651063988252)) (node (node (lf 352291) (lf 139650862661696) (lf 352291) (lf 352291)) (node (lf 1925323) (lf 792724804620124198) (lf 1925323) (lf 1925323)) (lf 17114800375) (lf 1143993478645252112))) (node (node (node (lf 22541666230281) (lf 9372062965723380514840) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350157) (lf 738678308946083848) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510288969) (lf 8560136017098110894116) (lf 6510288969) (lf 6510288969)) (lf 3473695)) (node (node (lf 44533509398541) (lf 123155906297886) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953558569) (lf 6125057699778824273932) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990851) (lf 96764271460400) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 119307817394313) (lf 1144030862041055276) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691421873) (lf 7674692289463813898254) (lf 106115691421873) (lf 106115691421873)) (lf 1639370194860933164) (lf 109962102112300)) (node (node (lf 88859811120682653817520134) (lf 900825483422728250) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 936842191719497770) (lf 131405666967695) (lf 131405666967695)) (lf 1121531563521933528) (lf 1116971880478507024))) (node (node (node (lf 110511187435657) (lf 3892674588) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060943) (lf 7674593206973476683784) (lf 61026184060943) (lf 61026184060943)) (node (lf 761939) (lf 801731996895559718) (lf 761939) (lf 761939)) (lf 3457327)) (node (node (lf 97316510998665) (lf 1144006672784932904) (lf 97316510998665) (lf 97316510998665)) (node (lf 94902964506261946789871642) (lf 7010528436916257636364) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16443547813) (lf 7231979458684443410482) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 10478164998020038606868) (lf 136347495383086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115941660810297348) (lf 6493992585651732906004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927409) (lf 139648916504622)) (node (node (lf 31339370061861) (lf 9372062998708729348180) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027448465) (lf 97867273175090) (lf 14027448465) (lf 14027448465)) (lf 1999036) (lf 7600923328666862616592))))))
set_option maxRecDepth 524288 in
private def p20974 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36ae22e8daa85a3076c168467f8e0619fa6e0c11f02fd36fe2cd85fe9b7b169c27042d7877a0f2216ac2d508a60b5a6ddc07f08f536e62548da69b6f01e4039801e9b6b0acc1b64715895a17b42e583410c191a5638a86948d131c643444db388ee12ea367c7190d9e10f26d8c5c50b921382205c4a9081611cc25b46c38e061b0a6d7c409079136b603081529b57047c0a84da9895212ea6d3c40f097936962e185e29b4701840a74da18a6e14c46cfcd9709c217bc2fc41d589f607526cec4af067e35d454c8175003d366e22f83ef0965366629b84e11b2f17c42fc4407880e12e2345c70f0d153656371864b8e1e192a6c9c5c10b7a13826bcc405096d35de2568343032e125c3064659894205cc25986df0e3204cc1988d768beb35e432c45f38bea17cc2704599882e17cc2cc442f882610ba6c8c4130859363e1c184289b1b104c2144d8b82e20c340bf4d8982fe361e32886489a9b05bc0998d4d0315022e69e815081130224002808a9abf14dc6af4d7f8b7e12b42d285a90bda35fa6c2c11f1ac710446b14d838b7e360625685ed0c1935fe3058d7d8ae215d42704d7b88fa05926bcc7190dbd35de32c818a9aeb12bc19f8147032d356623e8d589ae705dc05e81949acf11742088d669ae3170c6b7c4790a7a179a38bc7190e2d35b629e858c9ad703440be4d69894e0c740b9818a8d931b2438a86b49ac311f46b046cb8e1e1b2a6b3c42302a2359636487150c91358e21186cb0e1e194c0bf4d61834204ec0b24d5f8b7e12b429884e10bea15c43054d59827e05926abc5a50b521382330c6e50cc1194638a86509a9f05bc1918d4d82fe2ad632c87190c9d2ace23785e29553118c2594a9982ee065a547c3830855147604c82428a37147428d8454950b172c30644e789ce174c293405b838a147402d44dd89ba134c02981e694ff071c69c8d4f047d294e0e38d5e8e1718142b6470981da02b2378c5131aad1abe2ec85268d1b11f40b346758656245a315c513043234ba2f4c593058512d6221844509690af60e482bc8bc317b42fd42f385e61994389868c8acb027c11f438186de0e02271c6dd0d5d0dfe01d812486b71bfc384859c86af0dbc20e837e8587046411ac1c90585016e02d81e8846715945428675046a245c119892685f718ac38542f98bc211142f4423589c62a3c11a8aa90aca2a141388ab2846b08d45508a9d09c62a3c1ad867514fe24a2169c70d0de108d62b28a850cea08d454c82fb124d08d62718a8f153a0d5c2b28a85037e19d41698aa904e20be411a42d39a9a1594542867509c62a3c0e1891705a609d41398ab514a614646abc05703d518de3898636862713ec3834235862608d26a6c56509c63534559c675122d187e30f800294ff0d84536458984fa0aaa2b2cd5909c6070c5598a7f042a159411f85550b11159600380990ac92ace33a84e3151e070c6ab89168ceb138c54786751566092c54284cd0386098c6b0467589c62a3c0e18ab304c619d237dc70d0df534b61b784f3083a0e02342c1c31a59193638886848c5b18b43264d5d89260f2255bc05b08a916861b783810b421ab4313c6ff0e110c4e31383128abf157c1558ab70df1167e174859e9ab309041e68d55838600f40e94d2f80ae079a55bc7130d0129760f181e5001e2972558c4ff0cdb070c0ea42c18e2219b20ecc1c309fe164c0ec8009058119de0e18d588ab31c4c33b44e389c608442ac4aaf8422070c55781d7099613346ae4aaf800a001c0f38a5d89a608fa2acc241155e070c0ea855903a51886018836f0c4129360e1800703b11a7627f862583861892313c6270d391c1e0e181d889c7138c55b84ff0386076401e8045079919d65268625807a0762311c1c31aa9168e1b980450a020e3a271c4e314ba070c2d1841d155e011428081d88b4729fc312821f1562141c54e85d709ce07b429386ef0c461c1c2d1442f88de10ba312c4e314ba0904557841d00621892313c7110ce91896279836f153a1754310c5a30e12189c356838089c718945268041153a070c0ec81d309c613ec27f8211156229fc6978a85156e175c0f68621015a040c53646218a0e005404a8a531aa619b431087050256106c2d14d2f838634bc3128d61949a357e04c823e9abb079c007823e8c4b029402085658386076428083cc8ab3010452e803d149a0084003836f0386133427184ff15662adc20e83810d56189437d823f150a152c12b85648483070c022850103ad028e2ac80a30481356e2c982c29ab313fc2c982c3001207626abc27704f2294c55a809f0485355615e82bf0012133c0ec4d53837e013414181dc81971c6432c40c98192003c0654d518096141c0ee4d4f8146126225ac4a9096a182c24983e08d731c0c35c4d4d94fe2a3c1378a849a9712a423a84ba9a9312a41fa83bd07c5351e2ab823e876f05dc00f43b1876e110c1d845538aa6154424c447b88f605a2297c7150d9114b629784c10a593516365870f0ca5350e32887150dc135062558395077a0fcc1f14d3f877a0f1a121c555048534f632c87190c8d34ee23e81688e3f1984372871e82d71734270416182d6111c0b04d398142090269bc5050a9a15ba188c30d06222522191c4a702de0c8c6994d35908a26f417089a49a6704dc0c54d31812e026c24c4d2f89ba1334696c04103b1) (ReplayFast.packedGroup 6 0x3a42749c7d705d21f7a748c94b1c6224da747c9631c62250a746c3431b053a2e6bf8d8306c217fa744c3f70b153a1e743882c92471c544a681731bee0cc449146a58dc21a943714e878c2a20aa742c61512992486490861512453a0e4428615110d3a0634486469cff0fdc1f24e7d855e0d9a73dc18b062e0d9a4a2c579128939e624d84b29cef032c36f86e49ceb17b46c18e7386c217f2738c50d0be539be198818c9cdb032c7164e6b926639a630a89348dab1b54271837c891302cc24481ce9ccf150c2f34e2d82e638b2732c13502661f5c0d288be92b73994413846312b5399622e8459105134ce0b78d329cc705bc0c5439987321152730c5ed0bf1397e1e083ca9cbb01240014e538b56394a72dc09501590e561ca83e09cb305bc0bf407780ee04f43464e578812163272ac45302c9394e23e85e29ca302cc0c64e4f88fa393629f85e69c97015c0f54d3f87ee34fa724c5f50965391e03e81609c8b17b42df860a9c8701f40b44e4188a605a271fc13b02d138f6211852f1c771b842594e3987ce12ca71bc309030938d619681731c2d122624481889c67101425e4e31826a0ba46d54e2f868a065a716c3351bed38661fc8e189c5714fc17c4d959b2a108a714c493079535466a8814c8dff04cc05986fe9c4f1adc24c47118e220eca712c469026a0ba47028d670c92166c29785f91bda124c1bc83c69c47124c1e48df1878e00fc1c746b99be205fa21ec03b01590ea621e86b9075138861e1857307c1387e36d86ee9c3b00540924e1b8d7e0f6270cc39507c5385635b85fc9c13371435b85fa9c0b04d417481529b670efc24c4d9d88d636a2387c11703291a9629786a50c96108c0a7859b08721c3a6cdc48907ad1b2636483a688e711cc25b4d959aca053a6c2c46b096d2a3e2368a8e9aa317542114d4d808a14043834a5d8af21c662f6860a8e27127470a4711889e179a387ce0907511c3635b860a8e170b946ca4703806a00e4215405580aa1152380c3891b191bfe2518e04824311c409046fd828e367237cc4a71a991bde24f8d848b4313cc2d046eb8b7636ca32cc4630cb11ba6282870a8dcb12846cd46dd838e2972303c4ef07010aee0fe8d50847b071411e418d894e06320e0c1c1057507760de81dc846f06fc11b4239837e08e21bec36f06f90dee1b7837a87af128c1eb44238822108a20fc411083d06262538188831f129c0c743dd894a181a1edc4a307b90f6625183da839f128c1ec41bb8376073a369c6e50da5195637286548d1f1c3434746a98e261aa2332c7130cc91b6e38986f88cf71c0c33d46438e06190a314c70f0c511b4638c86d08d271c64349469f8d3e1c0236cc69f0ded1ac634f86b08d8b1b74362463b8dba18ea318c6dd0c611a4637f869089931c44264461f8e22187a36bc7110df918e6388863889931ba426446d58dd61322246c6db09191b4e36c848c8da31b5c246443d8da610f235ec6d5087918a6368843c87771af41dd40038c52000a0efc1bd03bd385e09b818b894e062a70ac463096712842594e13802a08d26c7c46d1b1d384609d8196880f12a42034d9988fa366254cc4af1531383e0d88db89a5b00c469646f1838a1bc22b2c1c70ac934be0e28d2e8a3b071c28e4d5b8392356a6a3c1c71a8d090e0e38242871f0dcc1c74d39838e34e20ebc1c303ad074e0e181d283d307140f441eb838a07aa11dc1c7047512f625484bc896f12a425b41e7838a079a0f2c1c503c9078e0e281e28863104c218442b882610aa1f1c4ab07c512fe25484be87330dd41cc4e0d838e08f211fc1c7047d0f9625583e487c312ac1f04613895a184a305c4ad0c15183e256860e857f072415f4e0b827e34ea0cdc4af033506562578194832f12bc0cb4199895e0662306c4ad0c1918462568610880311cc200462b838a18aa051c1c70145382629082f8833b12bc0ce4e07862e37da702c18909120f5a6cac1351553118c25081531b2a2aa2701c4790a7a177a700c03301050e1e20985af070d37fe2d785a71af937f62f68a849bf717b42fe4d738d2a196a090c16502d204846db46fb895e35ca25cc2e5026a359a200c4a9080212e2355c6fb0d5537e62cd82f8817f04fc0b340bd817a02fc00f4df7894e04cc0c54df5893e047c6c541d5838607526a2c11d02c91ade2f885ef09c11a9638786b68843104408f8d8b1a8a108232bc6a50cad37ce24f811f029a361c6c54df1861217ea3edc0650fb5372616f8dc89b33170c2f345e39b8a178c17c85bd1b31369e25481a71b4d37be2f68dee950b12bc1a28a849bdf0c542fe4ded8822108225dc4a9097612dc6f5c40f036537a608f8d6680c7018c0744de788ee35e26f2c393075110b6237842c9ac7127c6b14de388fa178a6f0c5ab125d377e2df85e29bbb0c242fe4ddb82660542699c4a7067634ca6ecc07f02c1375e25383371a6518fe328863e8c8b1a943224dd58c9619026e9c4751af312a46bc46bf8e321afa0aacd31006602b20a6c155086a05326e8c59b0bf136ce19c82d09abf12a40d18db28b3316fc6bf85df0b32357a6e7c619126933863028ce09b9b192c351442d882610b26e5c3e70b19363e2098d8e951f104c5474dc985420c841ae4dc7888e114c2f14dc58b8214c42ef442988aa177c29e8398870f0e1c2144dc381322c12216c5ab0859)) (q (ReplayFast.packedGroup 6 0x269460182c9178a184c0078e36990723844d28c4d865a0cdc4bf4c4b843a074a5a9c5ed0c1e2d4c61dc5551c192d4e5a98715119b38146c188cc986330c461d8cd3048a313261dc24b04a230ea618ccb1193a09746184b539b02172438a8e8f03ca2d4c7478d81088a1c5470284530bda183c1b5816902ca32bc01a81d317f215fc6258c830bb23412641c25111ea081c0f88c82989717646254b538e2a0dac70285ed0c1e3a445a98caf995617642bf8cae96a73a2c5a98cf89d231c547028bf90e2a39ea63fcd31076e02b25a9c281050e31fc0c28b529d1f0abc1b54e8d9cf63a2e74582e9124a08bc4cc4e8b903a08bc41c4e7b92ca0ba441748cd926626944d988cd12e5392e6c6812a890700ec09541858a32392a0bdc17b0906061273ac5af0bf138de4998973136608ec1958e36890312042594e65853e2f4a71bc22f17b538962c683df0b0d388e02080450855184e0f585c90a32184a6ffcdff0b15386e201858c894f197c361865d094e02cc1c98629090b12141eb4e0788d205426f4cd8d1bd23642702c2bf0b2e16543064de9808604926e8c1711149368613b8bce876f00ec01f842a817b050405e8141033606640a283b69b2b0254063475f87de1d7a228c493078d0ece2238451076535ae1e384930bf1359e12e8c3697f713642d8414182ea05040cb4aa98a5201ac4eec6310de925860ba849892b704d409988d28117047c22e816f0115248e6d48445088e35da1d4c4a307260ea248cc49f026a37a2475c46900c23812045c1370116385a472c22f186e328c12d8afe919b0cac1178cac9197111c6d448bb865a238a3edc24504ba096466147d7849a094467447c180821db627f87068ed71dac19e833311c91dae465833512ed1da63b4832f067623323b4c33706560ce44754767865a2fea3b0c133011637da3afc06115511446288850f08a91c8624d84228d7313dc2ff46a58182065231cc13502a117862da85b713b915661fd84bc85570aac2ac8680805b24bc016881c825b102c2028e230bf9013e3288180805b24a401681a9036221ec02788bd081611742f08e930d4a18e409646a5924e18de0998e2d0cba17543258daa8bc304cc38a845d023e1f844a98061029e191c0658922809f102c08f81a90362127c0278dd30bc222fc46287c1118601842028e248bc304cc31b859b0bc217546d58647019638b469989368bc3047c24f894106761be418485fe809f047c0d481b1093e1a942f088c7117e23142f68135009d178608f849f02de04cc35c8d6b0b361c842f089248e4325044b1894b0bda0cb42fd83090df11a960d485d108ea3a8473a8d6b0b36371417c8ddf0a6e1dac3b68d9e825b04b4703463988ba047c24f81331ad61f6c6ca4637823e127c22e84230d8e032c6b58d330fad00b6016881c8c6b195434d412d855e23d2046c5f51cf100b64ad887b125200b4046893112b618d40544129825a002409446358c6a04cc2e18d6f023e127c31b88bc8c6b170c6b7811f093e18d431bc1a50faa1a9449546358b8635bc08f849f036a0acc31a859b1c0e3654461806511ea14fc72b46358bfe0c2445e8927066a1be2046c08d126118766d082f8811b24a404680a887a70ba445f40a98c2a24ca046c08d034a02a409a89248153047c24f87d50d4a02a42cd84231b2a14bc02f86e111ea12cc157853f1b9502a617c853d0a6214dc3b0875f1b3d02360da80cf05663994046859b1c0e22f2046c2f90a7e14c429b88f5011a0b94054408d9b56191c04680a98eb61d746cf408d8d12032c69986eb117500b643d895b125202a474d8931023e127c016808d07a610e409a89430bda0d0c30789191cc215a42bc859b1276108c1f680b51c361b1a1e9c49f023e02341e984231b2a1b34297805f0c5a195c37088f51d1e12cc157834301ba38dc1b343d38b36398449a408d834a1f52016c11f093e06d406782b31cca00b446388c5117e17b4027c2e91ba2359a016c925093e18742598e070b3639840b784a1023e127c2088e8f12c6191c324802d0b6e032c36786510c6a06246eb804f07a605f431c808d017518760b786df1d22032c73d40a9925221ec4ad811f093e17443b380a90e2a170c6b789530d4a1f840d282b31d4204cc703861d0b361c8417c86370a7e00b474f47678ed21d9c7458960815324a40548e8d126902a6494887b12b6174408f81b5019e0acc7328ea11c0e18742cd872105f218dc29f853d11ea00b40a78dab00ca0b9449c402d82de127c323864901961944297818902fa37b4046802d01513a8646387410e863a2a74fce9f11e91a9603086e507de1a9274fc065029d37e66fc8d629d3b144c0f54e0782de047c24f84230dee1b1c18480cb1c0e0d9a74ac40902113a4e22e811f02663a746b5859b1d2a252c2058e2d12a23a4c32e4e9d82de117408f849f0fbe3a542cd84230d8e032c6fb833d0fa53a6e38a89349d2b11d46d24d6b826605bc22e811f093e365421186c70d9a032c32b8d6b03113a4e3258da29c631b4432745e1826605bc08f849f05d238c46b386470c92166c06586511c6a05fc4a683090bc11ae608f849f1d263a543f08d670c9217b42cd86510d7139d60d887df1cea1f8274cc65102fd000e35880029d2f00f40564e958fae38c43ef4e918dc6192c3708651023e127c184817f02e2) (ReplayFast.packedGroup 6 0x33450f4afb8a32079a0efc04b03bd2be602682910a1607724a4c09f0485251636f891b88b239e22b0c6d90ce512ae28c8d2e819b12ac257809f00ae0332262c47d0bcd130626084c50ac1233603584078d6218ca0d6c477035a101a1f0c46f0b5636321cbc577072e0f82460c3ad09f200e41c7409d822e027400f4433886610e425985f5031522365838c3f04d233a2432c00b002e02b23f2c4fd0bfd09c63f2827115fa0944573427184ae09c23f2cb1d18c2093c66147d98fb2094c1328c388fb32c041268aec8f8b1f143ec8cc904a62c8a3ecc25504d62bfa3e2cd1b1976095c58b472d82f2126233ac4e50ab9184e22c8e3c8c1f176458845c98c8a1b9a046c459011917161fa84b6835f06bc6d444d18fd60a9c481427184d230d203acdfb1b0211242f6860f1b0612b418485c90cea09c42e280750c26229c1638933136605c439688450f8a1fd40d881a513a6238424e8e350df2196c08f8651139e0604268824904b62d4c61b47c5853e25ca396c9b302e206840d581af11c21fd44e98e35014e1274027c04f0cb5184e1388d83126601d42e282710cea17241b287151c0a360422485ed0c1e360c256861305961cb40d28c3b0fb22c3c69887c48fb3114c6368185033a05dc3e28af904c632c23e2c0ad007a30c2309c4490bda12b4309824b1a01184e5a98cac80eb09c46c189330b8a09c433a85c906ca360422484450bda183c6c18715095a01d40d281a11876233445382c7108a1fd40538b0918fe04a44e7811f171d01d613886750b920d9438a8e051b0601d43968cd080eb171413886750b920d946c0844908a611142f68d83095a229c16380750356331c58480a70fe901d62e486750b8a0b1c6c1827111c2229c0b78e170cbe190c32d865106123604222884500ea06d43fa84b7014e0f9c0bd814b01d101d61388d830cea171442282e5121617241638715114e05bc70b865b0ca20d941648c79061217b40d889d3093a39640a58a8b00ea184a2e2c2710b921c5470285ed0c1e360c49985c506ca30ec68289b28b8b09c42e487151c0a360422484450bda183c6c184ad1956229c2e287c5034a068461d87e50fb231fc0948b8b108a047c4e747e585fa26ca3eccafb04c63a3a3e2c5ed0c1e171413886751b061cb662688e08b8b3a2c65a851d10c909c633a85c906ca1c546c0844908a611142f6860f095a09c40d081ab035e331c2e287c50fb21f9439688659626098c68a472d8e5a30ec57d824b16291f9643282631a2a0cb443180a70f851f663ec886510f622f43ea893102e204dc230849d0fc921965b38b128fb321fc46087d9129204dc0b78461093a1f94589833712351f9606980df1c9206223e2ce05160a333c66c82cd18ea06145a58b670e5a23043ec80b312891cb639680a70f8a0cdc3f2472d90ca0cdc44645c59c0a171422485ed0c1e12b43968ccb1a720b1c5818b671136029c3f54d39961233bc5a982571945332e17389270eb21d5c47a88bd065a1764676853b1af91cb6184872d124e21ec45e87d5126205c471a8461093a196c06586510dbe060406f84b2961f092c1248b0e998f34c405680330076059a472c26319911cb670285ed0c1e30ec39687eb053e259a396cb670e5a005c00581c30ede02b44724b67865a0cac464472d8bda183c2bc80c90ae217642ea872d049608bc46487e312da02cc5b3472d995a331c66582c909ee31cc6d880130c2509c633a8d810b8a17b4307871504e20b9c174881910721cac3968c3b1cf635f429d8e8d0656176466342719a7217246c085ed0c1e0d3c6a18e3b1d2209c44b34e919d1e20e444d892704ba30ec61984d1025226bc08f8b8a9d1f30ec65c4cab99f62d4c6554d439a7217246c0834f1a8638ee71d81c3038e1d5c6288245196938ee2e285ed0c1e38ec65a8e8b005a1d6473a8d7c9d17092c68a4e3b889217b430784ad16a5350e69c86750b921c5470285ed065a0cac6a18e3b059a0bf463789171192222430981a5000a003c05687e3014e2bea71dccab122e33ee1258cfa9a8717b461d860e9a7319d42e483650e2a38142f6860f1a72350c61d8d049a871c546c085c906ca19d469c84490bda183c2568e8d1a862d4c6514d43865639ea69ccd3905d220e269cce050bda183c6678cd9059a31d40c28b4b1a7230ec64f4d39850e259a21ecd31087934166678cd905fa327a67cc4b3193b350c0c047838ca238ea33ac7151332226449287810f0617241b283091b0217142f6860f0af235f44cf8965187639d411789a1093e19d446981a503421fa441b8129053e047c5c44675845e05c419880b7031a328c664865b04c6013a2e4c5ed0c1e1c5433a85c91332259461d822f19f232744694cf98b921c542f6860f1b0217143c187811afa114c0cb84950bf213f41b58581078d32be1178cae96a7028c2aa8d390931134622281c31c461c1c26684d11a0917267478b531b02172438a8e8b058e33e2745c7151b0217240f28b53178a0b246014e3792e208bc4d84d058bda39d46d84cf998060b340f28bc0953309445bd4675924e2a6438a8d8116a62494229844506d619d416382c905ce0ba45e288f5103a085c0b446758cea300a641c32b03b62f1254ccd830e2a36042298c83134a2a6471b4caf853a30ba641c7151b062d4c2f68c82993b0cc45ed4c839906))) (q (q (ReplayFast.packedGroup 6 0x19fc37e8b030de20a62581c26f06da0c246e883048dfb0a5c378c22f1261058e091801f02c514ee4ba89b5126a08bc14e8e7918d5058e1a181a106da058c2308615134e25d449a853b121a0b9c0ed829d18e914ee4da88a902e2127449a83090b0e162c29d83e70bc21fdc0538cf88bc3391c03e86850449058e1848343062e26c44b885e113aa17ac452893102e208bc18286950e360f742b58e89138d048e00f818516060abc378858680f71064209812a803f068409d8d75067e05dc0ba819b0b8e071402b812302c6007c03d80351c820b6411a84d506d6137e15781e680f706846ba817702ea04ec19f819b0b8e015c0e2812302c6007c72a816105b201ec11a84d51a5d058e26f800d046a04ac72a82d8824704ec0d0833f033635d40ba85c700ae071423881230dfa331c3cd8da90c2a1e4a091c4710246058a73ac593057d36de09d86fb032a04340ba8db69b7b39d46de85f89dd3139428383a50a51381e2748ee303792b9e32b817a8c6f014404285bd800e031a12cc25915cd14de22e849f0c6e381c21144e18b8216f42708d570a6d3b9e026827703b922365d38bab041a2ed212ccee7111a096412d8b1c911b3b9c585826511193b9e133826904ba2c1a573cee715ce2b8c135888c95cf09845734ee7988a2bb412f8c6084073b9c10181ff180d3b9e5f8820717d1146e5dd8b69083a2ec21ccc51b07313ace1a78eb31a69155e2ab8e0c9dcb045c09240e787de039a168c5b705ce0b421fec0c107f93b8e3378ee18d520df276fc02309ca3b761d1837c8ec3047c3b04e598356396276dc07b003d34e608f86f898ff04fc2e188e492c735fc73044898d7e032c24447018b5a11bc38043fd834e0ff2390c4590e4110a66e28428894f104c63f443387d6129a1ebc33502e602cc1f68d3908660f5a4a2c46f0b5636922f2c94b1c5a258a27ec3ed031e251201cc8c100720e3c27e85e4831f0fb40c74ae784c62b9a75dc76d1d761c1a264c4c90b391bae17286ea9db3017c17281529b3713f41e345378a6e0be20c7c6bf019602cc0c7818d0872366a2e7c5cf10753b5e20183c6891704cc2454e7f877a0fdc1e44e6f877a39fa361c6a90ddd1226059848908720f62240c1731cdd039e03080e687af197c06586c30dbe12041eb4e6f816239ba720c4451c813b56187892883070c3c0c14423823e108a769c0a502f53b46005801b02493b3e1288bd88603009c27881ba8087010c1804ecd84d22fca765c229044a14ec3834ec98a020e3a763c69f0ce53b1602081d29ad3032c6b442d1826e0cdc168410f80fa0ac40874d739ae60c12761c409021d3b0601381ba899313243824ebf88120f3275ec3ef01d13aee1c484309d7305cc69c4eb7814e060275ac477097d21be08e8d62855321bc15487b2825f04bc0c54eb385c60bb441b43478bda0d1c3064eb187f636126c8c46b1b2118f61fd89588b9f0ba44cd44d78c7a039225ac57907f6156425a84b6882b135c26f85cf08293abe48482e713453ab610e8ea0818b014406245c785ba0b542e382349bab37540734eab812a031258ac25b16293aa60f181e500b2146a753c445088e0b6a752c2e9134d3a8e222844705b13a7e74f8c089d4313fc50a4e9f96f6052c5384e9b85aa0b740a182348883110424c4e9389fe075a4c3c331130d3a461a083669d1f0c5c03a4e8d80a6021a5fdc4cd17f51c0e117830482c71c0c0b14ccd988a1f5c652441586ea105422a4ca9995209741228ccc995333dc1288ca89cab111472a4e518cda13fc2fc48e58392071416d4071827e39440b4406f84922392000c06f000201c272cc13f1c85232e465819a87fb0ff425f8443088e0f8c24a81948027071400946138936184a3ebc2450fad1dae3b587698c021da21ddc49d1cb10dc61b883ba860313f41804c4b806e312a73cc09f047538be0a38e2e885711ac21541af88ee06ba491c1a912450e1e23683869cdb067c09d81690df636da728c44505b538f62358d8c9c77125c2fe43b3876611ea1bbc00d003202b420483769c0f39b43634e05855e0db26d8c1cb04e2099c3ec4cb99a8632e412e8c9e9a8709141288cde998f12b420a83750b96331a69cc3351ca11e3e1b9879707c21e3a1bbc37306ee0f1a69bc37306ee0f2a682c49b193a246a667c21f1715332e23e841506ea170c663c13f08a932c609d8d7a99570d0c03a408d811a062a636c37307c1247623e8dde8fbb0ddc20a801d00321cb2245c2ed1c0d0c06213838e85ff0c0424582fe8def117437b45518a1a154427047d38fa6247405887dc8fa702dc05987d294470cec19a8936944308ec706800718d90aee15d8a2104a228fa15dc24d04ce288a0dec1bd057531b626681d6989b026411d4b8b89f6285601e81d69423282c50a825d14212d2e07b80c8961f0bec335498782e637da4c2c4fb044200dc0eb48b184362612457c6d70dd91eee3de87bf0c2a1eea456c8ad115e185445849858a26014c0f442378a9608da4c1c983130e18544c24b0380ae078a4c0c98101661f9a522c3d51a6d287e01a80868027144c0094a1d80a6079a503c05303c5281606982ac90eb185443a471f8e3e0f72066ca07140a09f40664a05940a28ca503ca07148a09ec51a4a0389ea163c2ce401383ce004c27040cd85260a3c50180cd1439281613f8279140a) (ReplayFast.packedGroup 6 0x9a4566825d17a613c40e580270086044c0478205008e2dac01d838f17be0e840338407815a0f041e3438f8076041c05680150256106c1c084e30cd206ea09cc6ab0ab9019e06780ed020e2cb45ef8049119a1a1a021c251097e019c0218a9902962f5a021c25104d22b3425f8067007e009c02e84f1039606ec33186670c4e023c09c804317cd04e632681490252049420d811102322f542c7859f0381019e1288269159a00fc013825d17a613c420381bb0cd218c41c78066808700fc2138043025604a409c847a897f08145eb4407819e00fc72d83c5165a035c5ef438f80922cb4180c0950e11011e0e5808f040a0c04334863109c6047402e8161029600bc1288269159a011c6118d2d1e0e00fc1c783f380da000402480cf1cb62cb21c7c25104d22b3412e8bd3005e052c10283010cd2138c6118d2d1e0e00fc40c8631023a0e6c1e28bdf074a2f8410c8c73177a3644025884307de019a023c08f0296081408e805d02c2206418086690c62138c017825104d22b3412e8bd309e2011c5f084f704322ef4025806d00ce0e3c08986870b062f7a1c7c39b007e0e3c1e28425097e2f7c1f78842808f047402e8161005e148402383a3074a3c1c1e28bde808f01740368001107a011c02480cf165a396c6ca803f07e60ec2089cf071761023e5d5825117ad011655887c109fe1db431281ed0042011401b84071df629c46cd821115a22f8c5bd8c171e02307c74f8bcd037e023c1b78507009601b431782c10c3e077c08982c503b22ffa568c25716d62f745f08bd7177a0e8c76f814b00962b16358863300d9101e0f68ac51df22b6c56b8a471b3608442778ad915962b441d1804b0296101c0364bd997b22b4c566825515b53c265d28bb704aa2eb2611cbe704a2308a506ca0d04a2284a783cc1704a22f7254cca9916d53c165f08251183d3b3e78282671d9d3c165f1824d181d36b62838e4094e329c412b8a62961f2c3c6d64f038ac214aa770cee10ddd3c0660f83a3182d3bfe2eb8bd697b32f645f18253181d2f66135825717b1302e77f8c0b0bb2308277fc5d50ba6301a77ecefd159a09145644efd84b609245d24efb9df6098c12b8bd29df72f8c1248bf29df32b3c56d824b159934ee03e8d3a9b9b37341ae470386161c0a388c4790e21399e23c85c31ccd3bde31582f89deb015c0634e2f9c5e125c542431d893e047c18e830d0df13bce1c983eb07b1166623e85989de3186430b89d29ddf18544de4ded823e37b2776c5ab0bf13bae2d5846f1bbd150e24f842282fb127c08f817c876b150c1da4edd835236a276ac56b07b938c6252849f082205c46fa85eb1c613b2e0b08e55075e1312031c2a700c53af60588ebc9d8311f47364ebd867a063275ac07d02cd3abe0308ebc81cf039c14d836c9d130ccc2b585eb07b90ed623c83b4875711541d58168839307240e282d49cd313a476e4e47998232541418b609c8307742b0852687070e0c1e3413d8d6218cc0344055827a01526dbcdb7174d374612b8c2e9b6f2f4c1278ace9b5b13d476042cd85fa0a041668976987f10146c246bd882237d432b86bc8c17155c61d860a8faf30fc3ed87d7194130fe61f8c61049630d26d0c0a7009d1c3e09d81691cda03cc3874d9b843e07521cac573072935a621a8d690c9d068e0d18eb49697064c5a543a9872611a41d486bd0bb218b43c14d778b860b6267ccd591c1600d4095416382c6066a663c12b02cd32360b8830f0e05320e22285690e31054609a82e902a104b620285fd0bfe04b42498d9a8dab0dbc36a4c75861a3b52308c5bf0c2131ce27c838e8d0f0e841be42fb96522ebc1438ba483d30f541f8405b8226163c0e084ed0d0e0bec2ce405980b607a402c845498df275c4df861b13a92fe630a8970967b2fe45fa8da116792fe65fc827f05222efa5fccb2f04f22caa581c00f000e021a3ecc61511490a6614c890a8cf3003c003808284e309c43ec826b04aa2b820e0c58f038102ee05d863b0cf1223627581ba833b125c0ce463985c218e2239c4f90a89103620684728f07119c6d6471d823a1c8237ec0c107fe36da378c0511b291a3e09d81691cda03d426bc17503290dc63478370891302cc24484d68b4310742c785a082f3004400a80c6822f045c0bc467d88c212743c183ba8bc308ac113805303d5080e101888c8a770b0432681df098e0702203c40706f90bfe2da85b7134d0a66486861512110a5e6018bd705fa2fe20ebc1a1027616fc6bb416388fa02760b4816500a200d404e412389f6075a00fc123003e058c14c8615052d0a6600f812302c60a6449842e783420daa14cc1a1052e18544d889a3065e0dac1578e791c6e0bfc6394297834214ec1b58299052e0abc173453b80ea269a173c07512190a6603a8974852f01d464189b482c7048c00f834302c60d7c1578e79052e0b9c14c82ff0c2a269c4ba81db12190bfe4d1897103b62422173c2e70c2a3aba173c9a705ce243214ccc8518de095464642979cd224c20b1c343062e048c057801f0342058c2b48299134e25d429d8bbf136a15a4057836d061239e449a822f052e327c33e82c90d2a0bfa29dc34312ea068429d81db121a24d414f85e08a770d0c4ba81a1126a14ec14f890d0bc31fdc03e85e1044a074476542998b6a18544d889710bd60f7438d871d0d2a)) (q (ReplayFast.packedGroup 6 0x106c08883810a761a9a033cbcb180e2ff4164805d06f20ecc038899d0742306c08380ad002a01b4095405b807a1db46108c0700ba0de45bc81610296107460580e4808b009412b84271b363be2018c021004a095c1258031008a29945238ccf14dd01164c28c4b17e100c60218a5f008600845da802504962e9c12b8ac900620ebc01980ff06f2101a018c22300b500861ad8379004a095c125804300420e6c1d1839f008a078c5048a0b174e2b2452f8031007602b40078015010a05740338e4a83c701043e081e3159e29945f78101015a003c00a8085025605746c641e38f8201046258a47006204e6056801502560494036c4711b19011601083a3004a092c021804516d229546258b6c808b010c0128257008a2b2401083a314be00cc1cf824b174e00c40478a0b14120d6c1bc80670a422eec28d8138808b00841d184ef06f20094125804500da10740f18be90bae18820f1c06d0a42312c53381398bae10c417c89ce81cb2114217884080db2fdc6258a72806303fc0838a6c8043009412b824b008601b40108ba71aaa2b3a010c06d06b600940108257006235540e98c4b0cda001452384cb03ce0e0c565403186f2095c6aa8031079a2b541af8409056900c61408289050e2b2c56e84ab1571008601280430a4201b412b8ac900622e8c0728b290042033c07f8a5f0052012473486b10c6601ac1078baa80430d6c290806d0086009412b8ac900622e8c07284ef0a960ad41a7835f011e2ebc17d85d9004202b400781e70a0614642928bb90dda1b5c3744021800a008401d803303c60df45b48a5f058a1ab40a5820f0d220bda072c09501da015c06384ab07ee1612018c02504ae152c12581bf0086141c018813914be07f423d83831aa608c414080e4827300c4021802504ae2b2407f8bab04ae2b24019850703f611ec6a98e5b165100c62838043004a095c56484ef004200a40188a5f16d203fc0568e5b002a2ca404781fb06ad01b6277802504ae010c0f6806d004200a40188139097e141c1678ac914be2da407f80ad1cb6005459483579aa619bc354837b083604aa167c139097e141c0f684ef04ae092c10e876d14ce0b3c5398d530bae3c0a09cc1ed09de095c1258ba714ca1db410983c117ee2efc5f485d70a0e3c0c6a9406d804a095c125804307e6131c283806d174e2b3c5df803d04261db45f484f114c901b61f98507098e009412b8043097e01b41088bc1159600f43b6835717a101b602180250496152c12b83f30272141c25f8049012207b427781bf1592023c1be836f0d4e1ac430f8633022201b40a4814b06fe2da209cc5050a0e13bc28084bf0a562b245948ba3177203b402b8d9507be2ecc09c86868a57141c1088acb05722caa280c4c7174e2b3c1e0803d059e1db45f484f186ae2fda25fc4bf14c2084452f44bf842e08745d1447b89de3b8a1e0cba7159e2cbc01b83c087e707b42778ee10a510b3e52f8a65148e293c15cc03d0601039607286ef0d5239a2072c04b09de0dbc2958ee91cd21b5435386b10b660b0430f863303be01b4035813505720ba407282cf0d1619021adc4ef004a092c12a80431e122fac1ad81ed043a087c1088c0114d230345e180290746012c2838e690d4e138c35882c10dea18cc0ef852b05d201b21c1c3a30052381a1adc04307e63c221abc5d709de00a41be835b0d5900965eb8383004a010c5d2835703a619b4020803709f62dac53183b317c2083c0a5881887e735545ec435783da0e0c5ee84ef004a0e6c0218ba506ae01146cd8c4b04222f9c5f08a63177a175c283847a86af010c5d2838317ba13bc012839b03da3bec77c803d0eda2f9c31284fb17c2175c29686ef0d520d5c5b5831314c602046c7812886af00c41ab4383808635345d2402580862e940128d4d17b900960218ba5070600941f981ed043e2f842728211177a141c53183a317ae01145f385d708f714ac37786a906250fce0128043174a0fcc6cd8be087e7010c5d28ec50706298c0218ba504822f741d18b6b14c62f5c0b0814b107900960218ba51df63be401e81d300862e9477d8ef9007a1db45f3838314c607b4012868509f614045f08bdd07460c4c27186f51dfe14b2189c0291cd100960218ba51df63be401e838314c62dac0128bdd1d763b22012c02503da010c5d28efb1df200f418986b10c662f5c0a583f307462f84213c4fb0c490c4e0128043174a3bec77c803d0eda2f9c276835707460c4c5f0438380862e9401b898517c213941c18efb17a63be43b68be7071e07b41098bbd17ae141c2eb85270dda0b047738b2d078303ac72d438f806e074a1c1c04318962e920abc223075a2c0a089c00f0159016e07f804780662c0c056404384ba09445e98269159a010c5318a0d1d9e011c07f8033141e019a023c1cb011e308c128825d17a609a4566804314c6011c54c80ff0066283c5068ecf015a005469885ef062a08d41af8bdb17aa1754163805a80cf02b42fb8d30808f09741288bd304d22b340218a6301fe00cc5078a0d1d9e02b472d8015012e04ac092847102ae34c40ca8047078a17dc6c6404784a209a4566804314c600cc12e8bd301fe3b3c0568a0d141e34c472d8b2d078213c41e38383084e2c0c61181ed0446085c7828bbd0bae141c0268e4105220a345f28bdb06be18241a5404384a2) (q (ReplayFast.packedGroup 6 0xdf6009844508d611dc6c0895d10560c5c1acc13906b201c21bdcdd300250d6e55b8398811b0b8448c405b82de1bda009c01300b60d6c23e87570eb2178a009c08d126a24c430c892900260d6c2d485ab0b3621ec02d847d03de0b0c497875708b2355c35b892702e20dec09d81a11af604746ee8d6286f7249c49884590faa21ec24e88bd07ae24b42b983c30ab639e473742c386ee34da009c7570eb2004c1ad805b1aae11f40f74013877e004a054c16f07762ad40c540138be20d6c2d2893100b602340548619125206ac159836b06f60df4161801306990df60d58d5906990dee2578ec1083225821b7c0ab18e50d6e0468e6b12610d5e22684491b65004e09f847d0b8636646f18e0b1cb20b6c27b85a509ba004a02ac055010d0b4609f85e905b508e609f8a1d02d107be2e085310bcd05760ae8cdb191207bc629415d82ba310c0fb8c2a82bb07c40ff8c7a80d304d4375405b9262016c494808d1b9d016e1a7805b005a0234034893080db0f842d5842d05f22acc1b984f91da217046cf40698eae1d640de8e6a80b724c440e846300d20c2402d823902ba0b9449387570eb221ec47a81bd02e214fc0368df9125d08e60468e6a82bb1d5c3ac887b037a04a40368b7080d30db402d8db5055e207448b88f500d2017c3ea406991ea076c17282c514ce281c5e0405b924a24c402d88bd069e0cfc0a38069005a039e0a0836b0336171c02b84df017713542e6823505b101a6046806881730acc0d2836a80d32514735405b9262016c03480a9811a24d2034c06901520d3c4a28d71005a209c4a7894702e638b432d865f0ca2190c05c8db5123e1fc405880e681730c24440849d00da05fa034c08d02ba02e411c89210bfe166c034849b08b202344c3865b0a5e108c05d4239869e106c016849b06123a0c094835702de05fc5b886f70c9e175406585e482bb170c0ae8309103a0d5c11c87210b36371c47287590c3908e636386cd0196195c1dd88871c5a21fa0aecd71069e106c016849b1b6a057440d882110461ea473b848082bb126c48b89270faa24ac1f7865880b7023402d875b0eba06f40ae893c837b11bc2d585e282bb207c4a189371c5a196c2978a2308c6126c43e8d3908460c246df408d926208e41678929195601d418b808d1bf60c2443d88bd093634e440e408d859e24a438a8925059e24a44988239122e39840468075062e126c22c84110942166c1b7813710f60a240b783e71c2e196c32e89330a5e1a2c2db841f05a218a41bc839d11ea24ac2a080810761023603a831719561c542df8d6f123a131452e835b1cea0dec04687410e860572046c16f026e06f4046437b8eb61d742cc436f995622f21adc7350e6635fa1abc11f10f50bee2cd8e60859f0d3c6f74239847239844978def122e24c443d89330eae37ec03a836106be0c242568cab0bda1f7424e87150b4e16bc6be8dff0e320f9c2228453059e24dc45f86590cfa351440f42cf88c232ac45e8289893a05bc7248dd6847316fc6f08ab30eca1d8c4b1423185c204d46fa8d871b5507a60d58e4283c714e42c6415d89ee05741a188bc837f07ac11441bd925a0fa4495415d8b7e1844738860c827b31dc5a68283194104e60b7845d0ec1049e2318111826a3b62072c3e10b561f9470440bb9d06220a02dc05b127d02e674388288117250404588c4812f2ac42ff408f835222f2038c49f1a7101b608f892e80d33a144a5405b928218544a140499b3a37ac6c2404580c21e0c15280b51ba9010e22284ba804b01241d1806b004327742964017850601346a980b90c7619c2001c043004a095c0228ac900062ec4047824b174e3c240368017007e282c5048d31056602b200bc35f175e016c2f782b3078a2ecc01f830116520dcc2a580ad0042005400b8bb5046a13e40ab85511752297c5dc82fd0092035c034406d8086011418a8f0880d3024414583d5017608e202dc5f70baa2eea010c4e5007e282c5048301015a2ca40078015002e025c698802114be019c25f805b16062ee41cd8505051614944578a4480cf141c0fd804d0506390202dc4bf15f62e8a010c4e506e6282c50483a5041e035c010852d17461bd431886c5000207a41f8814902962ee41e78b690a32154c093857b071217ca022c003004a095c1258d4d17da2b5c0228c13180a00f43b68c19020e016c5bb8ccf182a175c6258a6b02c2052c17c884480b700f43b68138808b092c5f6825715ae333c60a803d0eda306427683011aaa312c59a821114d62f1c1d280208063141429486ed05820a140de40218a0e07f429485611aa5000e0188021004a092c0218045174e023c5da800316d2052c02d8ba30c562ca403385831765019e024802909de0e8434380d70279016e5b4814b04962e9c01484ef009607e42c18bb307422b1434340038086011401282571592092c5d3803106b600ec1808b290092000c505802909de0de402d81490256106c23880670d6218cc6c685f7094e033c083806907422eca033c0290c0d000e01484ef06de06fc00a8111015a03b40838b291766024402480030d0d016e01d802906de06fc0948125083600540888381015a1ac40768b2901223972022c03100520084277802504ae092c0228bf115b2301c01e876d00b61a142678d5503da08445e582c317fa0b240338129024a) (ReplayFast.packedGroup 6 0x47c31c439f893a37021cdc1ab06d50e660ed829d18d50e0603e801286f7067c09d8dba868b10ac3e08e3c833b0d14542814703390dd636f86bf1de50c860b8849d0e26029c1878c9c81730d0c05c42fb802609c66d8827085e70d8403a42d19c92398a11cc47d0b86356411c82d11b4907a623e8e4f08a607a20d3c1a71a95023e0cf808e84ff0dcc1f087a480ff0dcc1f087a280fb3b3c7844073814a0acc08080eb009e211c039807f00fa27141798bef166e25d405b827f04ee272c60e8bc90aee079a179c90d01d604041f489cb077a39bc1cb8975126a147450e829d177e2f4c1418b2e809f05bc24e836b06da0c5c184804f1bed08ae1f489ca844b0c3c75b41bb85e606ea101ccdd0baa33ca0c2c5d919c505ae2c98e751ab63a6c00e816a81e30d9c1b680f1018b064c062418381be0ab20b4c12b000a16f2060c0c1035238ca060c97101820d0c0d681a1105e0cfc4b28889034201b41b18361044a12746df85fd0be217fc4b7876f0ee2184c25c8d5707ce23dc29a858c818303041a181ad12e103064b880c11111039663680e4818303040b4822b030a381419f806d040620bc5b98183061e24920b4c13b08fa05a465881ef006a17fc2d485ab0256006c00e8e1484570474658811d085a20bc112c11f12dd06160608e05067e25dc3bb877511f603944be8185023a047c6588830830b1ddc3ba80e512fa12742fe85ff0be2166c6ab84b90b8214c426288308183259c444833f06860304658830912ca061441740c18182080e0368128818304ec23e8169006a047424e835f0612089437080c10dca25ac040853d11ee074c10140c181821f8a112c171093a3a620aec53f0b0d03060608971034a36e2060c0c1105e06940ae8db481cb11bc072415d82ba03040d28343061222240c2c463035a01b44b3896f02e2047c6b1859b030906b64ba861512e50616715806d030704a44b788f7023e0b945b8415d867e2592060c183083604ec0d2833f030a06b4047847d1af603040b48079140e0894347870f11ee05740918e9305f1089600e812a835b25cc0d681af12e106b61a1861512e906161a1877f030a006c0058183083604ec0d2812b1af5068e4c88615131d060e4b781a502761bec19f8343095e11c40c1876f0241060e1b983e1082903060d181a5027636ec060896b07d225b2060c3e70276069419f8343062e0ff4060819502da12540ba83e307ca110c1ba856902ca39b408e877f0ee61dd43bd87370b7617ac24e82b307ba042c38d80a50ca2060c00941a392e20f9c0d141858efa18546d3877a8273089474e822a811f04ec69d408b8a8637b427984c8808b047c0df401380260bec0228617125206bc19040458026022c022840b12a5022e17d8045030a185c443801305f601140c2808f0c2e2564758895f02720bb40d687e107fa231c0458916835b01846f9894c830b0e0409cc08f05f601140c2882d0272185c0d6418585f601140098477035e12dc49486170c7904e600983fb1049023e1c982fb08ca004c09c837b030a0fac03083a70d66032c35f86ff073224a40478e3287330bec0228398811f023c0094185808a0e6c3f0888706f604e417d84650026103c6c2895f093e047c6f686cd0c5a06142458da7118d0616022839b00261f842078d85030a0dea1cdc2fb0c2e0dec1c0c1490642004a1bdc2fb008a004c1bd882d0c2e0c8620281ac8273004c61f82fb008a004c1bd83210272221a1bdcde700250c8617d804500260c8409c882c86430bec02280130642257c09cc61702710c8624f811f06f601841d0806511ea0e04016832087030bec02280130c2e0bb43f0840f056204b46d38cdb0612231c1aa86f886f70bec022837b07ce0e0401683998c2e24d21c0c4bd00250dee17d811f093e11941bd8de50bb2174c0a68d6508450dee35a86bb0a5e18b46a84327893e119c3648dec864338cc00942fb86f624ca0dfc4671b4506160098149027300b4719408b864e04e2024cd3d0f05011600980451252383c1908013008a24a40d781ad122e1c54024808b05f600b46d484450e3230ec65b81850b0233720c2c26f04e6322c0c28b5a81170124022892900ea0c5c0098715035e248c1bd81bf110a20ac04582fb12b906fe1908013008a24a40d789230bda0bec0168da90802111438c8dfb0bf201d41af8309062e1c5443d83810a4623d42ba85e10eda001401b81be85f7004c022892900ea0bec6ce43899c461db2024c32106f624cc2ec80488643004c0228929035e06b403a85ed1ce636a4222857d0e3101260098045125206bc0d683f506f6004c0228929124606bc38a804901921f4c59c8045125201d417dc5ed1ce506b60098d85005a12f2024c8c507a6204a022c87b06f60114009840b096a01246d38d5f1bfa245c3ea82a5035a209440f882307d602d417183211c66101466d8b591696344a0d6c37b008a004c0248da71abe37f43ea84b508160bb40d683890732255417d893a87330184009891707d602d42028b590c6e2a721c4c2ed1272253c17dc2fb123106b661f801280930124009834f1bce004c0d98e328093004c0d6834f00920df21c0c8c3104601c44a7437f893e37021bec315025901160098885008a23141be8d78808b004c25a8957081625446d38d5f1bfa1f7c4158941122e0fac09a82e10089))))) (q (q (q (ReplayFast.packedGroup 6 0x5722ccc25b04c6319a27bc7c10eda1a74003803709ee2e845918aab0296036c40581ab0f6913de131824b04762bfa097ccd91a2a004c13185ad0d3a2c4a066c5a5113617ac024836506c20c24066812f065e21ec27b85990b7a218c0d281a90f6a2294153861510e238ac45345bd82e635cc71a44f791361694097832f10f617ac184821b114e13dc43181731c6a196c34a8305045e222227bc1a110160b94715887084370ba440581af0fb1050e624825d1a0104be0248898819b22641978cd919e2334429c85d518f2229c17c88b11516033443881d5040a3102066c1ed042a31045878a028093226c1b08449009217dc16a85a506ca0c242f580cd1562004c10d85ad09ee04bc2e58a3319de094413488a719462c246bb80a30132050c0a3872c825f2ac42248c411436319c12585cd014612640b683050d3619844538d77025e16f221ec43d034a045a27bc5d10c2a17642f284f718c917962e58ced09ef13dc2898545081622922e5c1ff10e1086e19a85bd0436229a2decd77028e218a2d9cce10953181462b825d1a2d033616a85b3114e086c2de80130c2a176406685cb19de328c6768251042a3102066c0cd0b1212a444945cb8b961a742f0c5cd18ce175e1228cc88b9b092c6b345cb80de11dc10a8b208b13028c706823b17f602842c4421b8666086c0d485c58c2a224a2deccd91a2a004c131824b1626313465a45b39aee170c2238e4c8b5b336468a825d18a1086e199833510c101261b0859f114e0d8416a85a51136012430a85d50bb222940d781b10352102c40587b510c6227c177833500c221c4556821b1a51012630a88a5035e06c40d4840b10161ed4431889f1c5a04cc02445a7842a07522d2c2f31151167e6e38d768b33092c67d82fd1a29165615f82bd09b2005411f45939ab6005411d40cd814608ec73c8e0d187602845fd80cd0b13104c24c45619a86327a08dc11b0931157601f8c728ab7185443543c19646097457443ab878236a2085c13308c6042a02ac4af08fa0f5c2628d61027600d403d83ab00a9154e0a0814703360fc405d8d2e8aa3154447c88fb065e23fa2a8c55106660cac4884551921e0ce44894163834204ec0b18e108a87230475f4179857e39d42ca8de282d305e40b4454185663b0a031c0a700c5093e23b8c45194a093c585435b86b60b6a29dc35f00e90f7e77d8ef881eb01441ef80f50a6914e616582c919a114d604f80c681db03b46ca453180062b6c5f1824f176d090612082fa8a570ba416c89a28a432d9c29088d28a4b20bc47b82e512c9148e72d80051b291486196833112c906ce0d9850089bb137453d451b800e3872281c46f09f216b42ef44ef89de369227cc4f909ee3632280c49d0dc913c6026850704ee3902277c4f70bcd137626e8c9489db0a0c1458c9889bf1f5c00944dd8412309a1fac3f5077a37c416b444b88fa369207cc19301f206da224c44908960b6226ac00f0485133e3618528899300dc10981d2898313042934441911a14142204417882e106411a44418cd61b64357443f887e1102263c50b15f23b1c2b744bf848e2c72129c253097e2bdc12a8b06897f09ac12b8ca084a72c2c652825319d111de23b825b04c6092461c447788ee2bb41228b0088ef092c12e8ae0836717d424040f787a606da035c19301ee0d8c0d981b708ee17145a5402380460374035441f842e107a25dcb1f18c609a469242f59dfa36da178c2f10c2e0bd2077c09501de0f7c77a415188d2054225cc45d1bd912de2e5860a88cb0b0c4b14237849608da1e1c45d0a850e561e1839488530b0c21444618e2a37ba092c041024909d611d8c3b1c1a003c13a838589a607aa168c4031ad906360b880a503020c3c49a410d877a350469f83c9070a396a085c49d05a101ce45489b502e20c2418b835f021a275403989d7021611f40c689d108b211844d38da51ab2166c4374461893a26d40b883091c6a196c3288465030106364a2842d134e047409b80a8821722a4423806d021504360d78d9d108e042e03889d080e7127423085d1062e26d40b884650302193c32880cb0dc2063425980af07ce06b424087f7021601cc0864465926a029c23287f6891726d4009848b0276007c0ca819b02ee030411d84ab845e126e0018be2891726d400985d1108e039c4d382e9035a08bc1958bd7180608ec706835f000e02642668c0917d21c1c207447b8066396a073c147067e039a232c0a51b5e028c77d445382e20c240d581a10fe6237c05381810c9e032c75e8970889b211c08f88a8885f274430a89cc88570964009442784d2093c65244239712093c563435586aa162220fc05315f510561a480c1069908de1398091046d046e08d8d5a881f09741318ac8880f098c57243fd86be39e41fe43fb9cf20fec1fec19902ee08ea1fdc35f018239e461d8b3c84f309e412e826915e22c341488abc84f309e463e8cf505222d4213cc25b15ea09e459343f387e60ff41fd801287fb30946238291167d0fee1318adf04f22bba1f9cc45185a09dc5a143f1828e171a13acb3d07e239e41f98bcf04ea2ef21f9c27904de2f921f8cbbf17ea0a145e98e7916790f8e43881db11310f5e23e81a11c7d0f4e25e84b708ee06ca1e0c4450e310ece2db81350d9d0ec60b7818c875f0cec2dd871f1a650e9e2298e4e8743) (ReplayFast.packedGroup 6 0x5bc08289af00da026e30a89b28113226c6208c3d011220e417282ef133226cc4a28129013626ba044c1a111aa0cf44b3408380b60bcc4da405b86ca0bcc184805b0b4a05c40418935121a021c15388e30fee06ac0d8884713aa127408289d100da275c17780890302098c12d8c548113118c09986530c96054c1008088820b118c099811f073e194c325814f0416376a044cc55019a098c2b48ae5020a162a004c015001202b2041c05b0b4a05c41798309126a021c4718083035e06ac4ea87f7093a029c0c0864f019612044ba408380b60bcc2d28935010e238c486836506c2211c04181b10fee017c20580891516024e19889748107016c17988470b4a24d404389d5036a016c17985a5126a021c47187990f3624341b283090106272c2048e570b1614342b480930e260fa44e281e305a21adc4eb82ef019a28ac5148b530ac1024e204849d026605c436f86e1019619440c4818d07760e7c05783cd1d2a04744e883ad085a11ca041c3ff05e6169449a808711c60d941b082d70b1614744ba8573195e0cc40414087834206940d488470fee275419083e707da0fbc4e5810d1389016e1b2836100b6021c620832f06660cd404981f7025e21c445c8819035205544848615121507de0d088c8825f016c043836106ca3104199882f00b6021c1b0836518820cd40498333065e30f417781f700b2229c3da805f025d07de61e82ef12e6055661e806d02522dfc08f814b134204be0aa8a7481270d9406781ab034a2054431809311ba04a404dc11f16fd021e184808710e21d4c3a8809b035606c40d28819121222e430a8335121601c40de89068137021c00987c9053e23da043c36100b6004c097833518a208340fb820b18ca30a453c8053039a03f40198087015a026c1d68ed6839b0d842cc8ae8825f016c00982a70612024c09781a1034a06a409487ab0fe21fcc3da8463023e05c46b18b810baa082c17287f514ae1fa40aac5c31ade0222097c8630f8623740b881ab0362127c094881511be0e7c08f86530ca22e0436586e1041612e448d8a5706f20f9c07e83cc8127024c3a387c30e8a06f40d888e10c2a237a049c1a1034a06a403687f50c2a1fca02dc01306ca016c049833502ba04bc0aa8871117206840d281a910321f24484832107ce0fb416b890482ab07fc0a1824f0c0a30ec67a414384d2094457b860518762c32097c36500b6024c0ae833506660cbc27b88f7040a073409780fd152209443028a810a3a2a4a097c09306ca0d842fc85ef0be2294c6548143015a005409782350342234c2cf85d511c1050e004803b006600fc11a8a8714b21684546412f802a19e411a8a8705fa2a02049c5f906ca0d842f8808304b6101c1e080991a8d020e677826904a20a645298ca280b70d941798361061217dc0978143056e012410d83070106016c0ff8205146233bc5458269053203f40aa405b8b3622e404981ab03622064484805b0c2a241c2d5890a812722e40b885eb094a1f24053829905b2241c208849f0dee060432780cb0d261b4470b8eb9060a0bc42a7809306e10b66253846b08e206d214cc3c11611020e0b8859b034206940d4808310321bdc14c85ab120d020e0ff81f1040a33bc63c8a8b04d2014c04180331611086e15b804902e217dc2cd836106120cbc19a82fd043607fc10285cb084e16cc0d082d9106e0bbc37b843c85b312bc1b283610892051c69882d91aee02b42228033076e2a045fd8a7e8b67234c2d98815035e04fc46f8d770c2a2382213c3090b3601240b8832f066a0d842fb821b0b9607fc21345cb8356069440a88d30b670bbc37b88e1128a2372213c30906c2166c2fb8049065e0cd410d833306ca109c46987c30892029c57b8a0116a618145864427834206a421388371086051c6bb85978c2a2112213c1710b360bbc37b8427087b26942d589a0884f051c6bb8972843705c448088b9095e06840d281a9028e20643e4890905b21bdc19083ed088a241c1f38905094e0b5a0a1c12f0bee17ac1b283610436050c21e8333066a109c27bc1ff11ed109e1b08365087a356c0048015025e165c21384f704a22e4412780ad0356069407e881502962a422cbcd5b002a028c11f811b0aaa181451a44f795ee02b40d280fd11720814540443d860e046c0518407082f33bc1288ca2880f09742eb430794860974519414398620c1c302814319a10c1e183825d1472341c51b8b52860f289c5128b5319a9086e1b28309023a17a40248c31045a086a097c36506c20574097421b82e20c1c34d865502f6096c1348cd282bb086c0ae82bf84ba2c52066cc3d18aa0334203421b82ba337c1348b048237105c08d415d997214742d940cd987a315c62a824b0a3a30ca02cc0491cea0afc2cb85f880931694024889b00b20ccc197888a80b303342fb85a5113617ac024836506c20c24097801300b233bc5188a331132086c29c88a718f20574620825104d2328c2de8b090146218c04c84990342069421e880b015a2e3c0a58033151505765588d4d0b4e084c6758ced0e222a2c1d1889e80b30d841b280cd025e17dc02485a509ee050c2cc83c102ba09742e68a191436294c5a984d31132086c16488a70b0e30a42ee85db0a7e01620aec36106ca169402480cd025e13dc2fb8c671486290412285cb1132086c66488a716a6)) (q (ReplayFast.packedGroup 6 0x1bc5cb81bb023e26bc2f581710b7a0c1446e869b034a06a432a87f1025e2732037c087012604a402482c500b200ac311836105d201bc0c4814b023e273c0e58a7d05922a5a0e5c037130a1db417c4189972a0b245c3406f8092021c17482e506c200ac04981291a9a169c037814b173a2e7c066c02909d20e8c770852c80df00ac26485a70092021c174836106ca0b143118093025203341a7802d00b2296c08f89cf05f21a740a1806f1495033666c8b8f0a72052c63c84c91515021e038834f012600b402482c500b200ac6a6836506c20c2441c88410bd60cbc24f8087039a06ec16480cd18f233ac2d384c919da2a2c2ec83a3108a1c4441e40cd8092021c1b0836500560d3c049802d00e220e41978309058a01642f58841093e07340dd82c9025235340e58189019a175420e88451936169c17c41cd82e216f418288150d36069432a8eb70f55072e02482c500b2024c420849f00e220e419781710bd60d3c016802b1a9a0d84184869d0396193c34983050492092c59141cb907205c40c0806f01460f2a043c049058a01640498841093e10440388839065e05c42f584a5025200ac3118d4d06c20c245ca830319fe1a6c20e86d31a060ee434e83ca80e3024c1a7802d00920b1402c82f30612211c4da89d103c6021c03888e281270124162805900563534179836107c20d1402d845708e211b404989d713aa211c4e289b5126a16dc17484a1026a021c0f188e31476344471a810b0cba0e74314409380560124162805906ca0bcc1b0830900b611b42388447088a35341a283e101120b1431180130bd605c419780931086270c4e981350a5606ec2de830511be1a5c0d2864b0f061fca049c1cb0c2a024a02dcd4d00b506ee7458cd8831333c41258d2a8287383411d84cd149903365c7824b1741016e1c48d8c809300ac6a682f30612004c02480591332269c02d89a507c226840aa80cd014e1fa40d581a5106e01c446940cd80560c241798013009201644d3899900b626946a683e102aa268424f85eb02e206043278693191a259202dc9a705fe033402d87e8819b06c430a89a280b718544d1840b035e06a44ce883711a6119c4ad85371c5a26842198eb1133d012601581cb06ca0bcc1b0830900b6024c024889b136a259c30a89b1036206a43f588d5053e029c19e80b116122d3c01e8e5a80930c24179802b03960d8402d8093009222244ba8bf91a9a06bc0d4882f119214dc1a2896e80930c24179802b03960d8402d80931a9a08bc0a180cd053e06240d581b1034a06ec2d2884713aa238c09980a900921a7475f41bb8fb216d42f58c8d0d2a1c6c74486151a7e271a0c4c7f70f6a17ac2da8c8d0d2a1c6c7448d3f0fdd050e179833303fd03361b2836119b2328c51985d50aae1624678409392e6275c45389b3066608bc2f58171060a1a6434d867b0cc2024c3fa80a7053e09b2049c1ab034a21144c388e080b7024c2d382d50cee016a049c5c305f2179c33b84471aed022604d89b080b7170c6e382dc80930474226843113a100ae009802b0092016c1b0808880b7073412d805a811331342f0405b80920d941b0829880930124015805b05e607dc100827d04f611dc61d8e79168a096c561404985e601640aa81e28057022402d81ed06ca0d3c066818d01263114585802b02860b14024859319ee13d42ea81ba8093050c1b08365012633bc066818d00b60bcc0248c3b1cf2062467a829316a1050e1b280cd01262c2c1b08cef031a022417980590b2a078c053820b19a5024e0668365031a08340a1836104d22c241798c3b161a18144da80870126238a0a1c36106ca09a458481430b4908361b280cd031a0d84620820d0b4a181461d8c46841b0d940668ae306c231040c680a305e6029c61d8c470c0a36bc3fb420b858e26643f48335034a234a0c6c24f031a09a46e8418d95c6094457b4155831a259c1978964819b0d941798361189a05540fb805903c603343b581a500120af4618818d05fa259a0fbc05b05e607dc100c189111107de02d82f306c207dc4da81ff8662238c04385a483ef0ccc19e88d5034a06a40a38009136218544d98d771ab638aa066cc4d06c20d940aa82f300b2078c3028ca7019a063619983391331055620b8c40819b15a4044836505e601640f18603019a0cbc1d782c711aa30c40d28009057903364cc833511a607dc0d281a9106e1fa44d183210c2a0fbc4d282d1133902261b28013011230f466f8cb904d2370c11d40898112004c1b2818d04fa0334626815481130224009418d9112004c1b282f3031a078c30281ff095214740aaccb902a907fe00983650199078e4da89a7010e22ea0c6c01300b60bcc0c440cd857e03320c4c96712ea0cd446481a1034a06a441787e312e20c841f781ad1cce25aa0aec33512e90556619824b18a9054e2f78e131a8d04be24e8eb681130d941b085ac81070efc713405b8106016c481408380b60c240418927113602240d781a1035626c446a87eb093a05bc05381810c9e194406586e11a6618542808999021b26cc082cd71135502261b0836500b6020c0828089124e04340ae8cd8821b20e444d892705ca0bbc10281f1133226cc4a28129135e047c5c78a59170a18140298b931876108c07e8e00820b016c44d892701060c2426881ab0362069441c89b111aa) (q (ReplayFast.packedGroup 6 0x50c269800f03d60282039c03b0a76007c016802b00e6024c4644073805a02240158073035e0eac4178c3b095501ce039853b0e2a00b40158965012708bc04940a184f20fca039c02d02e214ec01583091c6a196c32880731c6e024e037849a80e712740c080a5014100ee00f802d00560c2447180731152022442381af13aa238c1b5803b0126269c0bc8137065a1d9c0548c03023a0b240b08e55178a22c4262409388fa369409f8d590bd235da01dc8e3056625d43fb803b0162024c73c8b32814301bc1ef407580060f7c04d8a131a623a5a02dc47100b500ee18b80750075022604381490056022405080e706be14ec61d806d12de04a408f8b7516fa18144ba40e7814202240438149003e00ac073812912de047c5b680f302862da2079c25d16f5039e051841307c210b46a6851b022e351c5088498814300ac0018089010e0524036812900b22dea04dc00309362fcc1228bb68113021c0a4801f005a00ac04488c912e6028473d8715013625d2050c02b045a000c604409b8a6e18544b88d9d12dd0226015849b010e007c016802b01360d7c29d88c902ba022204dc02b00dd021e04d802b010e00b41178e451876126a04dc02d045e021c01585ed095a126c2c485f8810f00b4117801f005600ec043835f01132f6c0a18c4d18222ebc1348ad4810f00ac043806f8286014e626804f809e103c5db825b15b5013e5d38ecd159d00ee198833311c5007e016802b003e0304117835f067e09d424d401f80560dac027801f195600ac029803b1086165c423403b805600b40278053028232ac01d8199033605dc0a3823b00de024a01dc02d003e013c73c802b00a605046558003012601bc0448d751dca049401d853081272f6c11781ad1c6d022673c802b028232ac03781470aa6171c10b8e9e80a73b7446584471cf2065c24b805280df0af414b81551d4a275a029c4bd01f6156415785231ca214c2027c02b003e01b402783fd06be0504655802d00a60fc415e806f02aa0abc5ed8297045e1492029c04f06be12bc01580531aea051c2a98495092e35dc10c811b05f1014e015801f00da013c1fe835f028232ac01682bd00de05540018c10809f00ac029804f07f60dac19f804502861b740a28138810f00b4117802b093501be09488a9108e274408f8b6f16d60bf45ba40538056013c1fd805306d60cfc1c28e0c80b325bc02ac889023e20ba027c02b06d60304255802c803f00b4015813b003e013c060835f045e0114027833f018235841eb803508fa04ec02c812b09ae0f5c23e804f01820cfc02c81cb00de0f5c02a80eb00e311dc0c6405587ae01446b080350256007400d8169143e01541fc839509c101be0e5808f08f60bd202cc5d1083616ac559878f05f2170445884f91b3e1e041cc8e2b0ea1013e6b083d7006a04ec0a0819b05ce04ac02880f307c216ac17c8223075a287a00fc13b035e32ac016802b00de013c060819b003e25ca027c05901ce013a02cc3330276011411785eb06120b1402c829b06be05040cb819b196a0af40b680af195a0c1416486990cfe0a52037ccab0056275424589d680b308bc2f585bb00b21e544538797191a1a5438d8e8913921bf473287f480b317ac30a801f114a323434a871b1d120f744e385691cdd013e4d189a70c2a2692022c23b1cf202840ca402d805600b446a8e33136232ac4da87870f0a011441c813b0c2a26cc0b18d6107ae030419f835f039600d413a82f5037a04ac0ba800901d60652022c02b005a235471989b1195626d404d8149005600b446a8cab136a226c03689af0252047c5bd8003187639e45be8e6f0c0a26b45ba856b018100b644d816f00560c2402287eb009e00b432d80cb0ca21b7c6dc89b1093a0eec0c0811d014a01644d58a8f135e0e7c6ec883880b3117c03784b2809f0c24015889b008a1fac4cc8715136a36e44d8804f128a026a027c02b0612226c02287eb009e36e44d880a513321c544da89af0136016432886e112360414037c3e707d20b5c4d6405982de0eec1cf811d1ab220e2027c9990e2a26d402c89af009e383c4d8404f82de2664682861507ce26cc6b882b31356013c1f48839135a07a411c83bd072d016638a89b51b3a2514044404582de029c02289af1b3a26c424e81810c9e032c01689990e2a2514024c09b136901160b7849f0302193c32980cb0c9600b44cc8715136a01244d881af080220e44d581330089012624f81810ca21b8430a8501021900b60b78d331c2e3a3c4da402b86120bcc02482c500b2024c01681a10356004c01589b5135e23543f5849f1a6605bc6d0402b809200b40d08013035606bc04982c500b200ac6a6830902e201bc46e87c311be029c68283ed1a7e236a037c049058a01640b882f3005a004c0d581af061238d432d865100de275409787f680df012471a865b0ca20b1402c8171005a004c03781af01260d941b083090bd616f40388453093e2732038c49d0302092412b8cee80df00b40d08049058a016417982c50ed2078c49a402d812601241628059069e0c240168071094a16ec043813500de0cbc19d89af11aa104408f845d034a06a43f589b1014e05ec32786530ca21b3c32586e1072205440a781bf0222246c4d9805d1356240c1f383b480df021c038809302520d3c0168049058a01641b283610612) (ReplayFast.packedGroup 6 0x383426f416985be24220b1c8df136205bc24f817f1ad2358a0a9c3150bf5010e4e7816902da05a40a98189013a11840214153939e05a40c48153109a20cc0b1861b10b5058e18d830d096a215c6fe8da7081621243f8885305c60a9405a839307d60d7435086bf1af2320c1ec415382d2054c0b1816902db186c4e64163831212d46fe8da708161fc40b189e913b206044f141639b4e1fc420585ed1bfa12d47198d79088a360438c81910ad210fc1dc89c1054a0c34176831b06ba1a8c32586a10d7e058c3c189db087202d41ed415382d206244be81530c3626320a9c4b51316128c6fe8da7081625e43f88989026a16dc030816311d605b41f583a90c92034c23f865102a5062630b89d0830302d40b6c4a308d223ac1f583930c8e1afc24283b282d302744dc4163861a0bb447583191b99010e021834682a705c41868180822304447408068805b00b42f885fc813b0274719802b025a02720a0c3f71a7e1f94049409d813a273208dc33f06cd03a62c683c70aba0f22054c17b0c7e03a204ec01b1145021e09f82c308fa31fc2e1802d03de393c6f185f1077e046c16d81690022079a041c3750a01006e00d818e80f731fc161816c8037021c00d89ae80eb06846ba8497067e072409d819b02820b0c2fc809d1ab63a8a00dc07b003617b425680e71cc237ec015853b0026162403a407b8036075c2df8d6f01ce11943f887790e9206cc3d0401b815204ec0d0801b034600d600980450955006e0548d6107ae00d423e81ef095e0b0c03d812b003605d42f1802d0b52020a054c49d02a602a407387f10346120432d86510156004a0a9c47d03de054c63f85c309de0574161802b1c2905766cc853f08fa07bc11c4153893a039c3f880130156193c065869302a625e424088e682a738d446888f10bd60632055c1710449021e04389af0156054c230815c82a7058c055c96f0e2a02ac0c58d7101ce1fc40c480e702aa051c19f802b1aee17fc2fe8d5b0cee054c009800904e106260b8849d13a227040c488dc810f021c0c7c163139e186c4dc416382c61e34232418d86563232043c18d015625bc6fd8087002502ae25880aa831b26bc4d080e70fe205c424e8013061e029c0c086530ca2192c37085011082049c4e08907055e0b420b6c5c31ade00b40b68d9883170d046c141899cee3af20b4c47d03de393c0b44179880602041da417386ae00b20b6c3bf081236bc1b783c682d3079c50e8005198d058e4dc861913a105760b1861902b9058e4f9861513e905764fa861b13fd05560a3833f0b860b746bb8d7502ea066c1b58d5b1ded018e373864500c5052e0a5815518be09ac575415584ce09a458d414b964a31a41328d20828b004c04b82708273355c2ff413780de0c52097c12f0c3618644cb412f932a185c4c9412598de3bc477789ba81cf004c00f82b301ce395a087c76d0bfd00a6013804b0a0e2aa2012c0290049039e08781c30d72039c5c58377022f14cc70a40e78566004c0738088821f039c159810d802604263eb8109021a091c1308c38821b311412a8c2e82131f5c3ed826719990416044801281f70264079cd470bf9039e15984090146162c28e8dae815f155c2fe40ab885e273a054c8f10c2a23ba050c1091292162a049c493072e1ada044c2530112024c12484be81270224661825f16010226130826304962bf2039c27718e101be00f8012807704a476880388017002c00d812a80731adc6de402d88fa07bc6ab84e11bc5007e0158039056600b40378171011200ec2f5801f061201cc40a80930c9e1a4c1cd8317191a2322049cdb911be1274054818080e700ac01c8db9056600b40378171011200ec2f58309066a028442180a900e6193c0c0817b093e04742048093015627342c58ebb0a3a026a039c69300e5028601c82b3005a01bc0b88089007600ac184849d0c2a02840c083bb014a039c08e8845085a395c2a185408143127419a81710bd61294327865101961a4c38b86e103160ec46468435086e10ec05784b30da20f741f383b907a20282073c039056600ac054c0a50127102472b810f03aa013a01cc02d00de05c4044803b0bd6007c01583091c66024c05487c30e4e1c943f983350c2a1fd423e81ef037a1fc422c80e7014a178c2cd8d571ac60efc08e83c9079639540b08ecb0071039e24e81710302193c3498c8d0fc502a60b880a701521d143a388df093a060432986510d961b84280861511b2238429e84c505f206f472a859b0e3a2372054c0a702e217ac19a80a901ce127430a81810c9e032c240897281cf039c32d869500e502a60b880a90f221e4c0de89cd093e060432780cb01cf12044b840a9866a05c42f584a5093a0604327865101961c5c0c786e10902062c1d88435086e10ec05784b30da20f741f383b9014315a41f2896c812705c440a87ab1086029c24e81810c9e032c240882e80e732344b8401584763834007801509a613640f3823505a901be184802d007617ac00f8863066a05cc039822d060a1a6c330802b01260acc037409390c61ed4240888880e700ec016801f10c60cd40b985eb00560c24444822f060a1a6c330807317a60cd40b9829d053e21c43da8db9114a37dc40581e90c2a229a039c02b06be2f6a01dc02d005600ec29d8073111208bc24d87151cf2383461d8c4d0476)))) (q (q (ReplayFast.packedGroup 6 0x37e07080de82db223c43982a30f6d05a63de87bf0c2e1eda062c22906ce03141b6412f825e260a0b2c55502d9058e23c81ee816f02dc598411580e62d241378b4680e709cc03940e181c2036c58c40d9822a2a8406c8a5082c3149c70f86748127142c04941538b460f2a08bc0f10b0e025c16184fb0386045a0a6c443088a147c38641318f9e1f4430a87cc81bf292406f823281ab035452480d314a1035606a80db157d04ae1aa8c8e8243176468741198a0a142c64a411581c203545af40f1815e137a075c4cf062502de0758981016202dc3ff40eb8f8e23b405a88ce819702cc3dc80b70f6502ce05880b3112101de208808b00ee123205ec003181d02ee607818b175901061c781d300820582055c42d137101fe2e380bb03cd002e005861700fd024654480d1169901fe03f809081531534025850b050a024e0ee8ec70ad9024616789d5187e0d3c1be408f84c6060a046c0eb08f5022e24f84b8810f0274455407f8c36002a03dce450ae215d41618d5680f3027c078403183fa00c200bc091002d00e66408b55052233f2008c3d50522131a005c07b0016004403c803880f730fc01c40799bce010a032c2a5025d00e61678011069e0492008cdd3002201e423785ab085a0f846cb8dc506e600e42e1844b00c900e601c849d00f61864775842d023a269c3cc8d4f0612039203dc0391dd601ec30c874e80f70f841b981bc80730f841b9803880f3002c03c40119ba6002c008861900fe273401cc791037900765ab82911a1d0046008800b00f23bac00e807b093a10b408e87f7010e362c32886e10dca16ac2378dc51b2e0f841b98799138a0e1c01c408787c20dcc3cf8e5280f701e477589d480cb140c01d401d869e0f841b985ab095e1c0404381528023069c00e800b00f6022c30c808d095e004409d819f0df601944d14011811a10b41f083730b5611bc20984af1bd23b444258011022a170c21485031dda0ffc049408d8c320b141928601069e01b4047819f02d20d24601408b8016007403d814900d901ee30c89cc80cb31fc6658120803b002c0d384af069e01ec00e841308de1c042d583e104fe0e2c0a98087011e067c2258064810f17c421685ab08de104c6f48ed1022a1adc6c985110bbd01ee77581a700f3006c4e64065895e0d3c1a481191d5202f45e2879d0efe076c3aa401d803627f2005c0651bce01ec032834f001610141e9400b803a002c4278065081a215422d807b102e05bc0c0830d069e358c2cd8086803b01ec00e807880f7019404580a91abe002c032841b081604b418480ab00f61ebc427883510aa21640b880b50ad63bcc3608651031101ee0328d7908ae102c202800b00f61fec4bf89e513d60a9404640ab9af2110c20584051a7e352416b83f5071a396a03dc49f00f502a60328d5f0116002c1678807132e0a944f6830d00ca127c42f845d08420de4403840b13f2023469f89fa811b018408f83eb0152029c009408b9b4e019203dc4211c6201de1bc807680f301e4005874d0e96205c47482311c620c7c2f58171061a37d43278693060a153c37b83030b1e194c3658717093e117421084f3094a167404587050b7219341ee81c10a1204c435e407980160b3c4f6885f063a23ca03bc3b9078d019603286190016274a032c00b059e275a005cdd300ee01940058619062202ac24f841b069e01e4225859b00f6058a03cc311069e268c1918d4f019604743508079011a2422055c61911bd02366e4897080ef019400582cf1ba601dc0bf841b069e238c0b7844b0b36275422c8d6300f704746ac807b036d021e18a85fe80ef374c4ea88e3010e11f40f78076810f1164727844f0256269c3cc879b12ea27142708289011a0f9c7104079874e11f475a81b71af5007608f817c80170194257841b010e0b3c032801d001618646af8079093e02aa095c44f02f102ae6af8971136217ac0558012803b12bc20d808702fe11f40f7801d00ef07941a78349121a269c4ba81190299007671585a90b3611f40f78d5f027626d44ea879b0f3205c422c86b71ac6007408e817702ea059c03b8eda823326d418c89a680f30ca4192861912f50076727879b0f3205ca005c00b003a357c30c87f28017106c1a7800a803b106c1a787f70017067c09d847d02ca38fc00580790256007408c418b84d22b4a08cc119031d02ae0b880ab0c6a1c0a0a6c2df03b6321a000c52d13ba0002046c22b13a901966e982cf011a18640328842811b01944288171061a217422c808d0b3611346b1408d8e621cbc30e4065831618640c5808d02fe01942cd86f702e226d2032c17f0b86117424f85f91c56380c24980651bea108432883790dc238e41e34065823e127c48989e705d601940a686490c96194429786e302f612e437280a506f23afc3fe408d82fe02344d3418d8b3635aa0c5c311083604a41a78315023e17f42ff8b730926166c0dc83c31b5e1b340528ae6811b047c0468135031a0b842cd818b0c9217e41bc865109263b4c1e54119827612bc23e819f1cda04640ba86a482ff0c344da417d86b20d440b7849f02fe194c325845d0df20d4c6ed414f829e03740be418f827611f471f8d7b00f2002c1a480bc823304ec23e85c31ab233e41bd841902320d6a0c6c45d0741062e24f8dab1aca12e20c4c49f02fe060608f884482db) (ReplayFast.packedGroup 6 0x199403e81b902b6067c017888c827b00c400982af002207b409e803d807a043a09ec0e902fe05d4272804d1bf603666d685d1025d00460188011043e004c0c180fb0301004600980310562004200ccc3b02b10046018821f027a0bec0e38011163a088c55280d90aca028c26684d309b628f451f801881b3087c0c580d1055e087c2bf853f02b2036400587e6827b004409e81038206303a09ec0310b0604f20e1c149037107063f3800b0f6506ee56980d11661037606e8b1901a22d7a06ec0dd01ae2afa0d9cb5f050632fa0cccc4f04d22c420cac1a50a3a2a9a008c011006104e668780931a110046111821f03da0ac42c1857f002604f409c84bb0a9200440c581898322012c04981638312058a0c8ca7704d2292209ec2c30a66219408b4115822a04f2033c4e500cd05de1a183668063025c018416d80ca03c635c816881271524302828f012500c601880f082d70a3c14684bb1292062a0b2c13b008900c601885fd1c52155c12041579aba17f2098c803100a185440040eb836e2f62018c0fb0062011e75085fe8063011c018857f056a004c0468177032203ac6fd813081d7004c0c0804d02fe06a40b2408d811a396c0b681a5007e03aa098c0310b02004c0cc857f037621942fe83770922124c0a08117078e148c28a8517007e05dc05681310cf2048c03e41179c2a17f43f28450806307041598013022e160c1fb80310a4603a208bcdfb0382004c2c282c303020acc43285ff0bfa1ae470a84930be2164428783c7007e045c0568e9b032a05ac0cb81570aa207e40d941c1856a011e08183808063161420183c501be011c01841bf8a3213540f341bb8576285a07fc0ff00663a320d9ca8314f62a7c1668a94833f2e345c182511735065e6598d0d04a2313a02bc0570a6905962e881651b5906460c8819e81db05fc157858507ee0f1407680df02ee0e8c0cb88fd122a02d43e5419186c601f2090c17f01be06a41d1831309c61bd4294852d0a0a0482075c17f0302037c0d48507074603aa0b2c1650322342c0f88c5e835b132c0f340678bb2019a076c05701d900c60bf8181035a00c41d18aa4835b0e0c0d1c1a314ed037e06f8d1c83570d8c5ec41a79a42330412b8b1a833f069c0cf41a989ca13ac630417f82fe3482014c18102ee391c0cd828309d62a0c06b83a50051069e0d38b4705022d220d3c28d050e31c2098c16d0262035c0d2ca77154a068e1288a82833f2d7464782831975066e61a8c2705062d020c8c19102c906660598d1e832f065c62f8a77041e313a0cbc197040a081c55141979a16082454d4195997631641288d1a832307ec0fa8c4e82db05b426e418f9a460a445b0418b96c62afc1348b4082c7316468d8269162d05660ac816304d234941488b62831301ac05d418382be325a0c0c091192d05fe62f8251198105b60b681f503fa29da018cd251a4231846618aa5192e13ac018417796c605d65a08251169105b662f8aa303e632520b2cc95184e081c642416398c60a445a0415f95e609a46134159963e0a4455f413998ba09a458c411786c602f2074c0e9193231c41458b4681d303a4276828516c903a666282911691037e62d8251197902ce65f825118b90246613825118e1001e0038163022e001c20585fd092615f46c280e8803338ec71340078032045c003809701c1001e00385ff0b52045c29f80e10b1a189408285550302037a00cc007022e15d42b88065058604e2006c091160d001e6fd80f102be00345168a2f022e05d42ff80e70f7602cc58381050aaa00642c683f70af6145428b8e1b02a608fc4a48e5f001e001c5a6842501a211545448beb02b2021200cc1170aaa17fc27f80650a1a0062059c0e7001a019408b803d0a3a0b0c0b2858d07ee02b4650800f012a2d3409e8287016602d428c81eb19ca0cfc43341658bfe13fc2868e1482bf37ec050400d82be00340b1c4050b19057e0b2817d0bfe057c2d581170586058c0bc416580ca17fc0af811700f600340b680e71c0a39f40b282c302ee10520b6c0650bfe057c08b807b001a05b40b98e5702ef05fc28c8577030205dc08241818bfe16ac0b1c16302a7038405180fb02a505fe03285ff0b5238520b9c893112e1864447415f9bf6028407387bb02ea057c151817282bf17fc08b815f09fe03820afc1750142039c0068117015e04140af85190aee05de08a86f10451057e16180651c29048e0af815908a9037e1fb857a803317f435b8019047d028645680a10c36186445b40a19166185c45a40658386071c26f400d80ca045c28680a101be003426f82c302f100362868b8b02460414006817882db1cec39e86190e7d037e07386b90a1a151420580d91bf605cc15088ac81b32254447861b1125028635c81170a1a05b408b857d00ca0364110851d0141036608b851d0855019608b857d00ca037c655857901c203244c280d90f69037e35c81170a1a037c0bb82c302f205f604b84de82f3071c2aa813882ef151420587bb02e60a8c0bac8950b8a225a0b9c87710ea21e206fc6b9022e14340b981c701be1c8c70a4173822e1ae4286816d89be070c0b4c2c31c29037e2be80e10442147406f4065822e15f40b6853f1bf61ae42ff816900ca36142fe85ef0b61019603288ac82db05b415482a505421ec20b2c11b1b3206d2070c16509bd)) (q (ReplayFast.packedGroup 6 0x2da010c1790261005e011857a801f000400e85868003000461d80210022085c10c81ed00022abc0078c611a4234345528d25004e06a4220400f8022008410c85850562000400783f700ad003e00880010042003c25b82c50432004c15782b1042e07b455782c3002e12ec0a581990322139428285d90a4e1bcc34880291b320092014c0a10016200c17b81c30375005e0088001004207840e2802314a5003e0008011002e003c0f540178002005c0084025837202ea010c0110002005c0f3800f801e03ca00bc4d304790006008800105f608440a24001802e040c0028011004214640f38211055e0002010c0170042004c0088025055e00c40144025802e00840088033004900a61578585080603fc0768aa48003005c63080211a42004c00880250ad2107c2c081951a3e08241d281970bb2033460780df037200fc0a483010002035c5b14025802616141e282b503da085c0908aa4804300440e285130b06009200bc011002e00a401040338422011a014c2af056600c40148519000a079a018ce97142a003c0d64029855e161420180ff00260acc07681a28047133470a40218022008428c81c50b020092010c0170022161401081ed0422085c00983c502420692010c0170b0a041c15a4005800a044a00ec0110a26071407840178022160c28981c50586045a008c03103da0044003800b0052325c63b80210ba2007400b8c950452008c0828af300f2098c5a380331409008e113822906da07b4011401d804217440148c97002231dc003800b006207b400e810515e6098c00b8c950066023c50282ad19262d1c06d8a7b178603d407c812b193100ce2728038804300a464b801118ee001c005803103da012c010810515e6098c0198c9509ca00dc64280790bb22d1c50280398d061a0416986db098100de0148031002200841148033992e31dc57982630856001c00581ed044229ec06d8036804703f40178039009900860258029192e0044003800b006207b401080330b1a0404113802f0046013663b8c7104962d1c08a82ab046d012e008802918ee001c00580310042012c082842b15e6088464a858d0b0e321407a85d9168e034c204880280970294010805d0052325c0088c77000e002c01881ed002e32542c684e507ce040407d8c8518e21764125854b100627dc5e181b9010227bc28086e70c8a038c039855e806f0ab434086db0ac6130c2b340298052039c00b80110b1a00740828587085600a4010803706da0b0c20180650bfe17f40a985af0d6e090c248848f0a2e145400781230109003606a800c807302540624033802200c411084df013200cc1b680fd015900be04c8e96805300a400e840902ad00a6008801d085604140328007006207b400b858d0b0e0f9c2aa802101ea00a4715859b09fe0b0c6c985e71c9e11bc0dc8beb007200bc0698b30805f002c40087ad0fe2047c30940298b0e04142c680f50ad2001c005840307ee00a4017803901a62d845ab85d913ee27bc04189f080732c6c58e8abf0c1e1394278402f9002200c30a8dfb100900a66748cd719ce2d3427285d9009a200c6d680b513e100860088017004100961bb811680473894378401d802e00f400e4021845200c200ec011044e00c200bc0310a6605b4008c017192e004464a84e5006207b4009801d02be2bcc10e825714f6321463885d900462d1c4a48c990232149c37786a91dbe0082011c0d1004a00866a68c90803b03ec0098017192e00f4048401780620ac400b401983561f1200bc011006200a400b801d1a4239e458e82af16c6006410e8aa501a207041488c3b1a4900660f680191a1900760188017005200440f6801d129215942a38021043a00bc01c850709ca008c025813900d6300201cc04b1a46024c68c806b181900be2b2854715462a6c28384e5004717640b040219292004c0f6814b097606240d485070026252425d85650a8e027c0f680510332031c2ec83cf0a4e1bb436b856f02d6058a00ec017187600c40088029002e008410e82af03da008c017818f0a0e139400e85d90a4e1bb416081df058a0b2401c81d90bfd00be16181c7038206ec2ff81b9036e13fc3e0813b02ce1a340a6812e80472a8c5288a9b154e139402685d9052236b2010c01303da052c0cc80198026062c02681a90bb200646d64017805200c400982af002207b417d81a7043a005c6618aa5163a343402585d9005e34942c08d1f074a0084011402f850a02a40e08601014e05ca00bc017005200c40098011034e141c17d821d03da139404685270dda0b0403381df005e0b2c3e2806b17b100be0178b1080cf292412b8a82802f00c400982af005203ac0c38011034e141c17d821d03da019c6618b63154a2c74068801680cf00c401482fb043a004c00881a7055e07b42728067009602346d680e90b0203740d983a5017a070c000408d8bb2183c017c257196500a607d8013002200a415c808c805300c4157801103da00a46908cc316c6141c02682831aa6070433986d90d3e139c69380b30b02347c06b8aa51d5a06a401740b39a42141c2c28d25078a15342b68d1d0c0213a406c40298062004409e8581007a00a2033caa3150629440338a9a8053004c15781ed02fe05d405984e5005e068c01480d7038100be026850700260abc0f681970bb236b4293819b0dde) (q (ReplayFast.packedGroup 6 0x3947028339013a00c4438801d08b20e0408886dd101600245e240218056002a00fc00b002604dc00f82af02ee005c011800b055e000c0148137000a003c44c83670182185445380e5013a008401388a0803f002c009802d003e2292016c00b0342000c014800f101621c444c81270c8e1a24655801700d20092001c00d0016004c00181370047008c452400b801600344dd80250052033c09b8005113a003c46b81b7016237ec4df802706960cf40648b32805304dc0068001005a00a4009402d81ce00b409b8dfa805b00b400687f2805b002c3f68137000a00bc072802c804b00344b8803712ce004c25880251111002e005803d001a2292014c029061e0c2c44e403d8016186c453803d000a119201ec619115100a6014889a807713ec6cd8625020900d601d803519de091c664403584c200d201dcd1b1976092c672403987ce122201ac255194500760378096800f00545108006802b00d40094009802a00141af801302ba002400e834d02ca01c2004c15d0586001407381bd003a00241a684831ac100560098015189a0e0200ac01501750016002806f0f0a1dbc0738013045e1c9400981c70e72219418780a715f900de444800b12d100c61f1888880572294009801f803e008e000830f136100163c4800b0e71000e001802b006e004c2ff8005007a025c3e082af011219dc61d8587130a085475380be800b000c015803701ce04fc0098023000a002401a82af06c601fa011c003002600ac05782708023004455d826b1685004613382651581000e01b80130962000c000836d055e00446268a21002b0054133826515b50056564826b176d00461b682af008201f2001c71501ce00dc03a815d027e004c0018023002a00e400485308007039c00984b10082016c0a18d4d055e0044018800307be00147558d3f01962cea01bc013003e00da01cc53101360014157807e802b008c626804f055e0052011c35f00a6008a01bc4b101ce004c2fe80af092600dc17d8109000a0024157807d06c606d40a3807e806f025c0878d4d03a218941e5403584b2313408440338406174c0c2403190da156c434402d80221ed200bc8a9001e2752006cc3f001900460098011003e37ea008c0110962009402440118962004403780390f0a1e1c0164011802e027403780350962003c00b80cf036a01bc0948b73002212c40078017019e06d404e836900620c5c0194035801e047c02a8839102a1cac19884fd004e20fa019c16f08b204cc6fb810b023e196c32e86510c96053a00bc01701ce1faa008c01711aa003e008800f0053002c4d4402187da02d42b5891b0dbe1afc38b81cf090e00ca008c4b1001e004200ec47d00f6377a008c31518ea0002007ccab002e003c02485d10021006e24e83ef00c61b9200bc4b1007100460d0813b008a26cc49383d70396007c03e400f8962003c005801b037212743f6883b003a38bc4d4899b02e204d401489bd00221d7c4db80171bf60c24010811d151d005e00581291372005c5b8402980161e24232401d8036002c25881250f16007423785ab085a1c046e28d9700750076005801b137e007441d84b1024a00dc00789a913360cbc0dc812906922dd200ec00b003612c400781b91352051c01a8968803732ac258803f001e0074014804700360abc29f8e2b00da166c04e811f1b96184a00dc013093a12c400f80250f0a2664021890301ca192402f870b0a5e006a023c4b100721faa021c903024e2662014c4b1005200fe02480398026009600f8024805f1fdc30a87f48053007400784b102aa35c401580130002046c187829b0fd626ac0538028803b12c441c802f103a007c000400f803a37bc007401d8172003a00dc3e7003a006a007c03901ce12c40058125137e26a400587890f1617ac0de800b137205c424e84a1081231d400740398016039c41d40378016047408f80aa806716ec19c8ed4806320e4017c30f103900a628085c91d5d009e01385fc80233acc008400d801a04b2013c2c302810096187800080470d841af809a804336240a840178016047c41d400d801a06bc18a400d801a36e40d88314801b003423a8da900560c52006c06f1af21014719844301ee003469f8e7f1a9200fc06180ac801b10146bc846b08160c2400b800d113a20ec08f801d0d9a195c1bf817b02e202944ef89e1079a0de43fc839300c20fac193401d81160f0c1bc818c802f005c00588a6802f002c719840501ee35e4222840b002e1e9c406880f07d6185c4088dfd1b02064c4048eb3016a2d6200bc00b0f6a0bb40058e33080a03dc6bc84450816005c6c08193113e22846bc846b080a0fac0948b59173202d402c40178c2e002c45440118b9e34d2007cdc10ca6195c3658076801b010c0434007808e0412000c00701ce003c000800d18760412006c001003a001c008800f0b1a14640e2800d1d220fdc1618016801b004400785190041001e000801d0b1a1024007800d0af200040088519000e002c01289490046067426a81ea804b003c0068579000200742c680110a32001c005810501de008c0ce8021800a07aa006c00d0002007472b400d8002004400780271292009428c8007001600a4109802f001a1ca40104029801e000407040278022000400784df0a3207142ff84ff02d100960008011001e06fc0be4023836e) (ReplayFast.packedGroup 3 0x3400480050006002c00981370022001c0078035055e3554000801504aa09346334015986e099c66440078022029400480050006004c0148137004a0d3414f8015021a001c01d869d0b0e00cc2c68e2b0ad215e447080391391005600580110012004c09b82af06c6355403e401180120014001800b002604dc0828019001f009429088d5066e2662004c009001631341578a210146009409b80011cf200140098029002202c405a88df10c622e446d801b1c322362004c143026e0052002c01f0006002c0148137000a00840078899004a32ac00b8615114e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20974 : (runProg 6 (evenMask 217) (s20974,get4 s20974 0) p20974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h86 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,Z6056,Z1001,Z1001⟩,⟨(R u102 Z2086 102),(R (R Z7353 u16 16) u92 92),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z3211⟩,⟨⟨Z187,(R (R Z5096 u78 78) u86 86),Z187,Z187⟩,⟨Z1159,Z6806,Z1159,Z1159⟩,⟨(R u45 Z2299 45),Z7513,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3546⟩,⟨⟨Z392,(R (R Z5340 u26 26) u90 90),Z392,Z392⟩,⟨Z1488,(R Z6967 u118 118),Z1488,Z1488⟩,⟨(R u113 Z2558 113),(R Z7708 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3825⟩,⟨⟨(R Z695 u16 16),(R Z5544 u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1756 u38 38),(R Z7192 u92 92),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u120 Z2876 120),(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4955 u86 86) u93 93),Z35,Z35⟩,⟨Z1031,Z6416,Z1031,Z1031⟩,⟨Z2177,(R Z7390 u16 16),Z2177,Z2177⟩,Z3318⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1206,Z6850,Z1206,Z1206⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7569,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3614⟩,⟨⟨Z489,(R (R Z5428 u86 86) u87 87),Z489,Z489⟩,⟨Z1577,Z7011,Z1577,Z1577⟩,⟨Z2628,(R Z7787 u118 118),Z2628,Z2628⟩,Z3888⟩,⟨⟨Z809,(R (R Z5592 u26 26) u90 90),Z809,Z809⟩,⟨Z1850,(R Z7268 u118 118),Z1850,Z1850⟩,(R (R Z2971 u26 26) u62 62),Z4598⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4985 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z6614 u118 118),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u107 Z2227 107),Z7426,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3394⟩,⟨⟨Z335,(R (R Z5211 u86 86) u93 93),Z335,Z335⟩,⟨(R Z1304 u90 90),(R Z6897 u118 118),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u49 Z2490 49),Z7600,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3682⟩,⟨⟨(R u107 Z551 107),(R Z5451 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1605,Z7073,Z1605,Z1605⟩,(R u120 Z2673 120),(R Z4194 u86 86)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5619 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z7310 u16 16) u92 92),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u107 Z3033 107),(R Z4769 u86 86)⟩⟩,⟨⟨⟨Z159,(R (R Z5059 u78 78) u87 87),Z159,Z159⟩,⟨Z1110,(R Z6765 u16 16),Z1110,Z1110⟩,⟨(R u43 Z2248 43),(R Z7457 u118 118),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3465⟩,⟨⟨Z372,(R (R Z5244 u26 26) u90 90),Z372,Z372⟩,⟨Z1419,Z6933,Z1419,Z1419⟩,⟨(R u113 Z2521 113),(R Z7649 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3759⟩,⟨⟨(R Z612 u92 92),(R Z5502 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1654,Z7140,Z1654,Z1654⟩,(R (R Z2757 u38 38) u56 56),(R Z4336 u86 86)⟩,⟨⟨Z971,(R Z5710 u93 93),Z971,Z971⟩,⟨Z2043,(R Z7327 u16 16),Z2043,Z2043⟩,(R (R Z3100 u92 92) u128 128),(R Z4812 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4907 u78 78) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R Z6234 u16 16),Z1005,Z1005⟩,⟨(R u120 (R u102 Z2091 102) 120),(R (R (R Z7358 u16 16) u92 92) u118 118),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,Z3252⟩,⟨⟨Z192,(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),Z192,Z192⟩,⟨Z1163,Z6820,Z1163,Z1163⟩,⟨(R u45 Z2310 45),(R Z7525 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3572⟩,⟨⟨Z402,(R (R Z5347 u26 26) u90 90),Z402,Z402⟩,⟨Z1519,Z6974,Z1519,Z1519⟩,⟨(R u49 Z2587 49),(R Z7733 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3847⟩,⟨⟨(R Z746 u16 16),(R Z5553 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1774 102),Z7215,(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u120 (R Z2889 u118 118) 120),(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4961 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u92 92),(R Z6454 u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z2202 u110 110),Z7403,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3327⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5126 u26 26) u78 78) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1218,Z6857,Z1218,Z1218⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7576,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3633⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (R Z5433 u26 26) u86 86) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1581,(R Z7053 u16 16),Z1581,Z1581⟩,⟨(R Z2651 u56 56),Z7810,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4012⟩,⟨⟨Z813,(R (R (R Z5598 u26 26) u90 90) u93 93),Z813,Z813⟩,⟨Z1862,(R Z7296 u16 16),Z1862,Z1862⟩,(R u126 Z2983 126),(R Z4736 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4996,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1098,Z6722,Z1098,Z1098⟩,⟨(R u107 Z2233 107),Z7436,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3433⟩,⟨⟨(R Z350 u87 87),(R (R (R Z5222 u26 26) u87 87) u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1362,(R Z6917 u16 16),Z1362,Z1362⟩,⟨(R u49 Z2505 49),(R Z7608 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩,⟨⟨Z565,(R (R Z5459 u86 86) u93 93),Z565,Z565⟩,⟨(R (R Z1620 u87 87) u93 93),Z7098,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u49 Z2682 49),Z4230⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5635 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R Z7314 u16 16),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,(R u107 Z3042 107),(R (R Z4786 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R Z5068 u78 78),Z163,Z163⟩,⟨Z1114,(R Z6770 u16 16),Z1114,Z1114⟩,⟨(R u43 Z2252 43),(R Z7479 u118 118),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3495⟩,⟨⟨(R Z379 u16 16),(R Z5265 u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1423,Z6938,Z1423,Z1423⟩,⟨(R u49 Z2525 49),(R Z7656 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3765⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5511 u26 26) u87 87) u90 90),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7173 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,Z2787,(R Z4352 u86 86)⟩,⟨⟨Z986,(R Z5732 u93 93),Z986,Z986⟩,⟨Z2054,(R (R Z7333 u16 16) u92 92),Z2054,Z2054⟩,(R (R Z3104 u92 92) u128 128),(R (R Z4826 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4920 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R Z6248 u16 16),Z1016,Z1016⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7373 u16 16) u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u1 Z206 1),(R (R Z5108 u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R Z6825 u118 118),Z1167,Z1167⟩,⟨(R u109 Z2323 109),Z7532,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3585⟩,⟨⟨Z406,Z5362,Z406,Z406⟩,⟨Z1533,(R Z6992 u92 92),Z1533,Z1533⟩,⟨(R u113 Z2604 113),(R Z7741 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3866⟩,⟨⟨Z753,(R Z5576 u87 87),Z753,Z753⟩,⟨Z1784,(R Z7234 u118 118),Z1784,Z1784⟩,(R u113 Z2924 113),(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4968 u87 87) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1045,Z6462,Z1045,Z1045⟩,⟨(R Z2206 u110 110),Z7412,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3357⟩,⟨⟨Z308,(R Z5156 u78 78),Z308,Z308⟩,⟨(R u120 Z1246 120),Z6869,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2435,(R Z7584 u118 118),Z2435,Z2435⟩,Z3641⟩,⟨⟨(R u43 Z516 43),(R (R (R Z5438 u26 26) u86 86) u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1586,(R Z7059 u16 16),Z1586,Z1586⟩,(R u120 Z2659 120),Z4120⟩,⟨⟨Z823,(R (R (R Z5603 u26 26) u90 90) u93 93),Z823,Z823⟩,⟨Z1886,(R Z7300 u16 16),Z1886,Z1886⟩,(R Z2996 u90 90),(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5011 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,Z6739,Z1102,Z1102⟩,⟨(R u107 Z2239 107),(R Z7445 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3452⟩,⟨⟨Z354,(R Z5229 u87 87),Z354,Z354⟩,⟨Z1385,(R (R Z6922 u16 16) u92 92),Z1385,Z1385⟩,⟨(R u113 Z2509 113),Z7635,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩,⟨⟨(R Z588 u16 16),(R Z5478 u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u64 Z1629 64),(R Z7114 u118 118),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u113 Z2718 113),(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z925,(R (R Z5642 u26 26) u90 90),Z925,Z925⟩,⟨Z2000,(R Z7318 u16 16),Z2000,Z2000⟩,Z3052,Z4798⟩⟩,⟨⟨⟨Z167,(R (R (R Z5075 u26 26) u78 78) u90 90),Z167,Z167⟩,⟨Z1150,(R (R Z6775 u16 16) u118 118),Z1150,Z1150⟩,⟨(R u107 Z2272 107),Z7492,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3505⟩,⟨⟨Z384,Z5302,Z384,Z384⟩,⟨(R Z1434 u26 26),Z6947,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u49 Z2529 49),Z7665,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3795⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7178 u16 16) u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u120 Z2815 120),(R (R (R Z4372 u26 26) u87 87) u90 90)⟩,⟨⟨Z991,Z5771,Z991,Z991⟩,⟨(R (R Z2072 u38 38) u56 56),(R Z7338 u16 16),(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,(R u126 (R u109 Z3139 109) 126),(R (R Z4832 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4939 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1022,Z6318,Z1022,Z1022⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7381 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5115 u26 26) u78 78) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,Z6833,Z1174,Z1174⟩,⟨(R (R u109 Z2328 109) u110 110),Z7536,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3594⟩,⟨⟨(R u65 Z440 65),(R (R Z5419 u86 86) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1573,Z7003,Z1573,Z1573⟩,⟨(R u113 Z2614 113),Z7771,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩,⟨⟨Z774,(R (R (R Z5587 u26 26) u90 90) u93 93),Z774,Z774⟩,⟨Z1833,(R Z7251 u92 92),Z1833,Z1833⟩,Z2942,(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4980 u26 26) u90 90) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1068,(R Z6520 u118 118),Z1068,Z1068⟩,⟨(R u43 Z2223 43),(R Z7419 u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3382⟩,⟨⟨Z321,(R (R Z5195 u26 26) u90 90),Z321,Z321⟩,⟨Z1270,(R Z6885 u16 16),Z1270,Z1270⟩,⟨(R Z2483 u110 110),(R (R Z7593 u92 92) u118 118),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3656⟩,⟨⟨(R u107 Z542 107),(R Z5445 u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1590,(R Z7063 u16 16),Z1590,Z1590⟩,(R u120 Z2666 120),(R (R (R Z4138 u26 26) u78 78) u90 90)⟩,⟨⟨(R Z829 u78 78),(R (R Z5611 u26 26) u90 90),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1890,(R Z7304 u16 16),Z1890,Z1890⟩,(R u43 Z3016 43),(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5039,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1106,Z6752,Z1106,Z1106⟩,⟨(R u43 Z2243 43),Z7453,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3460⟩,⟨⟨Z363,(R (R Z5238 u26 26) u90 90),Z363,Z363⟩,⟨(R Z1409 u92 92),(R Z6927 u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2515 113),(R Z7644 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩,⟨⟨Z596,(R Z5493 u86 86),Z596,Z596⟩,⟨(R u64 Z1638 64),(R Z7131 u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u113 Z2726 113),(R (R (R Z4320 u26 26) u86 86) u90 90)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5657 u93 93),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2020,(R Z7323 u16 16),Z2020,Z2020⟩,(R u64 Z3070 64),(R (R Z4802 u86 86) u93 93)⟩⟩,⟨⟨⟨Z178,(R Z5087 u78 78),Z178,Z178⟩,⟨Z1155,Z6785,Z1155,Z1155⟩,⟨(R u107 Z2276 107),Z7504,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3524⟩,⟨⟨Z388,(R Z5328 u87 87),Z388,Z388⟩,⟨Z1468,Z6960,Z1468,Z1468⟩,⟨(R u113 Z2551 113),(R Z7689 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3811⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5526 u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1731,(R Z7183 u16 16),Z1731,Z1731⟩,(R u120 Z2821 120),(R Z4398 u87 87)⟩,⟨⟨Z997,Z5815,Z997,Z997⟩,⟨(R u120 Z2081 120),(R (R Z7343 u16 16) u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R Z4849 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4865,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1002,Z6124,Z1002,Z1002⟩,⟨(R u120 (R u102 Z2087 102) 120),(R (R Z7354 u16 16) u92 92),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,(R u64 Z3215 64)⟩,⟨⟨Z188,(R (R Z5097 u78 78) u86 86),Z188,Z188⟩,⟨Z1160,Z6809,Z1160,Z1160⟩,⟨(R u45 Z2301 45),Z7517,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3547⟩,⟨⟨Z393,(R (R (R Z5341 u26 26) u90 90) u93 93),Z393,Z393⟩,⟨Z1489,Z6971,Z1489,Z1489⟩,⟨Z2575,Z7710,Z2575,Z2575⟩,Z3830⟩,⟨⟨Z696,(R Z5546 u87 87),Z696,Z696⟩,⟨(R u102 Z1768 102),Z7193,(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u120 Z2885 120),(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4957 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1034,(R Z6436 u118 118),Z1034,Z1034⟩,⟨Z2178,(R (R Z7393 u16 16) u118 118),Z2178,Z2178⟩,Z3320⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1207,Z6851,Z1207,Z1207⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7570,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3616⟩,⟨⟨Z500,(R (R Z5430 u86 86) u87 87),Z500,Z500⟩,⟨Z1578,(R Z7012 u118 118),Z1578,Z1578⟩,⟨Z2648,Z7788,Z2648,Z2648⟩,(R Z3980 u78 78)⟩,⟨⟨Z810,(R (R Z5593 u26 26) u90 90),Z810,Z810⟩,⟨Z1853,(R Z7293 u16 16),Z1853,Z1853⟩,(R (R Z2972 u26 26) u62 62),Z4676⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4986 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z6616 u118 118),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z2228 107),Z7428,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3395⟩,⟨⟨Z341,(R Z5213 u86 86),Z341,Z341⟩,⟨(R (R Z1305 u90 90) u93 93),Z6898,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u49 Z2491 49),(R Z7601 u118 118),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3684⟩,⟨⟨(R u107 Z554 107),(R Z5453 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1608,(R Z7078 u118 118),Z1608,Z1608⟩,Z2674,(R Z4196 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5620 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R Z7311 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u107 Z3035 107),(R (R Z4771 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5060 u26 26) u78 78) u90 90),Z160,Z160⟩,⟨Z1111,(R Z6766 u16 16),Z1111,Z1111⟩,⟨(R u43 Z2249 43),Z7458,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3488⟩,⟨⟨(R Z375 u16 16),(R (R Z5246 u26 26) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1420,Z6934,Z1420,Z1420⟩,⟨Z2522,(R Z7650 u92 92),Z2522,Z2522⟩,Z3760⟩,⟨⟨Z613,(R Z5507 u86 86),Z613,Z613⟩,⟨Z1659,(R Z7141 u118 118),Z1659,Z1659⟩,(R (R (R Z2758 u38 38) u56 56) u62 62),(R Z4346 u86 86)⟩,⟨⟨(R Z983 u87 87),(R Z5719 u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2044,(R (R Z7328 u16 16) u118 118),Z2044,Z2044⟩,(R (R Z3101 u92 92) u128 128),(R (R (R Z4813 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4908 u26 26) u78 78) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,(R Z6236 u16 16),Z1006,Z1006⟩,⟨(R u120 Z2092 120),(R (R Z7360 u16 16) u92 92),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z3258 u128 128)⟩,⟨⟨Z193,(R (R Z5103 u78 78) u87 87),Z193,Z193⟩,⟨Z1164,Z6821,Z1164,Z1164⟩,⟨(R u45 Z2311 45),(R Z7526 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3575⟩,⟨⟨Z403,(R (R Z5349 u26 26) u90 90),Z403,Z403⟩,⟨Z1521,(R Z6978 u118 118),Z1521,Z1521⟩,⟨(R u49 Z2588 49),(R Z7736 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3849⟩,⟨⟨(R Z747 u16 16),(R Z5566 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1775 102),(R Z7217 u92 92),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4963 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u92 92),(R Z6456 u92 92),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2203 u110 110),Z7405,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3328⟩,⟨⟨(R u102 Z286 102),(R Z5151 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1223 u56 56),(R Z6859 u118 118),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7578 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3635⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z5434 u26 26) u86 86) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1583,(R Z7054 u16 16),Z1583,Z1583⟩,⟨Z2652,(R Z7813 u118 118),Z2652,Z2652⟩,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨Z820,(R (R (R Z5599 u26 26) u90 90) u93 93),Z820,Z820⟩,⟨Z1873,(R (R Z7297 u16 16) u92 92),Z1873,Z1873⟩,(R u126 Z2984 126),(R (R Z4738 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4997,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1099,Z6723,Z1099,Z1099⟩,⟨(R u107 Z2234 107),Z7439,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3434⟩,⟨⟨(R Z351 u87 87),(R Z5223 u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1365,(R Z6918 u16 16),Z1365,Z1365⟩,⟨(R u113 Z2506 113),Z7610,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨Z579,(R (R Z5461 u86 86) u93 93),Z579,Z579⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7108 u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u49 Z2688 49),Z4241⟩,⟨⟨Z883,(R (R Z5637 u26 26) u90 90),Z883,Z883⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R Z7315 u16 16),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,(R u107 Z3044 107),Z4790⟩⟩,⟨⟨⟨Z164,(R Z5070 u78 78),Z164,Z164⟩,⟨Z1115,(R Z6772 u16 16),Z1115,Z1115⟩,⟨(R u107 Z2269 107),Z7489,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3496⟩,⟨⟨Z380,(R Z5267 u93 93),Z380,Z380⟩,⟨Z1430,Z6941,Z1430,Z1430⟩,⟨(R u49 Z2526 49),Z7660,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3773⟩,⟨⟨(R Z617 u92 92),(R (R (R Z5512 u26 26) u87 87) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z7175 u16 16),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2807,(R Z4366 u86 86)⟩,⟨⟨(R Z988 u87 87),(R Z5735 u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2056,(R Z7334 u16 16),Z2056,Z2056⟩,(R u45 Z3121 45),(R (R (R Z4827 u26 26) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4922 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z6278 u16 16) u118 118),Z1018,Z1018⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7377 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3263⟩,⟨⟨(R u1 Z213 1),(R (R Z5110 u78 78) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,Z6826,Z1168,Z1168⟩,⟨(R u109 Z2325 109),Z7533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3589⟩,⟨⟨(R u1 Z414 1),(R Z5372 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z6993 u92 92),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u113 Z2605 113),(R Z7742 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3868⟩,⟨⟨Z758,(R Z5578 u87 87),Z758,Z758⟩,⟨(R u43 Z1789 43),Z7235,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2928 113),(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4973 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1057,Z6464,Z1057,Z1057⟩,⟨(R u43 Z2212 43),(R Z7413 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3359⟩,⟨⟨Z309,(R Z5184 u78 78),Z309,Z309⟩,⟨(R u120 Z1247 120),(R Z6870 u118 118),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R Z2457 u16 16),(R Z7588 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3652⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5440 u26 26) u86 86) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1587,(R Z7060 u16 16),Z1587,Z1587⟩,(R u120 Z2661 120),(R (R Z4130 u78 78) u86 86)⟩,⟨⟨(R Z824 u78 78),(R (R (R Z5605 u26 26) u90 90) u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1887,(R Z7301 u16 16),Z1887,Z1887⟩,(R u43 Z3002 43),(R (R Z4754 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5023,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1103,Z6742,Z1103,Z1103⟩,⟨(R u107 Z2240 107),(R Z7447 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3454⟩,⟨⟨Z356,(R (R Z5235 u26 26) u90 90),Z356,Z356⟩,⟨Z1397,(R Z6923 u16 16),Z1397,Z1397⟩,⟨(R u113 Z2511 113),(R Z7639 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3721⟩,⟨⟨(R Z590 u16 16),(R Z5480 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u64 Z1632 64),(R Z7118 u92 92),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u113 Z2719 113),(R (R Z4264 u26 26) u90 90)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z5644 u26 26) u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2003,(R Z7320 u16 16),Z2003,Z2003⟩,(R u64 Z3063 64),(R (R Z4799 u86 86) u87 87)⟩⟩,⟨⟨⟨Z172,(R Z5078 u78 78),Z172,Z172⟩,⟨Z1151,(R Z6777 u16 16),Z1151,Z1151⟩,⟨(R u107 Z2273 107),Z7493,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3506⟩,⟨⟨Z385,Z5311,Z385,Z385⟩,⟨(R Z1435 u26 26),Z6950,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u49 Z2530 49),Z7680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3797⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7179 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2816 120),(R Z4374 u87 87)⟩,⟨⟨Z992,Z5776,Z992,Z992⟩,⟨(R u102 Z2076 102),(R (R Z7339 u16 16) u118 118),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u109 Z3143 109),(R (R Z4833 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4952 u86 86) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z6320,Z1025,Z1025⟩,⟨Z2155,(R Z7383 u16 16),Z2155,Z2155⟩,(R u64 Z3283 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5116 u26 26) u78 78) u90 90) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,(R Z6839 u92 92),Z1201,Z1201⟩,⟨(R u45 Z2330 45),Z7539,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5420 u86 86) u87 87) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1574,Z7004,Z1574,Z1574⟩,⟨(R u113 Z2616 113),(R Z7772 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3882⟩,⟨⟨Z775,(R (R Z5588 u26 26) u90 90),Z775,Z775⟩,⟨Z1837,(R Z7261 u118 118),Z1837,Z1837⟩,Z2946,(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4981 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z6537 u92 92),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u43 Z2224 43),Z7423,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3388⟩,⟨⟨Z323,(R (R Z5208 u86 86) u87 87),Z323,Z323⟩,⟨(R Z1278 u26 26),Z6886,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z2484 u110 110) u128 128),Z7597,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3660⟩,⟨⟨(R u107 Z545 107),(R Z5447 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1591,(R (R Z7064 u16 16) u118 118),Z1591,Z1591⟩,(R u120 Z2667 120),(R Z4152 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5612 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1913 u38 38),(R Z7305 u16 16),(R Z1913 u38 38),(R Z1913 u38 38)⟩,(R u43 Z3018 43),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5042,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z6756,Z1107,Z1107⟩,⟨(R u43 Z2244 43),Z7454,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3462⟩,⟨⟨Z365,(R (R Z5240 u26 26) u90 90),Z365,Z365⟩,⟨(R Z1410 u92 92),(R (R Z6928 u16 16) u118 118),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2516 113),(R Z7646 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3741⟩,⟨⟨Z602,(R Z5494 u86 86),Z602,Z602⟩,⟨(R u64 Z1643 64),(R Z7132 u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R Z2731 u118 118),(R Z4322 u86 86)⟩,⟨⟨Z941,Z5687,Z941,Z941⟩,⟨Z2021,(R Z7324 u16 16),Z2021,Z2021⟩,Z3080,(R Z4804 u86 86)⟩⟩,⟨⟨⟨Z181,(R (R (R (R Z5089 u26 26) u78 78) u86 86) u90 90),Z181,Z181⟩,⟨Z1156,Z6797,Z1156,Z1156⟩,⟨(R u107 Z2277 107),Z7506,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3531⟩,⟨⟨Z389,(R (R Z5329 u87 87) u93 93),Z389,Z389⟩,⟨Z1471,(R Z6961 u92 92),Z1471,Z1471⟩,⟨(R u113 Z2552 113),(R (R Z7693 u92 92) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3813⟩,⟨⟨(R Z692 u16 16),(R Z5527 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1752 u38 38),(R (R Z7184 u16 16) u118 118),(R Z1752 u38 38),(R Z1752 u38 38)⟩,(R Z2839 u87 87),(R Z4402 u87 87)⟩,⟨⟨Z998,Z5851,Z998,Z998⟩,⟨(R u120 Z2083 120),(R Z7345 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z4856 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4867,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,Z6140,Z1003,Z1003⟩,⟨(R u120 (R u102 Z2089 102) 120),(R (R Z7355 u16 16) u92 92),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,(R u64 Z3220 64)⟩,⟨⟨Z189,(R (R Z5099 u78 78) u86 86),Z189,Z189⟩,⟨Z1161,Z6812,Z1161,Z1161⟩,⟨(R u45 Z2306 45),(R Z7522 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3553⟩,⟨⟨Z394,(R (R Z5345 u26 26) u90 90),Z394,Z394⟩,⟨Z1490,(R Z6972 u92 92),Z1490,Z1490⟩,⟨(R u49 Z2576 49),(R Z7723 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3842⟩,⟨⟨(R Z697 u16 16),(R Z5548 u87 87),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u102 Z1770 102),Z7203,(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R (R Z4426 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4959 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1036 u92 92),Z6450,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2195,Z7399,Z2195,Z2195⟩,Z3322⟩,⟨⟨Z247,(R (R (R Z5122 u26 26) u78 78) u90 90),Z247,Z247⟩,⟨Z1209,(R Z6852 u118 118),Z1209,Z1209⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7574 u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3620⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z5431 u26 26) u86 86) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1579,(R Z7027 u118 118),Z1579,Z1579⟩,⟨(R Z2649 u56 56),(R Z7791 u118 118),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z811,(R (R Z5595 u26 26) u90 90),Z811,Z811⟩,⟨Z1856,(R Z7294 u16 16),Z1856,Z1856⟩,(R u126 Z2973 126),Z4692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4988 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1096,Z6620,Z1096,Z1096⟩,⟨(R u107 Z2229 107),(R Z7430 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3399⟩,⟨⟨(R Z347 u87 87),(R Z5219 u86 86),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1360,(R Z6901 u16 16),Z1360,Z1360⟩,⟨(R u49 Z2495 49),Z7602,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3694⟩,⟨⟨(R u107 Z556 107),(R (R Z5457 u86 86) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1617,Z7079,Z1617,Z1617⟩,Z2678,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5624 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1982 102),(R Z7312 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u107 Z3037 107),(R Z4773 u93 93)⟩⟩,⟨⟨⟨Z161,(R (R Z5062 u78 78) u93 93),Z161,Z161⟩,⟨Z1112,(R Z6767 u16 16),Z1112,Z1112⟩,⟨(R u43 Z2250 43),Z7463,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3489⟩,⟨⟨(R Z377 u16 16),(R Z5247 u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1421,(R Z6936 u92 92),Z1421,Z1421⟩,⟨(R u49 Z2523 49),Z7652,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5509 u26 26) u87 87) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1665,Z7142,Z1665,Z1665⟩,(R (R Z2759 u38 38) u62 62),(R Z4348 u86 86)⟩,⟨⟨(R Z984 u87 87),(R Z5722 u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2046,(R Z7329 u16 16),Z2046,Z2046⟩,(R Z3102 u92 92),(R (R Z4815 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4912 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1007,(R Z6242 u16 16),Z1007,Z1007⟩,⟨Z2093,(R Z7365 u16 16),Z2093,Z2093⟩,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5104 u78 78) u87 87) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,Z6822,Z1165,Z1165⟩,⟨(R u45 Z2312 45),(R (R Z7527 u92 92) u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3582⟩,⟨⟨Z404,(R (R Z5351 u26 26) u90 90),Z404,Z404⟩,⟨Z1522,Z6979,Z1522,Z1522⟩,⟨(R u113 Z2602 113),(R (R Z7737 u92 92) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3854⟩,⟨⟨(R Z748 u16 16),(R Z5572 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1776 102),Z7218,(R u102 Z1776 102),(R u102 Z1776 102)⟩,(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4965 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z6458,Z1042,Z1042⟩,⟨(R Z2204 u110 110),(R Z7407 u118 118),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3339⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5152 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1227 u56 56),Z6861,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7580,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3637⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z5436 u26 26) u86 86) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1584,(R Z7055 u16 16),Z1584,Z1584⟩,(R Z2653 u56 56),(R (R Z4072 u26 26) u90 90)⟩,⟨⟨Z821,(R (R (R Z5601 u26 26) u90 90) u93 93),Z821,Z821⟩,⟨Z1879,(R Z7298 u16 16),Z1879,Z1879⟩,Z2986,Z4741⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5006 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1100,Z6725,Z1100,Z1100⟩,⟨(R u107 Z2236 107),(R Z7440 u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3439⟩,⟨⟨(R Z352 u87 87),(R (R Z5224 u87 87) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1371,(R Z6919 u16 16),Z1371,Z1371⟩,⟨(R u113 Z2507 113),(R Z7628 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩,⟨⟨(R Z586 u16 16),(R (R Z5463 u86 86) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),Z7109,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u49 Z2694 49),Z4243⟩,⟨⟨Z895,(R (R Z5638 u26 26) u90 90),Z895,Z895⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R Z7316 u16 16) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,(R u107 Z3045 107),Z4794⟩⟩,⟨⟨⟨Z165,(R Z5072 u78 78),Z165,Z165⟩,⟨Z1116,(R Z6773 u16 16),Z1116,Z1116⟩,⟨(R u107 Z2270 107),Z7490,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3498⟩,⟨⟨Z382,Z5270,Z382,Z382⟩,⟨Z1432,(R Z6942 u118 118),Z1432,Z1432⟩,⟨(R u49 Z2527 49),Z7662,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3793⟩,⟨⟨Z618,(R (R (R Z5514 u26 26) u87 87) u90 90),Z618,Z618⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7176 u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R Z2809 u56 56),(R Z4368 u86 86)⟩,⟨⟨Z989,(R Z5751 u93 93),Z989,Z989⟩,⟨Z2058,(R Z7336 u16 16),Z2058,Z2058⟩,(R u126 (R u109 Z3134 109) 126),(R (R Z4828 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4924 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z6280 u16 16) u118 118),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7378 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5112 u78 78) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1169,Z6830,Z1169,Z1169⟩,⟨(R u109 Z2326 109),Z7534,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3591⟩,⟨⟨(R u65 Z434 65),Z5383,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R (R Z6997 u92 92) u118 118),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93)⟩,⟨(R u113 Z2612 113),(R (R Z7744 u92 92) u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3875⟩,⟨⟨Z772,(R Z5580 u87 87),Z772,Z772⟩,⟨(R u107 Z1815 107),Z7240,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2934 113),(R (R Z4458 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4976 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,Z6484,Z1064,Z1064⟩,⟨(R u43 Z2214 43),Z7414,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3372⟩,⟨⟨Z310,(R Z5186 u78 78),Z310,Z310⟩,⟨(R (R Z1248 u86 86) u87 87),Z6871,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨Z2479,(R Z7589 u92 92),Z2479,Z2479⟩,Z3653⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5442 u26 26) u86 86) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1588,(R Z7061 u16 16),Z1588,Z1588⟩,Z2663,(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R Z825 u78 78),(R (R (R Z5607 u26 26) u90 90) u93 93),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1888,(R Z7302 u16 16),Z1888,Z1888⟩,(R u43 Z3005 43),(R (R (R Z4755 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5026,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1104,(R Z6748 u16 16),Z1104,Z1104⟩,⟨(R u107 Z2241 107),(R (R Z7449 u92 92) u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3456⟩,⟨⟨Z359,(R (R (R Z5236 u26 26) u90 90) u93 93),Z359,Z359⟩,⟨(R Z1407 u92 92),(R Z6924 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2512 113),Z7640,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3724⟩,⟨⟨(R Z591 u16 16),(R Z5488 u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u64 Z1634 64),Z7119,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2720 113),Z4310⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z5646 u26 26) u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2006,(R Z7321 u16 16),Z2006,Z2006⟩,(R u64 Z3065 64),(R (R (R Z4800 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨Z173,(R Z5083 u78 78),Z173,Z173⟩,⟨Z1152,Z6781,Z1152,Z1152⟩,⟨(R u107 Z2274 107),(R Z7502 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3517⟩,⟨⟨Z386,(R (R (R Z5314 u26 26) u86 86) u90 90),Z386,Z386⟩,⟨(R Z1437 u26 26),(R Z6955 u118 118),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u49 Z2531 49),(R Z7682 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7180 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2818 120),(R (R Z4378 u87 87) u93 93)⟩,⟨⟨Z993,Z5778,Z993,Z993⟩,⟨(R u102 Z2077 102),(R Z7340 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u109 Z3145 109),(R (R Z4835 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4953 u26 26) u86 86) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z6356,Z1027,Z1027⟩,⟨Z2175,(R Z7385 u16 16),Z2175,Z2175⟩,(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1202,(R Z6842 u92 92),Z1202,Z1202⟩,⟨(R u45 Z2333 45),Z7567,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3598⟩,⟨⟨Z459,(R (R Z5424 u86 86) u87 87),Z459,Z459⟩,⟨Z1575,(R Z7005 u118 118),Z1575,Z1575⟩,⟨(R u113 Z2617 113),(R Z7778 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩,⟨⟨Z776,(R (R Z5589 u26 26) u90 90),Z776,Z776⟩,⟨Z1838,Z7265,Z1838,Z1838⟩,(R (R Z2968 u26 26) u62 62),Z4510⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4982 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z6586 u118 118),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u43 Z2225 43),(R Z7424 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3392⟩,⟨⟨Z328,(R (R (R Z5209 u26 26) u86 86) u90 90),Z328,Z328⟩,⟨(R (R Z1301 u90 90) u93 93),Z6889,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R (R Z2485 u110 110) u128 128),Z7598,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3665⟩,⟨⟨(R u107 Z547 107),(R Z5448 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1592,(R Z7065 u16 16),Z1592,Z1592⟩,(R u120 Z2671 120),(R Z4172 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5614 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7307 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u107 Z3028 107),(R Z4765 u78 78)⟩⟩,⟨⟨⟨Z141,Z5050,Z141,Z141⟩,⟨Z1108,Z6758,Z1108,Z1108⟩,⟨(R u43 Z2246 43),Z7455,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3463⟩,⟨⟨Z366,(R (R Z5241 u26 26) u90 90),Z366,Z366⟩,⟨(R Z1411 u92 92),(R Z6929 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2517 113),(R Z7647 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨Z606,(R Z5496 u86 86),Z606,Z606⟩,⟨(R Z1646 u16 16),Z7137,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z4324 u86 86)⟩,⟨⟨Z959,Z5701,Z959,Z959⟩,⟨Z2022,(R Z7325 u16 16),Z2022,Z2022⟩,Z3092,(R Z4806 u86 86)⟩⟩,⟨⟨⟨Z184,(R (R Z5090 u78 78) u86 86),Z184,Z184⟩,⟨Z1157,Z6798,Z1157,Z1157⟩,⟨(R u107 Z2278 107),(R Z7508 u118 118),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3538⟩,⟨⟨Z390,(R Z5331 u87 87),Z390,Z390⟩,⟨Z1477,Z6962,Z1477,Z1477⟩,⟨(R u113 Z2556 113),Z7702,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3818⟩,⟨⟨(R Z693 u16 16),(R (R Z5536 u87 87) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1754 u38 38),(R Z7185 u16 16),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u120 Z2872 120),(R Z4410 u87 87)⟩,⟨⟨Z999,Z5856,Z999,Z999⟩,⟨Z2084,(R Z7348 u16 16),Z2084,Z2084⟩,(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R Z4858 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4902,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z6160,Z1004,Z1004⟩,⟨(R u102 Z2090 102),(R (R Z7357 u16 16) u92 92),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z3237⟩,⟨⟨Z190,(R (R Z5101 u78 78) u86 86),Z190,Z190⟩,⟨Z1162,Z6818,Z1162,Z1162⟩,⟨(R u45 Z2309 45),(R Z7523 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3561⟩,⟨⟨Z395,(R (R Z5346 u26 26) u90 90),Z395,Z395⟩,⟨Z1491,Z6973,Z1491,Z1491⟩,⟨(R u49 Z2579 49),(R Z7727 u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3843⟩,⟨⟨Z724,(R Z5550 u87 87),Z724,Z724⟩,⟨Z1771,Z7207,Z1771,Z1771⟩,(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R (R Z4428 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4960 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u92 92),Z6452,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2201,Z7402,Z2201,Z2201⟩,Z3324⟩,⟨⟨Z261,(R (R (R Z5124 u26 26) u78 78) u90 90),Z261,Z261⟩,⟨Z1213,Z6853,Z1213,Z1213⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7575,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3632⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z5432 u26 26) u86 86) u90 90) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1580,(R Z7031 u118 118),Z1580,Z1580⟩,⟨(R Z2650 u56 56),(R Z7792 u118 118),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z812,(R (R Z5597 u26 26) u90 90),Z812,Z812⟩,⟨Z1859,(R Z7295 u16 16),Z1859,Z1859⟩,(R u126 Z2978 126),(R Z4733 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4990 u26 26) u90 90),Z88,Z88⟩,⟨Z1097,(R Z6715 u16 16),Z1097,Z1097⟩,⟨(R u107 Z2230 107),Z7431,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3432⟩,⟨⟨(R Z349 u87 87),(R Z5221 u86 86),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1361,Z6905,Z1361,Z1361⟩,⟨(R u49 Z2496 49),Z7607,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3707⟩,⟨⟨(R u107 Z557 107),(R (R Z5458 u86 86) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1619 u87 87) u93 93),Z7086,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,Z2681,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5633 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R Z7313 u16 16),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,(R u107 Z3041 107),Z4774⟩⟩,⟨⟨⟨Z162,(R Z5066 u78 78),Z162,Z162⟩,⟨Z1113,(R (R Z6769 u16 16) u92 92),Z1113,Z1113⟩,⟨(R u43 Z2251 43),(R Z7464 u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3493⟩,⟨⟨(R Z378 u16 16),Z5252,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1422,Z6937,Z1422,Z1422⟩,⟨(R u49 Z2524 49),Z7655,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3764⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z5510 u26 26) u87 87) u90 90) u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7148 u118 118),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R (R (R Z2760 u38 38) u56 56) u62 62),(R Z4350 u86 86)⟩,⟨⟨(R Z985 u87 87),(R Z5724 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2049,(R Z7330 u16 16),Z2049,Z2049⟩,(R (R Z3103 u92 92) u128 128),(R Z4816 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4914 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R Z6244 u16 16),Z1009,Z1009⟩,⟨(R u120 Z2095 120),(R (R Z7366 u16 16) u118 118),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z200 1),(R (R Z5105 u78 78) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1166,Z6823,Z1166,Z1166⟩,⟨(R u109 Z2320 109),Z7531,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3583⟩,⟨⟨Z405,(R Z5352 u93 93),Z405,Z405⟩,⟨Z1527,(R Z6988 u118 118),Z1527,Z1527⟩,⟨(R u113 Z2603 113),(R Z7738 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3861⟩,⟨⟨(R Z749 u16 16),(R Z5574 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,Z7230,Z1781,Z1781⟩,(R u49 Z2902 49),(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4966 u26 26) u87 87) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,Z6460,Z1044,Z1044⟩,⟨Z2205,Z7411,Z2205,Z2205⟩,Z3351⟩,⟨⟨Z300,(R Z5154 u78 78),Z300,Z300⟩,⟨(R u120 Z1245 120),Z6863,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7583,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3639⟩,⟨⟨Z512,(R (R (R Z5437 u26 26) u86 86) u90 90),Z512,Z512⟩,⟨Z1585,(R Z7056 u16 16),Z1585,Z1585⟩,(R Z2654 u56 56),Z4118⟩,⟨⟨Z822,(R (R (R Z5602 u26 26) u90 90) u93 93),Z822,Z822⟩,⟨Z1882,(R Z7299 u16 16),Z1882,Z1882⟩,(R u126 Z2989 126),Z4748⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5009 u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,(R Z6732 u16 16),Z1101,Z1101⟩,⟨(R u107 Z2238 107),(R Z7444 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3451⟩,⟨⟨Z353,(R Z5225 u87 87),Z353,Z353⟩,⟨Z1383,(R Z6920 u16 16),Z1383,Z1383⟩,⟨(R u113 Z2508 113),(R Z7633 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩,⟨⟨(R Z587 u16 16),(R Z5475 u86 86),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1625,Z7110,Z1625,Z1625⟩,(R u49 Z2700 49),Z4250⟩,⟨⟨(R Z907 u26 26),(R (R Z5640 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1996,(R Z7317 u16 16),Z1996,Z1996⟩,Z3047,Z4796⟩⟩,⟨⟨⟨Z166,(R (R Z5074 u78 78) u87 87),Z166,Z166⟩,⟨Z1149,(R Z6774 u16 16),Z1149,Z1149⟩,⟨(R u107 Z2271 107),(R Z7491 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3500⟩,⟨⟨Z383,Z5300,Z383,Z383⟩,⟨Z1433,Z6943,Z1433,Z1433⟩,⟨(R u49 Z2528 49),(R Z7663 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7177 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2810 u56 56),(R (R (R Z4370 u26 26) u87 87) u90 90)⟩,⟨⟨Z990,Z5758,Z990,Z990⟩,⟨Z2067,(R Z7337 u16 16),Z2067,Z2067⟩,(R u126 (R u109 Z3137 109) 126),(R (R Z4831 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4934,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1021,Z6316,Z1021,Z1021⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7379 u16 16) u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u65 Z225 65),(R (R Z5114 u78 78) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1172,Z6831,Z1172,Z1172⟩,⟨(R u109 Z2327 109),(R Z7535 u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3593⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5418 u26 26) u86 86) u87 87) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1572,Z7001,Z1572,Z1572⟩,⟨(R u113 Z2613 113),(R (R Z7763 u92 92) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3880⟩,⟨⟨Z773,(R Z5585 u87 87),Z773,Z773⟩,⟨(R u107 Z1827 107),(R Z7249 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2937 113),(R (R Z4460 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4979 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1065,(R Z6518 u118 118),Z1065,Z1065⟩,⟨(R u43 Z2218 43),Z7415,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3373⟩,⟨⟨Z320,(R Z5191 u78 78),Z320,Z320⟩,⟨Z1254,Z6872,Z1254,Z1254⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z7592 u92 92),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3654⟩,⟨⟨(R u43 Z531 43),(R (R Z5443 u86 86) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1589,(R Z7062 u16 16),Z1589,Z1589⟩,(R u120 Z2665 120),(R (R Z4134 u78 78) u87 87)⟩,⟨⟨(R Z827 u78 78),(R (R Z5608 u26 26) u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1889,(R (R Z7303 u16 16) u118 118),Z1889,Z1889⟩,(R u43 Z3009 43),(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5036,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,Z6749,Z1105,Z1105⟩,⟨Z2242,(R Z7450 u92 92),Z2242,Z2242⟩,Z3458⟩,⟨⟨Z360,(R (R Z5237 u26 26) u90 90),Z360,Z360⟩,⟨(R Z1408 u92 92),(R Z6925 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2513 113),(R Z7643 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩,⟨⟨Z593,(R Z5491 u86 86),Z593,Z593⟩,⟨Z1636,(R Z7128 u92 92),Z1636,Z1636⟩,(R u113 Z2725 113),(R (R (R Z4318 u26 26) u86 86) u90 90)⟩,⟨⟨(R Z932 u86 86),(R (R Z5651 u26 26) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2018,(R (R Z7322 u16 16) u92 92),Z2018,Z2018⟩,Z3067,(R Z4801 u86 86)⟩⟩,⟨⟨⟨Z175,(R Z5085 u78 78),Z175,Z175⟩,⟨Z1154,Z6784,Z1154,Z1154⟩,⟨(R u107 Z2275 107),Z7503,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3519⟩,⟨⟨Z387,(R (R (R Z5327 u26 26) u87 87) u90 90),Z387,Z387⟩,⟨Z1438,Z6959,Z1438,Z1438⟩,⟨(R u113 Z2550 113),(R Z7683 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3800⟩,⟨⟨(R u109 Z659 109),(R (R Z5521 u87 87) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7181 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2819 120),(R (R Z4380 u87 87) u93 93)⟩,⟨⟨Z994,Z5780,Z994,Z994⟩,⟨(R u120 (R u102 Z2078 102) 120),(R Z7341 u16 16),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,(R u126 Z3191 126),(R (R Z4837 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4954 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1028,Z6372,Z1028,Z1028⟩,⟨Z2176,(R (R Z7388 u16 16) u118 118),Z2176,Z2176⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1204,Z6848,Z1204,Z1204⟩,⟨(R u45 Z2336 45),(R Z7568 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩,⟨⟨Z472,(R (R Z5425 u86 86) u87 87),Z472,Z472⟩,⟨Z1576,Z7006,Z1576,Z1576⟩,⟨Z2626,(R Z7783 u118 118),Z2626,Z2626⟩,Z3885⟩,⟨⟨Z808,(R (R Z5591 u26 26) u90 90),Z808,Z808⟩,⟨Z1849,Z7267,Z1849,Z1849⟩,(R Z2970 u26 26),(R Z4550 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4984 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z6588 u118 118),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u107 Z2226 107),Z7425,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3393⟩,⟨⟨Z331,(R Z5210 u86 86),Z331,Z331⟩,⟨(R (R Z1302 u90 90) u93 93),Z6892,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R Z2486 u128 128),Z7599,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3680⟩,⟨⟨(R u107 Z548 107),(R Z5449 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1604,Z7070,Z1604,Z1604⟩,(R u120 Z2672 120),(R Z4188 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5616 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7308 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u107 Z3031 107),(R Z4767 u78 78)⟩⟩,⟨⟨⟨Z158,Z5055,Z158,Z158⟩,⟨Z1109,(R Z6764 u16 16),Z1109,Z1109⟩,⟨(R u43 Z2247 43),Z7456,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3464⟩,⟨⟨Z369,(R (R Z5242 u26 26) u90 90),Z369,Z369⟩,⟨Z1418,Z6932,Z1418,Z1418⟩,⟨(R u113 Z2518 113),(R (R Z7648 u92 92) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨Z609,(R Z5498 u86 86),Z609,Z609⟩,⟨Z1653,Z7139,Z1653,Z1653⟩,(R (R Z2756 u56 56) u62 62),(R Z4334 u86 86)⟩,⟨⟨Z960,(R Z5708 u93 93),Z960,Z960⟩,⟨Z2032,(R Z7326 u16 16),Z2032,Z2032⟩,(R Z3099 u128 128),(R Z4810 u86 86)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5091 u78 78) u86 86) u93 93),Z185,Z185⟩,⟨Z1158,Z6800,Z1158,Z1158⟩,⟨(R u45 Z2298 45),(R Z7512 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3540⟩,⟨⟨Z391,(R Z5339 u87 87),Z391,Z391⟩,⟨Z1487,Z6963,Z1487,Z1487⟩,⟨(R u113 Z2557 113),Z7705,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩,⟨⟨(R Z694 u16 16),(R (R Z5539 u87 87) u93 93),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1755,Z7190,Z1755,Z1755⟩,(R u120 Z2873 120),(R Z4418 u87 87)⟩,⟨⟨Z1000,Z5861,Z1000,Z1000⟩,⟨(R u120 Z2085 120),(R (R Z7349 u16 16) u118 118),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z4861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20974 ok20974)
