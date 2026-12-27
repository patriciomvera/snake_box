import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653533) (lf 1153011674492731412) (lf 57349)) (node (lf 8486322024707295297670) (lf 1135014320561684532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922748) (lf 138554572243056) (lf 140750441922748) (lf 140750441922748)) (node (lf 942147) (lf 1004393986301149204) (lf 942147) (lf 942147))) (node (node (lf 110511187370117) (lf 3522841) (lf 6567806593440074252326) (lf 110511187370117)) (node (lf 7449468943) (lf 6420241635954756255760) (lf 7449468943) (lf 7449468943)) (node (lf 1663051) (lf 1135006070465789992) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 950373882530496562) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 3359067) (lf 1153035865762168882) (lf 5435957261)) (node (lf 64324987412517) (lf 7527136356769936703512) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 7822284277342989189172) (lf 44535388905489) (lf 44535388905489)) (node (lf 110621361578709332567834670) (lf 7674512142180183867400) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671579283) (lf 10939990040) (lf 10671579283) (lf 10671579283)) (node (lf 1126004373065187498) (lf 11677925422) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1630359) (lf 122606687248422) (lf 1630359) (lf 1630359)) (node (lf 66528306044981) (lf 1098968476816801804) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 1597587) (lf 14093884496544365527102) (lf 8707745989688981749780) (lf 1597587)) (node (lf 96218878664843) (lf 1135019269370642508) (lf 96218878664843) (lf 96218878664843)) (node (lf 117111747289221) (lf 6715398556030482104350) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 1004396186398179364) (lf 1597603) (lf 1597603))) (node (node (lf 13624500363) (lf 3244331) (lf 1153025969352065062) (lf 13624500363)) (node (lf 1071961176664260774) (lf 864770301345923088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 954875276826345512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1071972722408276028) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013707411) (lf 3309929) (lf 8707746011679214305340) (lf 12013707411)) (node (lf 12148056213) (lf 98966650126366) (lf 12148056213) (lf 12148056213)) (node (lf 132505178595473) (lf 9371810780636921724982) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452463) (lf 8560054936911655288840) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579601) (lf 12885426211) (lf 2080579601) (lf 2080579601)) (node (lf 12953559213) (lf 112162400469046) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 950367282642059272) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 846774590507466764) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074183301) (lf 1157564759124345024) (lf 6567806592340562624548) (lf 11074183301)) (node (lf 59927477723179) (lf 7084234350616960499728) (lf 59927477723179) (lf 59927477723179)) (node (lf 8486430125394151096454) (lf 864777997927317534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 140752454975524) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723245044590043146) (lf 3424567) (lf 7231970447087142141994) (lf 81605370723245044590043146)) (node (lf 7583670313) (lf 9298239956233342550032) (lf 7583670313) (lf 7583670313)) (node (lf 61028331806791) (lf 819749698234925100) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016382146554406048989228) (lf 140751649931332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283269) (lf 3342709) (lf 9003056047545201262654) (lf 117110136283269)) (node (lf 12282388631) (lf 12885426216) (lf 12282388631) (lf 12282388631)) (node (lf 1744981) (lf 927847084408291392) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 8560172030501967134728) (lf 7584194665) (lf 7584194665))) (node (node (lf 1351843) (lf 1597536) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 139650862661696) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056403) (lf 116011093688332) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583256) (lf 1062957271447273484) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 8707709969688055742500) (lf 11208417415)) (node (lf 103365704237220) (lf 138548129792016) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912455614601) (lf 918828887084204072) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 140751649685542) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 3424585) (lf 8707908131370195288106) (lf 6420178585566483398790)) (node (lf 11289920813158069854242) (lf 10201530392) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 8781650092566125297806) (lf 7084369475098456277038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 1099009165123027054) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546515) (lf 3359103) (lf 1153051260938453072) (lf 10671546515)) (node (lf 12886392984) (lf 113261241024556) (lf 12886392984) (lf 12886392984)) (node (lf 974937) (lf 1080976068271931468) (lf 974937) (lf 974937)) (node (lf 1153054011731837136) (lf 765693303332175884) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1026919682161262724) (lf 1135014319085289502) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819226783) (lf 116562057658446) (lf 12819226783) (lf 12819226783)) (node (lf 138553297895628) (lf 1004393985898496014) (lf 138553297895628) (lf 138553297895628)) (node (lf 2056427) (lf 8707709957593427836942) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 8707628896098669903892) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 1135007172595253302) (lf 2751782921) (lf 2751782921)) (node (lf 1663171) (lf 139654889193596) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 950363984912433172) (lf 1990885) (lf 1990885))) (node (node (lf 900799099506311300) (lf 3195173) (lf 9002776811174164250662) (lf 900799099506311300)) (node (lf 61026049777679) (lf 8855211853688846254096) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1080963973643681832) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1071972721737187378) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 663569) (lf 3440993) (lf 1153049059901898802) (lf 663569)) (node (lf 64325524299797) (lf 8855355973274968883224) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192777) (lf 900818889574252596) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 6936714436824497684488) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269899) (lf 13087522846) (lf 1269899) (lf 1269899)) (node (lf 1126004372394033306) (lf 105565196386356) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8120901717) (lf 950337595827666952) (lf 8120901717) (lf 8120901717)) (node (lf 112434676543674628493180980) (lf 1044926379994693644) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1409359877) (lf 141304358887615) (lf 8707908119275567382548) (lf 1409359877)) (node (lf 11745452171) (lf 1144030864524427348) (lf 11745452171) (lf 11745452171)) (node (lf 7822338331541218279556) (lf 783713204634501150) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 950363985986175012) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797105876965343236) (lf 3178801) (lf 8560226090190170095654) (lf 9887797105876965343236)) (node (lf 3154485289) (lf 8855337954478412857360) (lf 3154485289) (lf 3154485289)) (node (lf 130305886871749) (lf 1080977167783411752) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 140750105600060) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3309933) (lf 8707800054874742849596) (lf 1220629)) (node (lf 134702859460773) (lf 112160789856286) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178546321) (lf 9372080996614564446262) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017710) (lf 8707664918298619166728) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6509813777) (lf 13423108168) (lf 6509813777) (lf 6509813777)) (node (lf 16980091053) (lf 131953610063926) (lf 16980091053) (lf 16980091053)) (node (lf 1007691) (lf 1062965519663857672) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 1071954575231434764) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1105927) (lf 141304157569216) (lf 8560054952304818077732) (lf 1105927)) (node (lf 7315234853) (lf 94567664025616) (lf 7315234853) (lf 7315234853)) (node (lf 44535120453641) (lf 8855337962174994251806) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 950362886608748582) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3244349) (lf 8781496949281563050026) (lf 87420906365063)) (node (lf 4362412049) (lf 10200875032) (lf 4362412049) (lf 4362412049)) (node (lf 100948774286038799349235726) (lf 7822338316140471222316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 1098994321514725456) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 1153035866970128452) (lf 7822230218758660702340)) (node (lf 12282290327) (lf 14227767336) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400632852) (lf 1080969471202164800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 8707800026287440527368) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351717) (lf 1597560) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 13422559304) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 116011630624780) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 1062963868517138444) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40134925950981) (lf 3195149) (lf 1153025969217847332) (lf 40134925950981)) (node (lf 1062952877763674276) (lf 7526983229984559317008) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 864786790262095912) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1004406082405629994) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581174406) (lf 3359055) (lf 1153051258388316202) (lf 7600842271574581174406)) (node (lf 100617462112403) (lf 6420178589958019465240) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523156041) (lf 864786794020339758) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167116) (lf 140753864745076) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282159239) (lf 3473791) (lf 9003074085033454960744) (lf 12282159239)) (node (lf 12819341467) (lf 11543707692) (lf 12819341467) (lf 12819341467)) (node (lf 1777875) (lf 1080977167783559246) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 1062930883167813644) (lf 7852679219) (lf 7852679219))) (node (node (lf 88858040197222780681601030) (lf 13087014952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551833775) (lf 138552290541646) (lf 140200551833775) (lf 140200551833775)) (node (lf 1040479) (lf 1004406080526581774) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675347516) (lf 1153025967741452302) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335429) (lf 9445872513900345000124) (lf 8707664924895688933396) (lf 1335429)) (node (lf 7046766629) (lf 1080969474624847936) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 900806791724859422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1062965520469164052) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3326245) (lf 8781451911086266007590) (lf 1138699)) (node (lf 105015105904783) (lf 9297942718657935556624) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 105559559241768) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 950363987596787772) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114358941237384) (lf 3162467) (lf 1153055656971763762) (lf 114358941237384)) (node (lf 12148170901) (lf 954846691940007960) (lf 12148170901) (lf 12148170901)) (node (lf 101553901283135817486237712) (lf 8855392017465150701620) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058063) (lf 1153011673687425032) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4228112399) (lf 11544059948) (lf 4228112399) (lf 4228112399)) (node (lf 68723839311917) (lf 116560312827956) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510288921) (lf 1004392885984198664) (lf 6510288921) (lf 6510288921)) (node (lf 134706483601589) (lf 846770192460890124) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 9445881521099197104318) (lf 1153052356423565332) (lf 2483134469)) (node (lf 3020251173) (lf 1135039055815114787) (lf 3020251173) (lf 3020251173)) (node (lf 1630279) (lf 9297969747952281223198) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1044951123033391140) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270329483268) (lf 3326257) (lf 9003074048749571244070) (lf 9887797121270329483268)) (node (lf 4362461225) (lf 927820694518611984) (lf 4362461225) (lf 4362461225)) (node (lf 130306960629957) (lf 8053850152) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1044951124778221630) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645083369476) (lf 3285391) (lf 1153049060572987452) (lf 10182981059645083369476)) (node (lf 34638307680295) (lf 131951999451166) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360086160) (lf 900825485033406528) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9372022478413690945710) (lf 7674692286165279014920) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6510092313) (lf 13825064995) (lf 6510092313) (lf 6510092313)) (node (lf 1135012671898681516) (lf 109964048269376) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1810643) (lf 140752454746120) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 1044938474622779404) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 6936777502612443775012) (lf 4765048839)) (node (lf 33538124849165) (lf 105562780467216) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874249) (lf 927828391100006430) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 950373881725190182) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124972175) (lf 3350935) (lf 8707718980185845383210) (lf 113810124972175)) (node (lf 11215908652483279650832) (lf 100065759117336) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 114912858300559) (lf 1080958476085887020) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 1071984268823871592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080579607) (lf 3539321) (lf 1153051260133146692) (lf 2080579607)) (node (lf 12953510069) (lf 16912449576) (lf 12953510069) (lf 12953510069)) (node (lf 134705007206549) (lf 7600977402648716738632) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074449) (lf 9003056017858387312648) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88255274414891845003001860) (lf 16913031292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691372703) (lf 139651399532616) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 130856044576780) (lf 6510321741) (lf 6510321741)) (node (lf 17114833147) (lf 1099005860212703244) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 9002947946860493013028) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 711647914015047696) (lf 4228243499) (lf 4228243499)) (node (lf 128107132035209) (lf 1080959575597105192) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1044951123436044330) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3293521) (lf 7674692309255023198258) (lf 1140973581)) (node (lf 16308953267) (lf 783709901133512728) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 954858786567913518) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 846751500762972168) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573011789929414664) (lf 9664225296) (lf 1153055660595642472) (lf 10330573011789929414664)) (node (lf 12684976283) (lf 100067235512366) (lf 12684976283) (lf 12684976283)) (node (lf 1777815) (lf 1080980466855444564) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 801730896981164044) (lf 16443662515) (lf 16443662515))) (node (node (lf 100617059360903) (lf 918841537910636588) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 14228062292) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1044951121556996110) (lf 1826975) (lf 1826975)) (node (lf 141304224768245) (lf 9003083042754686468110) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 8707709960891962720276) (lf 1597575)) (node (lf 10994736874783114616866) (lf 1144024269602144328) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 112713432342661) (lf 1080950779504033822) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 140752454844436) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3309863) (lf 1153024869840420902) (lf 2885804043)) (node (lf 131404458746023) (lf 7527136352371890192400) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132727140365) (lf 954873077803057192) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449976939) (lf 1044951124644003900) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3342691) (lf 9002866895261339729980) (lf 1204243)) (node (lf 134702322573461) (lf 1143997876692516888) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595533) (lf 9298239976024551850036) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191861423) (lf 1153012773199069192) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 999903581552459926) (lf 12080930868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1423205656265465900) (lf 138550545711156) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 14564368537) (lf 950357387037261832) (lf 14564368537) (lf 14564368537)) (node (lf 134705544077493) (lf 1062942977795899404) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630814725) (lf 141304359002305) (lf 7674593222366639472676) (lf 4630814725)) (node (lf 33538124898341) (lf 138551552344184) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512007) (lf 7600923336363444011038) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 1071972720797663268) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863553039) (lf 3277107) (lf 7674647268860702900266) (lf 43433863553039)) (node (lf 7583834159) (lf 9371873810140984098832) (lf 7583834159) (lf 7583834159)) (node (lf 1062970472298815690) (lf 7379508371979579588652) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129722466349) (lf 1044951125180874820) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283283) (lf 3178869) (lf 1153052359107919932) (lf 117110136283283)) (node (lf 11437512780695877238806) (lf 11543085096) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1745107) (lf 8855355995265201438784) (lf 1745107) (lf 1745107)) (node (lf 7584211053) (lf 1153024867827154952) (lf 7584211053) (lf 7584211053))) (node (node (lf 303139) (lf 14228676692) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 12885688384) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 116009617113100) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 140750105313292) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1153019372147982372) (lf 13355786375)) (node (lf 103915460059301) (lf 116557896908816) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485861384) (lf 1080950779504492574) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 1071972720931880998) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3227973) (lf 8707746001783609655338) (lf 96217938911367)) (node (lf 11216124835161132302352) (lf 113259898847256) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 131405532717255) (lf 9372026947921477763116) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 140753059438696) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893331) (lf 3391869) (lf 8781695128555888640080) (lf 10268893331)) (node (lf 105565331554456) (lf 100067101294636) (lf 105565331554456) (lf 105565331554456)) (node (lf 9003002018649834406036) (lf 8855365006862502707272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347153) (lf 801718802353078284) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 125905692565637) (lf 918841536971112478) (lf 125905692565637) (lf 125905692565637)) (node (lf 140200686117023) (lf 131955086458956) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369933) (lf 950340894765252622) (lf 8389369933) (lf 8389369933)) (node (lf 17114816755) (lf 140753461166092) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 110510650499207) (lf 3227925) (lf 9003074047650059616292) (lf 110510650499207)) (node (lf 3154436111) (lf 79171279978512) (lf 3154436111) (lf 3154436111)) (node (lf 8560226109437932765320) (lf 900818886352863272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 140751649718314) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5435957263) (lf 3359063) (lf 1153025970157371442) (lf 5435957263)) (node (lf 33538661834789) (lf 783709906099617816) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412305) (lf 1135002771931267118) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574767) (lf 1071931485486940168) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119307280490633) (lf 878307490117713936) (lf 119307280490633) (lf 119307280490633)) (node (lf 16845889707) (lf 113261375242286) (lf 16845889707) (lf 16845889707)) (node (lf 1827015) (lf 1144046255204073568) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 936838887815544844) (lf 2007157) (lf 2007157))) (node (node (lf 819750800901554310) (lf 1135002771931029550) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 532541) (lf 983136) (lf 532541) (lf 532541)) (node (lf 942181) (lf 1071979316391034894) (lf 942181) (lf 942181)) (node (lf 139105067180221) (lf 7231862348601457147924) (lf 139105067180221) (lf 139105067180221)))))) (node (node (node (node (node (lf 90117) (lf 141304224653501) (lf 8707610881700160389140) (lf 90117)) (node (lf 2751782949) (lf 900827140072210486) (lf 2751782949) (lf 2751782949)) (node (lf 565315) (lf 139654083887216) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 950352989795991572) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3359007) (lf 6936741474914936373286) (lf 110511187435657)) (node (lf 34637770743847) (lf 7527046280379342618640) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 918834384642424872) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 1044951123972915250) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957261) (lf 3318163) (lf 8707908135768241799218) (lf 5435957261)) (node (lf 64324987412501) (lf 7600923333064909127704) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192781) (lf 864790092555223092) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 8707529810309797806088) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671579275) (lf 13087473688) (lf 10671579275) (lf 10671579275)) (node (lf 1126004373065187482) (lf 138550143057966) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2023575) (lf 116009886015530) (lf 2023575) (lf 2023575)) (node (lf 66528305913909) (lf 140748494503948) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 7158066364012550996100) (lf 14093884494345342271550) (lf 8560226080294565445652) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1144026468625399884) (lf 129204361732267) (lf 129204361732267)) (node (lf 125907840311429) (lf 7084333437505344225310) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 950357388916310052) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 909820593553129611) (lf 3260715) (lf 8560172046994641551398) (lf 909820593553129611)) (node (lf 1071952929991475342) (lf 9371810759746200797200) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 112156629106728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1098994320172548156) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 3342697) (lf 8781532987974186729532) (lf 12013723795)) (node (lf 16443154597) (lf 100066161770526) (lf 16443154597) (lf 16443154597)) (node (lf 132505178579145) (lf 7527172402059630149686) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407143362735) (lf 8707628889501600137224) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 4362330137) (lf 12886237248) (lf 4362330137) (lf 4362330137)) (node (lf 16980123837) (lf 113261912113206) (lf 16980123837) (lf 16980123837)) (node (lf 1007709) (lf 950373879711924232) (lf 1007709) (lf 1007709)) (node (lf 9298262528114529304756) (lf 936846584397053964) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221666949) (lf 141304291885248) (lf 6936741473815424745508) (lf 13221666949)) (node (lf 59926403964941) (lf 8855121781696298680336) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 9371810767442782191646) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 950352991003951142) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 3506487) (lf 7674692304856976687146) (lf 87420906365067)) (node (lf 4362444817) (lf 9372026932528314974224) (lf 4362444817) (lf 4362444817)) (node (lf 61028331806735) (lf 7527172396562072010796) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630434348) (lf 140752455237700) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 810731505810817156) (lf 3252619) (lf 1153049060707205182) (lf 810731505810817156)) (node (lf 16577388723) (lf 13422362664) (lf 16577388723) (lf 16577388723)) (node (lf 64327135043605) (lf 954868680561950784) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 8707745983091911983112) (lf 7584194641) (lf 7584194641))) (node (node (lf 1368227) (lf 16107462768) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 112163608428616) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728667) (lf 122608163454988) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 1098986069003108364) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13356032135) (lf 3293449) (lf 8781496945983028166692) (lf 13356032135)) (node (lf 1062952877763674276) (lf 139647641436176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013061) (lf 94566053412904) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 140752454991910) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600770206283894702214) (lf 3457353) (lf 9003056036550084984874) (lf 7600770206283894702214)) (node (lf 92487031301390908245950482) (lf 138548666662936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125265038) (lf 819750796135940142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590573) (lf 140753461993582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282159251) (lf 3383707) (lf 1153052360450097232) (lf 12282159251)) (node (lf 12886376600) (lf 116559775957036) (lf 12886376600) (lf 12886376600)) (node (lf 974919) (lf 112158239883340) (lf 974919) (lf 974919)) (node (lf 1153054011731804368) (lf 846758097832804364) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 8412526040113556504708) (lf 107214061027368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 13825212494) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 950352989393338382) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 1153024868229808142) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1106053) (lf 139104127525053) (lf 1153014973027663892) (lf 1106053)) (node (lf 7046766631) (lf 1144021519950659638) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 783713199668396062) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 950367283447365652) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 3227941) (lf 1153014974235623462) (lf 900803497552822404)) (node (lf 105015105904807) (lf 783705506442493968) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772278987) (lf 1144014369366392872) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461640) (lf 1098994319501459506) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114908697059465) (lf 3473761) (lf 9003074055346641010738) (lf 114908697059465)) (node (lf 64324987297813) (lf 918817894920978456) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 9298059832039456702516) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090831) (lf 7674584199774221926408) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302559) (lf 1335336) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 109963242962996) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 1004380791356112904) (lf 5973385241) (lf 5973385241)) (node (lf 112434676557187076642734132) (lf 1062940778772611084) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 2483101701) (lf 140204310388927) (lf 1153049057888632852) (lf 2483101701)) (node (lf 15772016811) (lf 1144030866671910996) (lf 15772016811) (lf 15772016811)) (node (lf 8412634141899923931268) (lf 9297942726354516951070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1004407181514620964) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 3211569) (lf 1153035864956862502) (lf 81000834017446539126980612)) (node (lf 4362461229) (lf 7600977371862391160848) (lf 4362461229) (lf 4362461229)) (node (lf 121510062301381) (lf 1144027563506122792) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 140752455172156) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074117) (lf 3342701) (lf 1153035866433257532) (lf 46730922074117)) (node (lf 134702322458773) (lf 113260301500446) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080978823360118984) (lf 7527172407557188288576) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8855513644349823500462) (lf 1153019370268934152) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6510092319) (lf 13423370312) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472885) (lf 12214796342) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007643) (lf 1071972718918615048) (lf 1007643) (lf 1007643)) (node (lf 8121147447) (lf 140749434142732) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 8707628904894762926116) (lf 1006706695)) (node (lf 4094009357) (lf 95667175669776) (lf 4094009357) (lf 4094009357)) (node (lf 57729796874309) (lf 900806794946347038) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1004406082137194534) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3277117) (lf 9002857878166480322602) (lf 96216999387271)) (node (lf 7583834153) (lf 94568200896536) (lf 7583834153) (lf 7583834153)) (node (lf 100949364644900102929465358) (lf 918828888426643500) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 140751650029648) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087049461892) (lf 3449251) (lf 8707908145663846449220) (lf 954862087049461892)) (node (lf 16577388711) (lf 786472) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771141) (lf 105561170116672) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 8781587002582412951560) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29140078370853) (lf 16912449571) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 131954818023496) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 116012436029452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 140751447654412) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 40134926016521) (lf 3244301) (lf 1153029267752779812) (lf 40134926016521)) (node (lf 129754989961380) (lf 7600770206279531741200) (lf 129754989961380) (lf 129754989961380)) (node (lf 119310502109321) (lf 918829986595848232) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 950363986388828202) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574514024582) (lf 3440975) (lf 1153052357899960362) (lf 7600842271574514024582)) (node (lf 12148170899) (lf 7600770210677578252312) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 9371810776238875213870) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 639585914816921608) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3506559) (lf 1153051262549065832) (lf 1253401)) (node (lf 12685041835) (lf 138550008840236) (lf 12685041835) (lf 12685041835)) (node (lf 1827033) (lf 1144027563506270286) (lf 1827033) (lf 1827033)) (node (lf 7986896947) (lf 140747420631052) (lf 7986896947) (lf 7986896947))) (node (node (lf 88859811120685952419553314) (lf 131954482479144) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551833759) (lf 139651802185806) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 950363984509779982) (lf 778271) (lf 778271)) (node (lf 14020088513050675216444) (lf 1153029266276384782) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1597573) (lf 9445872513899808129212) (lf 9002812830075578630164) (lf 1597573)) (node (lf 7046766601) (lf 1135014321366990912) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115943859833552900) (lf 918821190502776862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1071972719723921428) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3162407) (lf 1153019372282200102) (lf 1006739467)) (node (lf 131404458746027) (lf 7084360451406527102992) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388921869) (lf 1080969471201902632) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957033582792) (lf 950367286131720252) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13959831694) (lf 3195235) (lf 7231979464182001549372) (lf 13959831694)) (node (lf 16443154611) (lf 1080947480969609240) (lf 16443154611) (lf 16443154611)) (node (lf 101553901350691461298454544) (lf 98964100350004) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192058031) (lf 7674593206973476683784) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86441664369572064459407374) (lf 13087637548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570810925) (lf 12080382004) (lf 68723570810925) (lf 68723570810925)) (node (lf 8120901705) (lf 950350789967396872) (lf 8120901705) (lf 8120901705)) (node (lf 139104664461525) (lf 855777391849848844) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630618117) (lf 9445881518900173848766) (lf 1153055654958497812) (lf 4630618117)) (node (lf 4094009387) (lf 1135039055815114819) (lf 4094009387) (lf 4094009387)) (node (lf 5302198343) (lf 7084369466302363254814) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 1044957720103157796) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3162419) (lf 1153051258119880742) (lf 1171471)) (node (lf 3154452497) (lf 8855364976076177129488) (lf 3154452497) (lf 3154452497)) (node (lf 8707854109071898132676) (lf 131949449314344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1071979319612260414) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720644) (lf 3342703) (lf 8781713131959281877052) (lf 10182981059645284720644)) (node (lf 11437260579116744491030) (lf 10604183582) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1080978823225868432) (lf 8855337980866691924032) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1974385) (lf 8560136001704948105224) (lf 1974385) (lf 1974385))) (node (node (lf 6510092305) (lf 13825065027) (lf 6510092305) (lf 6510092305)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 116008409006092) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1062952873400696844) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3260675) (lf 7674647265562168016932) (lf 9597689991)) (node (lf 59927477723173) (lf 109960827043856) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877828) (lf 8855364983772758523934) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986815079) (lf 1044951123167608870) (lf 7986815079) (lf 7986815079))) (node (node (lf 113811198713999) (lf 3547567) (lf 1153025969620500522) (lf 113811198713999)) (node (lf 11216124835161132335144) (lf 105563317338136) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 131405666967751) (lf 94566053838892) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307900154029) (lf 1099005866588143720) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910023) (lf 3187075) (lf 1153052359644790852) (lf 1677910023)) (node (lf 12282405017) (lf 17046683688) (lf 12282405017) (lf 12282405017)) (node (lf 134704470204565) (lf 918844281589432392) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363537) (lf 1153049057083326472) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88255274414894044026257412) (lf 17046986878) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200686117047) (lf 113263388508236) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389402717) (lf 134154579509260) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 140753058463756) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79791760605869320014209030) (lf 3162383) (lf 1153035864822644772) (lf 79791760605869320014209030)) (node (lf 3154468879) (lf 9371657637358869921808) (lf 3154468879) (lf 3154468879)) (node (lf 128107668906121) (lf 95665565057064) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500754985) (lf 1062965521945559082) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140973577) (lf 3375445) (lf 8707709977384637136946) (lf 1140973577)) (node (lf 16308920467) (lf 83569326489624) (lf 16308920467) (lf 16308920467)) (node (lf 62127843434569) (lf 9298113871936450363438) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 936823494652559368) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893333) (lf 13087408144) (lf 1153052362329145452) (lf 10268893333)) (node (lf 16845873323) (lf 105564793733166) (lf 16845873323) (lf 16845873323)) (node (lf 1728711) (lf 9298239993616737894484) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 846766893925957644) (lf 16577880243) (lf 16577880243))) (node (node (lf 127005875364007) (lf 1144008874291871788) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592317) (lf 138552693194836) (lf 4362592317) (lf 4362592317)) (node (lf 12986944728738600517712) (lf 1044957718626762766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224768237) (lf 1153055654555844622) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1204363) (lf 69826975227967) (lf 9002857866071852417044) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 927853686511222860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377215173) (lf 86869471985694) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 950350791846445092) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3326247) (lf 8707718977986822127654) (lf 11476787339)) (node (lf 131403384938639) (lf 7600923328666862616592) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 109957605818408) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 1044957721713770556) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3178857) (lf 1153025970828460092) (lf 3422724115)) (node (lf 12685058213) (lf 10603528222) (lf 12685058213) (lf 12685058213)) (node (lf 114912858316945) (lf 1135006070466347060) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485263) (lf 6936741458422261956616) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 999903581552459918) (lf 13087703092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1423205656064065580) (lf 139650057355316) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 14564270233) (lf 950362884595482632) (lf 14564270233) (lf 14564270233)) (node (lf 1135041812513980628) (lf 1071950177184858124) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10000343173) (lf 141304358904001) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 24741897609229) (lf 1144052856904466556) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503843527) (lf 7822284265248361283614) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 1071979317867429924) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863667727) (lf 3309875) (lf 8560090984400371990570) (lf 43433863667727)) (node (lf 7583686673) (lf 1080943082923098128) (lf 7583686673) (lf 7583686673)) (node (lf 1062970472097464516) (lf 7527082324569524437036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792429613) (lf 1062965523690389572) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190661) (lf 3228021) (lf 1153055657642852412) (lf 99516071190661)) (node (lf 11437512784544503480342) (lf 11677319208) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728707) (lf 7822347334334842257472) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 7674701293364533772296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 319523) (lf 786467) (lf 319523) (lf 319523)) (node (lf 35738356146207) (lf 131954281152576) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 116009885581324) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365750) (lf 1062953972912341004) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 7231970443788607258660) (lf 10134610055)) (node (lf 130303739125925) (lf 9664462864) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 86869472444446) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1071979318001647654) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124955783) (lf 3260741) (lf 1153029268155433002) (lf 113810124955783)) (node (lf 11216124835160998084624) (lf 116558433779736) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 131405532717199) (lf 1144008871808794668) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091597) (lf 1099008065611399276) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671562903) (lf 3416479) (lf 9003056057440805912656) (lf 10671562903)) (node (lf 12886393012) (lf 105564659515436) (lf 12886393012) (lf 12886393012)) (node (lf 9002984002601856041108) (lf 1080973869248675912) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314385) (lf 1098956382188716044) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 810742502000967812) (lf 107212987695134) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292335) (lf 13691191372) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 950349690858405902) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 140753863868428) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 110511187370119) (lf 3277077) (lf 1153051257985663012) (lf 110511187370119)) (node (lf 7449468967) (lf 1080943082922639376) (lf 7449468967) (lf 7449468967)) (node (lf 8560262138234951729288) (lf 954862082686615592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 950362887414054962) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140957193) (lf 3408215) (lf 8707746006181656166450) (lf 1140957193)) (node (lf 33538661834773) (lf 819738703118647320) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434513) (lf 1144009971320225838) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856700463) (lf 140746615259144) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14563877013) (lf 918841536031588368) (lf 14563877013) (lf 14563877013)) (node (lf 12013887643) (lf 116559910174766) (lf 12013887643) (lf 12013887643)) (node (lf 2023647) (lf 138546787582048) (lf 2023647) (lf 2023647)) (node (lf 66528306159701) (lf 1044925280483049484) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1035927981531652258) (lf 1144021519413788718) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575613) (lf 16912449632) (lf 12953575613) (lf 12953575613)) (node (lf 876647) (lf 1098994317085540366) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 7674584206371291693076) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 90119) (lf 141304224522429) (lf 6936741465019331723284) (lf 90119)) (node (lf 22542605918217) (lf 954870335600754742) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 16912449656) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 950357387842568212) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 3293473) (lf 7010528451209908797478) (lf 684626317392527492)) (node (lf 25841409253391) (lf 7600833256674315042832) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 927841584031383592) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 1044957721042681906) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 139273) (lf 3375457) (lf 8781695112063214223410) (lf 139273)) (node (lf 33538661720085) (lf 8855301930079440338968) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750395921) (lf 9298023803242437673012) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567638062) (lf 1153002877594271752) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302683) (lf 107212584583192) (lf 1302683) (lf 1302683)) (node (lf 1126004373065121946) (lf 139649654702126) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 9076798002143725928598) (lf 116007603634184) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329169461) (lf 765703198936973324) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1089541) (lf 141304358985967) (lf 9002947938064399990804) (lf 1089541)) (node (lf 11611234443) (lf 116561319755860) (lf 11611234443) (lf 11611234443)) (node (lf 125908377182341) (lf 783713203023888414) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 950362886474530852) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3309867) (lf 8707745999584586399782) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 7527172381168909221904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082885) (lf 954876376337989672) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 140750105501756) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3178861) (lf 1153029269363392572) (lf 12013756563)) (node (lf 16443154581) (lf 105563719991326) (lf 16443154581) (lf 16443154581)) (node (lf 114912724066449) (lf 7600977392753112088630) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773255855) (lf 8781415865796572561416) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6509813785) (lf 12885450816) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 116560447045686) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 1044951121154342920) (lf 680011) (lf 680011)) (node (lf 1135041811574325428) (lf 1044932977064558604) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13221798021) (lf 1157564759124345024) (lf 7010528450110397169700) (lf 13221798021)) (node (lf 4094009381) (lf 86871082516496) (lf 4094009381) (lf 4094009381)) (node (lf 44535120453701) (lf 7600959365160463040542) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 1004396186532397094) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387275) (lf 3522871) (lf 8560136020396645777450) (lf 96216999387275)) (node (lf 7583834157) (lf 9372080975723843518480) (lf 7583834157) (lf 7583834157)) (node (lf 61028197523471) (lf 8855337969871575646252) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824868412175078228012) (lf 1044951125986181200) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 954846693886673028) (lf 3375481) (lf 1153051259730493502) (lf 954846693886673028)) (node (lf 12819292327) (lf 13690830888) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632900) (lf 954868682172563520) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 1153029265873731592) (lf 7584161873) (lf 7584161873))) (node (node (lf 1400995) (lf 16107724912) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 113263120072776) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 116011227922444) (lf 2056395) (lf 2056395)) (node (lf 1693419988264484952) (lf 140750642249740) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 7305658333200028598407) (lf 3326217) (lf 9002857874867945439268) (lf 7305658333200028598407)) (node (lf 129753983303844) (lf 711647908646338576) (lf 129753983303844) (lf 129753983303844)) (node (lf 128107132035269) (lf 810743593928343592) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 950357389318963242) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842263877932630150) (lf 3375437) (lf 1153049059365027882) (lf 7600842263877932630150)) (node (lf 11289920812058490978322) (lf 139648178307096) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8781650092016033906830) (lf 7600923345159537033262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 140753462091886) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546503) (lf 3408255) (lf 1153055658985029712) (lf 10671546503)) (node (lf 12819341491) (lf 11543511084) (lf 12819341491) (lf 12819341491)) (node (lf 974871) (lf 1135019264605683788) (lf 974871) (lf 974871)) (node (lf 1153054011597586640) (lf 882786895388639244) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1368103) (lf 105564055535656) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 131955220676686) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 950357387439915022) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 8560145012202737745934) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138821) (lf 9445872513900345131228) (lf 6936777493816350752788) (lf 1138821)) (node (lf 57727112241161) (lf 927847087293972544) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 819741997224230942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 950373880517230612) (lf 1876131) (lf 1876131))) (node (node (lf 900803498022609030) (lf 3260709) (lf 8560090982201348735014) (lf 900803498022609030)) (node (lf 96218744414351) (lf 8855220860888101011472) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197963) (lf 900825483422728232) (lf 13893197963) (lf 13893197963)) (node (lf 131957033582820) (lf 140751649783858) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731948680) (lf 3490145) (lf 1153051258925187122) (lf 9731948680)) (node (lf 12685058227) (lf 9298077831044803428376) (lf 12685058227) (lf 12685058227)) (node (lf 62127843385361) (lf 7822338320538517733428) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090799) (lf 8560027915313891016712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080563215) (lf 548904) (lf 2080563215) (lf 2080563215)) (node (lf 35738221977645) (lf 112162266251316) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510288969) (lf 950340894362599432) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 1098969576328445964) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 9445881521099734106334) (lf 9003074038853966594068) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 139651063988320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 7822230222052832739358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 950367284521107492) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270329483274) (lf 3244337) (lf 9003056034351061729318) (lf 9887797121270329483274)) (node (lf 3154485265) (lf 918813495263854608) (lf 3154485265) (lf 3154485265)) (node (lf 130306155323589) (lf 1080980466318344232) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 950367286265937982) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801155093) (lf 3162479) (lf 8707908141265799938108) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 941365585509941392) (lf 7600959383852160712768) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9372026984762365821102) (lf 7010609499510527197192) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 4362280977) (lf 13691543628) (lf 4362280977) (lf 4362280977)) (node (lf 139101174472877) (lf 138550679928886) (lf 139101174472877) (lf 139101174472877)) (node (lf 104576584825608356753915930) (lf 1098994316682887176) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800691) (lf 882808885621522444) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 9002776810074652622884) (lf 2617319431)) (node (lf 7315365933) (lf 98965710602256) (lf 7315365933) (lf 7315365933)) (node (lf 44535120437257) (lf 8855355976573503766558) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1004407181648838694) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 3309885) (lf 1153024870108856362) (lf 113809185431687)) (node (lf 7583637521) (lf 95667712540696) (lf 7583637521) (lf 7583637521)) (node (lf 100949364644900102929432590) (lf 8855355984270085161004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 140752455336016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087250813060) (lf 3473785) (lf 1153049061109858372) (lf 954862087250813060)) (node (lf 105015642742935) (lf 16107044904) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 9372026958916594040896) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 9002947931467330224136) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88253503491431971867082756) (lf 16912769148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 13422755912) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 127557509644300) (lf 1810525) (lf 1810525)) (node (lf 8523833459) (lf 1062977062656868364) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 40134926082057) (lf 3260685) (lf 8560226089090658467876) (lf 40134926082057)) (node (lf 1433647) (lf 711647912404434960) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 927837185984806952) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 950367284923760682) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3457359) (lf 1153055656434892842) (lf 1187857)) (node (lf 16308936883) (lf 8855148807692109463576) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434573) (lf 927837187193028654) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 747672307484426248) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910037) (lf 3539327) (lf 9003083092232709718120) (lf 1677910037)) (node (lf 12685041819) (lf 139649520484396) (lf 12685041819) (lf 12685041819)) (node (lf 1777863) (lf 116556286394452) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 747687700647411724) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811084653856798556166) (lf 138546787147816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551768223) (lf 14227865684) (lf 140200551768223) (lf 140200551768223)) (node (lf 1827023) (lf 1004407180038225934) (lf 1827023) (lf 1827023)) (node (lf 14020088513050138345532) (lf 1153035863346249742) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1138823) (lf 9335178535360133824700) (lf 1153019371074240532) (lf 1138823)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 927828389891735582) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1098994317488193556) (lf 1892515) (lf 1892515))) (node (node (lf 1812045835) (lf 3211559) (lf 7010609516003201613862) (lf 1812045835)) (node (lf 131403384971407) (lf 8855247882485865283600) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 105561169854504) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033566408) (lf 1004410481660166204) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 114358941237384) (lf 3228003) (lf 8560145037491505184828) (lf 114358941237384)) (node (lf 103915996995749) (lf 83570937561112) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553901350691461164236816) (lf 1135006070466150452) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203907735759) (lf 8560036922513145774088) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87421577519247) (lf 11678277678) (lf 87421577519247) (lf 87421577519247)) (node (lf 1423172670715232300) (lf 131953475846196) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 8120901657) (lf 1004393985495842824) (lf 8120901657) (lf 8120901657)) (node (lf 139104664461493) (lf 882798990016725004) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483200005) (lf 9408965512754617893054) (lf 6272640672762163413028) (lf 2483200005)) (node (lf 3020251149) (lf 1135039060579942512) (lf 3020251149) (lf 3020251149)) (node (lf 13893181639) (lf 7379562407478526738462) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 1062965521542905892) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603766799) (lf 3195187) (lf 9003083055948826001446) (lf 25840603766799)) (node (lf 7583686697) (lf 927820696129224720) (lf 7583686697) (lf 7583686697)) (node (lf 990906280989769924) (lf 1144046255204073512) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930637) (lf 1098994320306765886) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190675) (lf 3457393) (lf 9003074060844199149628) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 138549069316126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 7600977398250670227520) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 8707709954294892953608) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1297071879068254224) (lf 13826023502) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 35738356211759) (lf 113262583201856) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 116009482878988) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 1071960072789655564) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 8707664933691781955620) (lf 10134560903)) (node (lf 59926403915789) (lf 112159850332176) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527523827993837576) (lf 954849990474891294) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274567) (lf 1044957720237375526) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3178821) (lf 7674728333653995716650) (lf 96217938911371)) (node (lf 11216124825265393434640) (lf 109961363914776) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 114912858267791) (lf 1080958476622889004) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091621) (lf 1099005867393450088) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691192343) (lf 3219847) (lf 1153055658179723332) (lf 3691192343)) (node (lf 12953510041) (lf 95669054717996) (lf 12953510041) (lf 12953510041)) (node (lf 9003002018649834406084) (lf 8855355999663247949896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 9003074032256896827400) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99517413499013) (lf 17047249022) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691307167) (lf 116561923440716) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241820749) (lf 17181597708) (lf 6241820749) (lf 6241820749)) (node (lf 16980599019) (lf 1099008059235991564) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 79791760605869320014209028) (lf 3293455) (lf 8707908128071660404772) (lf 79791760605869320014209028)) (node (lf 7449468971) (lf 783705503087001616) (lf 7449468971) (lf 7449468971)) (node (lf 8560262142083443769540) (lf 1144009971319816232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 1071972721200316458) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 139279) (lf 3391829) (lf 9002857882564526833714) (lf 139279)) (node (lf 8929043885775664726162) (lf 83570937102360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 1080959575597514798) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 1044909887320064008) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 878288798419763216) (lf 1153055660864077932) (lf 10268893321)) (node (lf 12819259563) (lf 109962840309806) (lf 12819259563) (lf 12819259563)) (node (lf 2023635) (lf 131949449314400) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 855774093314916364) (lf 16846315699) (lf 16846315699))) (node (node (lf 127005338427527) (lf 900827139535339566) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592317) (lf 139652204838996) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 1062965520066510862) (lf 843877) (lf 843877)) (node (lf 141304224768189) (lf 6567779561946705330196) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1335435) (lf 14093884496544902529118) (lf 1153024868632461332) (lf 1335435)) (node (lf 10994736873683535806474) (lf 954875284275494988) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 117111478853765) (lf 1144001175226744862) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3162411) (lf 8781505954281794551846) (lf 13624270987)) (node (lf 131404458745999) (lf 864770299735310352) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 1080973869248479272) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1062965523153518652) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 3211625) (lf 7674728343549600366652) (lf 10134659219)) (node (lf 12685058197) (lf 94568603549726) (lf 12685058197) (lf 12685058197)) (node (lf 132505178595529) (lf 864791190456238134) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485231) (lf 7231889363602151653384) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999903581552427150) (lf 12215148598) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11658900736126696718380) (lf 105565330604086) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 119311240331416) (lf 1004406080123928584) (lf 119311240331416) (lf 119311240331416)) (node (lf 1135041812513980596) (lf 1098971775351734284) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074084997) (lf 141304224686273) (lf 8707610890496253411364) (lf 11074084997)) (node (lf 59926403964965) (lf 83572547584016) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893165191) (lf 864777996316704798) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1098994318561935396) (lf 16443580645) (lf 16443580645))) (node (node (lf 81604190059559036492267526) (lf 3326259) (lf 8707664936990316838954) (lf 81604190059559036492267526)) (node (lf 4362444841) (lf 79172891050000) (lf 4362444841) (lf 4362444841)) (node (lf 1062970472298815684) (lf 810742497369554988) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68726792233005) (lf 1071972722945146948) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235077) (lf 3277173) (lf 1153029269497610302) (lf 117108257235077)) (node (lf 12819292339) (lf 12080021544) (lf 12819292339) (lf 12819292339)) (node (lf 1990867) (lf 927847082797678656) (lf 1990867) (lf 1990867)) (node (lf 7584211049) (lf 1153025967338799112) (lf 7584211049) (lf 7584211049))) (node (node (lf 352291) (lf 1335392) (lf 352291) (lf 352291)) (node (lf 69823350956079) (lf 12885884992) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 122606955347980) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 140750239547404) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 7674692301558441803812) (lf 11208351879)) (node (lf 130304812884139) (lf 131951059927056) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595147973) (lf 1080950780041494558) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1098994318696153126) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198697607) (lf 3293509) (lf 8560226092389193351210) (lf 113811198697607)) (node (lf 1466419) (lf 10201333784) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 7822230230848925761582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 140753327775852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893319) (lf 3441021) (lf 1153049061915164752) (lf 10268893319)) (node (lf 105565331554456) (lf 109962706092076) (lf 105565331554456) (lf 105565331554456)) (node (lf 9003002017000365523092) (lf 927853679867445324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 140747017928716) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1026919682631049378) (lf 107212987891742) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292319) (lf 138552156323916) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1004392886386851854) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 8560054940210190172174) (lf 2089211) (lf 2089211)))) (node (node (node (lf 84122371432581) (lf 3293461) (lf 1153052357497307172) (lf 84122371432581)) (node (lf 4228243471) (lf 79172890591248) (lf 4228243471) (lf 4228243471)) (node (lf 8560262142083443769480) (lf 1080962874132037672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820872) (lf 950363986925699122) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 44531361882121) (lf 3424599) (lf 8560226096787239862322) (lf 44531361882121)) (node (lf 64325524299827) (lf 9371765728147973521432) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750395977) (lf 1135002771931463726) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 7674485120582419595272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14563877001) (lf 107212048367632) (lf 14563877001) (lf 14563877001)) (node (lf 16845791403) (lf 11677728814) (lf 16845791403) (lf 16845791403)) (node (lf 1826967) (lf 1135039055815180400) (lf 1826967) (lf 1826967)) (node (lf 68727597867093) (lf 1062939679260966924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1035923583015338118) (lf 954870335466537012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 17248559295) (lf 17046683744) (lf 17248559295) (lf 17248559295)) (node (lf 843843) (lf 950349691261059092) (lf 843843) (lf 843843)) (node (lf 141304224719069) (lf 8707601874500905631764) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 155659) (lf 139104664527069) (lf 7674611227969055965204) (lf 155659)) (node (lf 57727112241189) (lf 100066497855542) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 17046683768) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 950362885400789012) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3178789) (lf 8707628905994274553894) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 774698307187736592) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 100062001020968) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1062965522482430002) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957257) (lf 3408225) (lf 9003056040948131495986) (lf 5435957257)) (node (lf 64325524299813) (lf 864774699392434200) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843418129) (lf 8855337974269622157364) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361578709332299202606) (lf 6125057697579801018376) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269907) (lf 10940039198) (lf 1269907) (lf 1269907)) (node (lf 1126003272882405530) (lf 100067638165556) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510288981) (lf 122604673400840) (lf 6510288981) (lf 6510288981)) (node (lf 112434528969722038816768052) (lf 801731996492808204) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 872488965) (lf 141304358953199) (lf 1153035863748902932) (lf 872488965)) (node (lf 15772000427) (lf 1135023667417153620) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172896167502018) (lf 8855220868584682405918) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1004406082002976804) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652990688889487364) (lf 3326251) (lf 1153029267886997542) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 7600959357463881646096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323595) (lf 113256140750888) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 140751649865788) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 8560226102284798001212) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 109961766567966) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 1144014369366736950) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 7674647250169005228040) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4362330129) (lf 13087801408) (lf 4362330129) (lf 4362330129)) (node (lf 16980091061) (lf 12214599734) (lf 16980091061) (lf 16980091061)) (node (lf 1007699) (lf 1044957718224109576) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 1062947375842476044) (lf 2023543) (lf 2023543)))) (node (node (node (lf 882795696851320965) (lf 141304291786944) (lf 7674611236765148987428) (lf 882795696851320965)) (node (lf 3020201997) (lf 9664004112) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874311) (lf 900806793335734302) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 950357389050527782) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431691) (lf 3178813) (lf 8707709972986590625834) (lf 113809185431691)) (node (lf 7583670289) (lf 86871619387416) (lf 7583670289) (lf 7583670289)) (node (lf 100949364644900102929465414) (lf 900814491527741484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623227781164) (lf 1062965524495695952) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 954862087250813074) (lf 3408249) (lf 1153055657777070142) (lf 954862087250813074)) (node (lf 16577454263) (lf 13825065000) (lf 16577454263) (lf 16577454263)) (node (lf 102762089264516544363790356) (lf 9298113881832055013440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 8560226073697495678984) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1466531) (lf 1335416) (lf 1466531) (lf 1466531)) (node (lf 69823216607263) (lf 116561655005256) (lf 69823216607263) (lf 69823216607263)) (node (lf 1663131) (lf 122608297689100) (lf 1663131) (lf 1663131)) (node (lf 1693419988130267224) (lf 1044949469739221004) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1122313) (lf 3178765) (lf 1153024869706203172) (lf 1122313)) (node (lf 129754989961386) (lf 7379409277394614468624) (lf 129754989961386) (lf 129754989961386)) (node (lf 114912455598217) (lf 819750793317302312) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 950362886877184042) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581174410) (lf 3391821) (lf 9003074050948594499626) (lf 7600842271574581174410)) (node (lf 12282405043) (lf 711652306692849688) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 864786792409727022) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 140753864646772) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282224791) (lf 3441023) (lf 8781713156148537688168) (lf 12282224791)) (node (lf 12819341483) (lf 131952938975276) (lf 12819341483) (lf 12819341483)) (node (lf 103367511432038938879508502) (lf 954876377143345230) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1990771) (lf 936830091722391564) (lf 1990771) (lf 1990771))) (node (node (lf 30239724216359) (lf 107215269134376) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015642808479) (lf 13825409102) (lf 105015642808479) (lf 105015642808479)) (node (lf 778319) (lf 950362884998135822) (lf 778319) (lf 778319)) (node (lf 14020088513050675347548) (lf 8781505941087655018510) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131196) (lf 7674647256766074994708) (lf 1204357)) (node (lf 2751766537) (lf 107215269396544) (lf 2751766537) (lf 2751766537)) (node (lf 97926681079912863791333380) (lf 864777994169024542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1044951121959649300) (lf 1925351) (lf 1925351))) (node (node (lf 900803498022609028) (lf 3309861) (lf 8707664934791293583398) (lf 900803498022609028)) (node (lf 131403384971431) (lf 783705508053106704) (lf 131403384971431) (lf 131403384971431)) (node (lf 8634004080183119200394) (lf 954868679756480552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 140752455090226) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114358941237384) (lf 3514795) (lf 1153052358436831282) (lf 114358941237384)) (node (lf 12148170917) (lf 954846690329395224) (lf 12148170917) (lf 12148170917)) (node (lf 62128917192721) (lf 954862083492184116) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 8707601867903835865096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 4228112407) (lf 1597480) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311925) (lf 113261777895476) (lf 68723839311925) (lf 68723839311925)) (node (lf 8120967257) (lf 950349690455752712) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576181) (lf 801734195516096524) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409392645) (lf 9445881521099733975230) (lf 1153051256911921172) (lf 1409392645)) (node (lf 1417261) (lf 131954482544752) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 810734802398773278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 950373881590972452) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270128132100) (lf 3309873) (lf 1153049059096592422) (lf 9887797121270128132100)) (node (lf 7583686701) (lf 8855355968876922372112) (lf 7583686701) (lf 7583686701)) (node (lf 130306960662733) (lf 131948912312360) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 950373883335802942) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182836929063844724740) (lf 3211631) (lf 8781695117560772362300) (lf 10182836929063844724740)) (node (lf 1499191) (lf 10603986974) (lf 1499191) (lf 1499191)) (node (lf 1080978823360118928) (lf 7822320312737077985344) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762097385646) (lf 7231970428395444469768) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6509764625) (lf 13691805772) (lf 6509764625) (lf 6509764625)) (node (lf 139100905971885) (lf 139650191573046) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827037) (lf 140751649439752) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 936852081955274764) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617368583) (lf 3227907) (lf 1153014974101405732) (lf 2617368583)) (node (lf 7315234829) (lf 100065222246416) (lf 7315234829) (lf 7315234829)) (node (lf 57729259970569) (lf 918821193455861790) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 950367284655325222) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3326269) (lf 8560145027595900534826) (lf 96217938927759)) (node (lf 7583834129) (lf 98966247473176) (lf 7583834129) (lf 7583834129)) (node (lf 100949364644899552838074382) (lf 918828890037256236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 1062977069569114216) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3506553) (lf 9003074065242245660740) (lf 1237015)) (node (lf 9076653868811560468630) (lf 983080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 1135012667536113728) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 1153035862943596552) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88255274378863047984037892) (lf 16912449603) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 138551887888456) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 129756532932620) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 1071984262045827084) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 79790579942186610048679940) (lf 3293453) (lf 8707800041680603316260) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 8855148803294062952464) (lf 3154468903) (lf 3154468903)) (node (lf 128107668971721) (lf 95663954444328) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 950373881993625642) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 3211601) (lf 7231970451485188653106) (lf 9346855575561)) (node (lf 12282388627) (lf 9297870665461944008728) (lf 12282388627) (lf 12282388627)) (node (lf 44535523155985) (lf 8855364992568851546158) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368015970476) (lf 765686706262343688) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677893641) (lf 10939924496) (lf 1153052362060709992) (lf 1677893641)) (node (lf 16845873331) (lf 98967723868206) (lf 16845873331) (lf 16845873331)) (node (lf 2023641) (lf 1135023662652194900) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 765702099425329164) (lf 16846332147) (lf 16846332147))) (node (node (lf 88859811120682653817520134) (lf 783720904101576748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9371810785588483047582) (lf 131955623329876) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2089183) (lf 950367283044712462) (lf 2089183) (lf 2089183)) (node (lf 14020088509751603462204) (lf 1153051256509267982) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1204359) (lf 9445872510601273245884) (lf 7674692292762348781588) (lf 1204359)) (node (lf 10994466657705893576714) (lf 927851487487967304) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 125907840344261) (lf 86867861372958) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 140751649538068) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3227943) (lf 8707709970787567370278) (lf 2885787659)) (node (lf 105015105872015) (lf 7379562399781945344016) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 918844280247222312) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 950373883201585212) (lf 1925227) (lf 1925227))) (node (node (lf 13959831688) (lf 3309923) (lf 8707718990081450033212) (lf 13959831688)) (node (lf 134702322573477) (lf 9298239960631389061144) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858317001) (lf 1080962874669400116) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735727) (lf 8707610875103090622472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999886538786652302) (lf 13087653934) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11658900736126696718380) (lf 12080578612) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 14564368585) (lf 950352988990685192) (lf 14564368585) (lf 14564368585)) (node (lf 139104664330421) (lf 1044928579017981964) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630683653) (lf 141304359002353) (lf 6936723459416915230756) (lf 4630683653)) (node (lf 7315234859) (lf 1144046259834699888) (lf 7315234859) (lf 7315234859)) (node (lf 15503794375) (lf 7527136360068471586846) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 1062972118612672548) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 3227955) (lf 1153055656166457382) (lf 43432789811215)) (node (lf 4362461201) (lf 9298086833846011674640) (lf 4362461201) (lf 4362461201)) (node (lf 1062963875027697860) (lf 6715425585324827770924) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930605) (lf 950373883738456132) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235091) (lf 3482023) (lf 1153051259596275772) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 139648580960286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 696403) (lf 918839883542921280) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 8781496930589865377800) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1297089473536000016) (lf 14228414548) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 35738356211743) (lf 116561118134336) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 122606552645644) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 1098981670956531724) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 9002812838871671652388) (lf 11208302727)) (node (lf 59927477723149) (lf 113259361976336) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485877768) (lf 9298113863140357341214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 1062965521677123622) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955787) (lf 3195205) (lf 8560172049193664806954) (lf 113810124955787)) (node (lf 11216124835161132335120) (lf 112160387203096) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 131405666967695) (lf 9298239971626505338924) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 140753059340392) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691241495) (lf 3375485) (lf 8707908152260916215888) (lf 3691241495)) (node (lf 12953493657) (lf 98967589650476) (lf 12953493657) (lf 12953493657)) (node (lf 8117540287063797563540) (lf 927851480844189768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 1153055654153191432) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 125906229502117) (lf 878307491057238046) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117039) (lf 13690994764) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369941) (lf 17181696012) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 140753326931980) (lf 2072827) (lf 2072827)))) (node (node (node (lf 84122371432583) (lf 3178773) (lf 1153049058962374692) (lf 84122371432583)) (node (lf 4228243495) (lf 864770297587630096) (lf 4228243495) (lf 4228243495)) (node (lf 7969930299079227113608) (lf 864790088797028392) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 1098994318964588586) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957263) (lf 3473749) (lf 1153024870645727282) (lf 5435957263)) (node (lf 1482805) (lf 7084333434206809341976) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 95665565466670) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 1062924286097981448) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268876937) (lf 107212047712272) (lf 1153055660998295662) (lf 10268876937)) (node (lf 12819194011) (lf 112161863598126) (lf 12819194011) (lf 12819194011)) (node (lf 1728663) (lf 1135039055815114848) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 882795691481792524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005875298439) (lf 1080971124630487086) (lf 127005875298439) (lf 127005875298439)) (node (lf 532543) (lf 16107044960) (lf 532543) (lf 532543)) (node (lf 876645) (lf 1071972719321268238) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 6936714443421567451156) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1597579) (lf 14093884496544902398014) (lf 1153025968144105492) (lf 1597579)) (node (lf 11745468587) (lf 112163273244748) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 774706005379743774) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 950352990869733412) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3195179) (lf 9002866883166711824422) (lf 11476885643)) (node (lf 855780147877691534) (lf 8855301925681393827856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 927853678659469352) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 1062972120223285308) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3228009) (lf 8560172059089269456956) (lf 10403094675)) (node (lf 16443220149) (lf 95668115193886) (lf 16443220149) (lf 16443220149)) (node (lf 114912858284177) (lf 864791192066850870) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773452495) (lf 7674611221371986198536) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 109963377180726) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 950363984107126792) (lf 761939) (lf 761939)) (node (lf 1135041812513849524) (lf 140748897206284) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221568645) (lf 141304291885296) (lf 1153012775078117412) (lf 13221568645)) (node (lf 33538124898317) (lf 684626310882066448) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503777927) (lf 8855301933377975222302) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 140751649669156) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370723237347941498886) (lf 3359031) (lf 1153019372550635562) (lf 81605370723237347941498886)) (node (lf 3020234769) (lf 1080943083460100112) (lf 3020234769) (lf 3020234769)) (node (lf 1695823) (lf 810742498980167724) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 1098994320709419076) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117110136316053) (lf 3309941) (lf 1153035866567475262) (lf 117110136316053)) (node (lf 12282388647) (lf 12214255656) (lf 12282388647) (lf 12282388647)) (node (lf 1728659) (lf 8855365002464456196160) (lf 1728659) (lf 1728659)) (node (lf 7584211025) (lf 7674728314962298044424) (lf 7584211025) (lf 7584211025))) (node (node (lf 417827) (lf 786499) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 138551351017536) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 116010422517772) (lf 1728715) (lf 1728715)) (node (lf 1693419988264583272) (lf 1044942872669356044) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 8560136017098110894116) (lf 13355835527)) (node (lf 130304812884133) (lf 9664659472) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 1134993975838441502) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1099000915765919782) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198828687) (lf 3342661) (lf 1153035865225297962) (lf 113811198828687)) (node (lf 11289650596080848748562) (lf 131951596797976) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 8191291231262545068174) (lf 9297969756748374245422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 140753327874156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282175639) (lf 3506557) (lf 8781713142954398154832) (lf 12282175639)) (node (lf 12215287960) (lf 112161729380396) (lf 12215287960) (lf 12215287960)) (node (lf 729159) (lf 8855365009061525962828) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 738671705165299724) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1026915284114751620) (lf 1134996726899245086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325175) (lf 139651667968076) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 950350790370050062) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 8781451897892126474254) (lf 2056435) (lf 2056435)))) (node (node (node (lf 110510650499205) (lf 3375385) (lf 1153055656032239652) (lf 110510650499205)) (node (lf 7449600047) (lf 1143993478645350416) (lf 7449600047) (lf 7449600047)) (node (lf 8560262142083443753096) (lf 98964099989544) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 950367285460631602) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 139277) (lf 3490135) (lf 9002947954557074407474) (lf 139277)) (node (lf 29140480991253) (lf 7379562404179991855128) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 7379562419573154644020) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438094895) (lf 1152999579059339272) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972861642219094152) (lf 1135014318145765392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855787295240175770) (lf 131953073193006) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2023623) (lf 1144052852273938552) (lf 2023623) (lf 2023623)) (node (lf 68727597867061) (lf 1071946878649925644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1035927981061849222) (lf 107214464286772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17248559293) (lf 16107110512) (lf 17248559293) (lf 17248559293)) (node (lf 942187) (lf 950350790772703252) (lf 942187) (lf 942187)) (node (lf 141304224719037) (lf 9002749779680795328532) (lf 141304224719037) (lf 141304224719037)))))))
set_option maxRecDepth 524288 in
private def p39676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fc3b486991466482635f89118c0624944a98910a40f31947a68efd1e623d243f2862f102e3c0437981c10e66481c7a386410e9e07847a5830f0d323c9c35f81bf0ed2046c6858924a40f31947a68efd1e623d243f28f0119020c3c9038f26a3f347e44595207823631947a68769037e3bf479887e50de60b9468dc8b3109a231c1cd4d0b909a22cc1724c818ce21bcc8fd8c8108f2342a40bcefd1e6231947a686f303820c848fd81e10c82191c7a384791e921f9440b8765240e3204685cd0b0cf6346a903c3211dfa3cc4379883d07f231dc681867b19fd205e7a4874106421bcc6838c7d0cf6345a407c80f0b6a205a902c6630d19480e07f80a6a40315042a1842f1e7d227604b81bd118e232c4268855113a21b410d80af0d2e1a742488f4b0e961ba28ffc405085d47de0318584927b31947a68efd1e623d243f2862f23ee1b1a46dc40308261e2446d8931127947e64a988c69dfb0c6c6328f4d0de647ec79f863523f219043238f471e921d0477984b7093a32ec12c8f1f18d61a6c0de8097093a3bf28fccc651e9a47ec79f8635080607040ee81e104b2097c01280411e3e31ac7798f491e0206f404b869b093a150c10d8413113a254c46a51e780ba07f28dec2d7237721a48d4c955115531966328f130c96096c0e091a91de63d24379804503aa3cfc25b849d17193c4e32581c11e25319632581c118ca3c4e19181dc98cb31947898266a3530c8c0f04f139e3e31947a4869b0c9647e463581bd065247ec7798f3f012e12743188efd9506086a632c32318c931ae78f91a904e63c4c02e8efc98cb3bcc12f8f311e3e06f432586f3038207840058f1323b231ac1f883f318ca3cec1ed835a9e273c7c0e0826d235209d40fe86691e9531ae779825f1e62009404b81bd0de6478c8ec889d0592213443380a68de71bcc789492b90b224aa42bc95311251bce0de8f1f05ee070442b86f30c8e096c0ee4857837e3c9c0de91bd1e3d1bce42b86f318d63d32789c2f703823c4c11791f503b93c4e17b81c11e26191c0ee81e104be01047988f0106120bec7a691e71e4d3c4e17b91fb1e7e07047a488571e9a3c4c3798c6b1e3e47fc0f080251de6025c24e91bb116a08728ffc8571e9a1bcc6358f1f1e263d2431782f723f63cfc3208f470e823bcc8fec097093a2a0c10e51fb8382011432681e098c318bc2018033093a104c3c286c48de7215c7a68f4905ee07048e281dd03b63cfc3028641001601047a38ef3096e3c043a0849d199a1bcc1818c610ebe3c9c19f91809e27215c7a68f4905ee070434b86990d363d2c78f8c6b238a076c79f800d045a3bcc25b8295093a1bca635cf4905ee070412c8f311de60bf41848f271e0201040f086090c8219348bd8f471e7e12dc19f833d043e12747898c6b1e75215e7a482f70382192c0ee81e1001e004c012804500823bcc79f84b71e0212748fc88570d2e1a6434d8f4b1e3e096479882fb1e4e1dc417a862306ea087c19f865d1e763c4c7a38c6b841609dc63551f99e9247de399874122fe3d1c437c65d0d19215e7a48631093a100c32586c1124e24a4428885711b221bc2098541015e025c78f82591e620bec8d98f26912f214444b49198c06216448c51f59de6191c1278f48a3e71a6c10c51f18d421a8c2e551ef9126254c45451bd9de6092c8de51ed893a3bca8f5c8a905a947a63b8879ca3cf1dc43ce87fb1e9d47963ff879ca3c73bcc8f0c097046a085a8efc895113f255444f51dd801600340fe860f0459476e08d82de9173215445c51d9812e08fc1ca8217116a231a8ebc8b510cd475620280450c9a10aa8e9c829108d474620280450c9a10b243ec85710f922d64a9889c897b255445a44b7897a16cc25b51cf891212e28e6c9292397240c43751c990d6471e4a188d8a38b0704022864d03bd470e49391c19286222a8dfc633006a074a8dec36b1e613186789820b18c146ee43380ae922b214448a8602a373026c355822c95071b0444e895312491bce7798efd022203c454146ef8dde181c37951b7837a013c14281ec9107258c44151b58cba1a2a074c63f0d15039e073801501d146ce3b883170f4146c6026865703d9318e6318679198d46be05085caa35b188c38886ec989702742e54c1b8cd21a7c3984c11983630446258677189146ae4a688e3926e238a8d4cf1304de3c7a60dd1a9183619d460c51a98cf219ec62e46958eb61a4e34a86050d253c3610582031e19469e2f69190a34b0a3c6e351a388d211742c24dc78d561caa6e2cdc51b8e1612356c6ad045946862f783ef1c55467e3548726a33b1f843ef862288ff060c011447988fe15b423c519b880a154c324842e8d531aa435385caa3331db441e879c91eb241c342c95b11e91a0e34285f50d05128624184a0a32f17b421a84850a2e137a8cac21f0549464e3eb821f07520e128c8c43509c5463e3ee8830a31b1f5c40a518b890a12ca397c5ef0f6e1f7441a829507091cb6397860f0e5946263dc8622a30f1abc2e5438191ae2554477437f870217241bf51858d361afa8c1c6510d3a1c0a8c0c29b04011b8636786e10c45352e36886e30c45316e0c28198957b16543e04a719a9629c462d81a7157929c60d581b314e1352e6208d4b03522a828bfcf4b0e723d228bec61b0c0e01040f1517b82420bd28bcc1b9039d) (q (ReplayFast.packedGroup 6 0x1c9a96ec7d7074e4942544c2cb05922a22926c1c524994b6e1e192d0926f17bc49b525f8a72497a914c539245113d633d859300d610cc27a8456926f20dc38b8830926b24dc49a52d98bbe1b6c40652d788361552211c423008d1e2e29c85dd0f2e1e2a397c7b70e5e499a915c3e50bde48aa96ac5f12455316e2f88c5aa51b14e42ee928ca5a7177c40952d183ce0cea967c6db0bbe2052966c2dd042a0e1a95dc539251946e63e08959a5762562397c7dd07be061496483850e5e46e2965d2b10f8104e60a0813900454b262f88167030a067a963c5dd10294b1624285caa587171c25d52c1826e008a95fc71710914af619f832ca577256c4a3529b8f6e17bc41c929aa57316d42db8382a56f14dc3be8548a46b17c491a522387be488a95ac31d06c54ace2cc9262a5631a144a352af80fa01dc01152ad8f061f02955c7a924654aa63e5923ea54f28cc19b48bf92c622fa38ec71d254128ce51988bea54b49244a252a3886623e64b188f90acd4a863d887b50c4515662cc8558a53f25a4476c93711d94a7636d852709714a6e3e8882ea5331e5c2ee8810a52f1dfc3e05295879e4a4e1d18400a523056c93b528f8be20f9462d528d827e1562945c593251319d43e252878b1a14242f9528581a2465a941c53d0b954a06331868ea4ff1484271527d8ac6115a937c3a324dd49ee32081dca4ef17c493b52798af6160c93bc3cd18b549d62e48810a4e70c1c82c5271866e23064a588c0a4df1f5c408526d8e2a1372935c7db0fb2188a934c53d0fb21dda933c5ef0fba0f9441a526581a2137a931c5390bb61562930c5390ab1497e20a8554a4bb18ec375525b890212ea92cc5390aa92436487890ca4af1a7c3a49216811f10e42c2408d811a002c0474c818cba18ec64052558e3a1c84311525385ce0dfa928c2e70705493e384870f0c450f462f883d102ce0662469c1830186065a462c8d311894936352822ca4972414924c96312c1491e3eb92458bbe1b6c40952438bd21ebc1dc881ea48306142f88c5b070605840b382f4a47f17a43d783c5103d48f60f9834ea4771ebc1dc9232a47310d423e523792b6256291ac3dd02ce316a919c5e90f9648b440f923192b2256c4b2522f921a243c4a7522d8f961faa915c15b18b5073e01c81cea453176c20a8556912701c442ec89312a62172913c66d0cd61612912c6ab0e51488e3ee87b7105d488690087710042188a63dc1c30cda31ea906c1c306b60d2c2c2866d2419487e42a8886a43b19242a987a4a43718f434652198c7e468c34852178c761bb28f9c1b9047a47ca8d4d1a91111227640486430de1222e44e888aa42b19243ce521380b61612465c9311195484632e8728a41f0264142821aa41b018c0fe520b880612742095207916a221a900c1c706261dc417a48dd920623728fac857110d47b631d86ed0c1e1a328f1c43708f9466e40483b0a2ff2c8456781a517251b1634d86c49e9f197c3114f4b8e6a3d2a7a6c43900453d26201854308213d1e31d92049e7f20a44204f3b812603c40534f279116250c46483949e031ccc3744efd8e661a32779c5970b09342e31d868c99af010c2a9814a99031d243474c7b80c607fa4a0c0432335216642c8940923f250c48f4c6b8d3e1baa632c189030e008a51ac1bd07e64762434c95510d128ce4b18944927f228444b91b6927b185c394484b9096002249dc18707052366449895311520b42459c6470dd522764a188c8909b07044264881a3de0b6242dc4030c6a150c209484d8636078a40bc879128621aa3c5c5970ab11bce25884a90b9510be0e0842f045e1bcc0ee8ef304960c6c79846f3a3ea10be6328f4d1dfa3cc42178025008a01047798f3f1e021e2c3f28f490c8e3bf47988c651e9a10bc00780251de6011479f80411e021e2c7a787e51e921f8c37981c1109a1da440b8f271e760c3c1f981dd04b60e5478f8c6b1139213621780411e0231947a680451e7e150c01286f3109a0c3c79381bf10b5213677e8f3118ca3d3421780251de6011479f80411e021e2c7a787e51e921f8c2a186f30382077412d8f1f18d606f444e88511e762134793885b823604c4172887710ab254c459485187e60e52426cf4f07fa0cf41ad478b8de61e2c1cd481783821d9c3b48f27061e0cf417a478b8a862324465885110aa21e44368131000e480a300c85b110110be7a78c651e9a3bf47988a331e921f9431788171e021bcc0e08da3109a10bc2ff86010ed23c9c18791fb03c23cfc3208543006e3d1c3a086bf124e214446c893b08221e2c33d8c7b0bba1572217cc651e9a3bf47988a331e921f9431788171e021bcc2178f27061e47ec79f8543006e47b446d442f902e3c0437981bf0236342c21749398b8a12e23c4c789026221f449f442f98ca3d3477e8f3114663d243f2862f102e3c04379892512721e242a085431e7e1014326842f092224f2519c8171e0231947a686f30382191c0ef81e104b60c3c78f8c6b1e4e06f43b4811b05ca478c518c8b712862282426c8171e023bf47988c651e9a1bcc7a4862f0fca481c5198f470e82320466b8a31146a0c3c0eb8f270ed2046c8bf88b3109a249449c86c70f121244900517f8de60b927a5c6990ca24822519d20718ca3d3477e8f311e921f9431781c10c820784346830f0c9e19747938f4b22fe) (ReplayFast.packedGroup 6 0x4a529aec5cf0b0e13f4206935ca767033401140d9833e035606a80d9004517ce02e85f2a76319ec97b53afa71e20529d6c7d7074e20528c5c51923154eae1788776a6ab1ebc9aa53a98c9a47fa9d3c8ed12154e962759294a74710d429753a188ee102c2a3539fa49223a43e586f7103a158c266539d8d3e1bb29cdc40b0ef249629ccc3eb03314e5e36d85230966171440a539591da25a44115393a59615229c8c58303314e3e2e284baa71b1edc1f58834a717014c043537f8f961ea49bf538987ca4e1e3ee882e811f016c0475385a60e172a9c1c591025a4d0a9c0c6f910414dfe37b881ca6fb00fc25b537b8b5220729bcc22907094d863d487cb0ace23ec4b3895d129e4d829bbc7cb26eb1ea440e537386fa172a9b8d23f254a2af2429c53708fa11e4218840b10a61a142a253518036050a0b1c16326a14dbe950882ca6db1ea440f44db8d52136c247536b886a137a9b4c48909694d9e21984c8885300fc21453658c861baa9b1c4870b9546fe0b491bea6c320743de87e70dea19c49afc6b30ebd23d647a85448ff31fe42e553438b9e1e0c9a1535d8a8e1a149adc9070bc94d660b08022a6af1ea49aac7cb103d4d4e0c28196a6a30ba4093534f8c9210aa9a6d2b10a894d2e24284dca69310cc26647a58df613323cfc7a50c121e7a8d4d17923520b6a9a3c62d22f14d162e7877d2687179447a8548a6830584093533f8d521caa90fd21f05c54cf63db882ea67718fc21553398d6a1d1a99bc0450c9a078a992c6750f8d4c463e8882ca5b74c9441652958906131a93fc043085549b690580aaa4b7121426f52218df20f0c411520f894e172a905c84f10d547f644791cb016146b68d6876280b3014c02c84dea3c300ec01f8556a3bb05a48edc0590b094766020855aa37f058c01148e591d223928d8c5e724b5155629c8554a35b1a7c8d651a18c6247f246dc63511b546060de91d89e1b166c9884a898f5e4b6a51ac1c72441258e1388a3492b717c48d049558a3a49b24a9c2bd1511252e2f6927e929320e494a41cf8c72073a4a1c1bb241d24ce318920a92630824786492d837e476a491c20d2361245e0de91e0922707148ee490f837246fa0f4c1bb03d117ce0e1918085c706fc17142e1837e0b82172c1bf05c90b7e0df82de83db06ec0f641eb837607aa10dc1bd0435085e0de8216843b06f410e4219837a0862207c403081d104620184108827100c20941d38372074a264c5e70991152629b85488a8b14dc2a245e58bca17ca40fc5e9103d064e2f58192904317a4410481d8bd22072267c5e7099d13362f384cc898f179c26344cb8bce132a0e8c1b903a107360dc81cc91f7243c47d484f9286213a43cc94310f121864a1886091fb255447e48d792aa235a444c9551111159e4a585669207252c4a448e792b6239a2d6c9630b59234646889329203234449148df91a2237a478c90311e12216481888490eb240c43a48639206218a43dc93110f5212e4a9884a91ff254c496487392a621ca301c9170c0523f648986028b5b24042d6456791fa159a47dc8ff0acd214e47d85668013214c004484f909e00220f7c1bb03dd4a1e2f29286a3cb18f48f2533586261dc4091834105e9497e2cb85db24bd4c060ad8198904717a44114abd8f562af296bc5dd25ad4bfe2cd9300a3cf147497f49378fa224da42dc03710b546ce0e191e6a34b192c8d9518f8cd24692356c1c50d593c2e2f7918e83c707040f141e183820782213c405084d10b6202842c8eef14f43bb41278a7e049a0eec1c103b9077e0e081de83b707040ed41ff838607fa100c1c3040107f60e181fc83f7070c0fd41f9838607e22aec5390ab9155e29c85568ab714e42ad448f8812123a214c405085110ae202842a89bf17b426f4441880e1102116c1c5045913862f684e089bb17b426e44e38bda138a272c5ed09c920d62f78834905b17bc41648318bde20c2217c42f1e150bd60e382f4a2f7071c8bd419d8be206720cbc5f1032d06662f88198905f17bc41748338bde20ca964c3dd25914a6e1e9929aa4d31ec4934533382b205fa0cfc5f1033d4cc621b8584a65f10d428f847ca65b033c995c18507c2066e2f8819aa6534a943e053278c221a32986c5d30f961ea498652d78a721e4c96b53258f261e3492753238d924a82990c65f0d214c7e2f684350b09234e2f888d2a63b102c35984b6a63719043475319a5621f0a98bc0c30192008a98ac47908ee18f4330868ca627020c23b53118a52020c0bf858108f94c362c7930ca61f1eac3e0530da3721faa985c4f108ad49ee0e0927aa613164c33d87c4a60f1f543e98622a60b16dc2e4881491c3252c47053038a524b92980c15b010605fa97fc71923214bf63e2894512c3258c2f48961103d22de4a188b6a5f748bc3e252f982b617c40678115032e01dc03e818108fd496e3a384c70d66496a932c5f1086a147c93252f78f561f12946c599251946462f89190a5eb121425c519181be46422a3c5370a8d4bce24184a28aab155492f841b0dd9331633b867b1989115e2198456a5d31f5c974528d8f2e4a32978c63b0c45156629c85dd0ab14bbe0c484890b954bb604192eb8a520452974c3e3126d488e2f79222a5cf05fc0af835aa4db10d493652e58106045a971c47725c316040bf48e992c623a296fc6a90cba))) (q (ReplayFast.packedGroup 6 0x54de3348405038a4fdc983800d013e0284a8385caaa63013ca985535852a08b2a99c2d5237602aaa98c65723df09e416a91ef03d954be2fa85fb0d8154b646f8864aa57025c137821aa8c70f54a3155298dfe2082a93c43309e213221a6c583105a20bc3348299069a0802a92c77105e935666ac8d5509e2357a6a8c5031aa1354e27684f31aa5354627b85091aa1356627584fd1ab1548e34f86e8aa431374272951f821614caa8ec711087613729c2c5db090a146436b841f09654d1e2ef9384a04711b431f803f0859405e11790172046097c7fd8f67006208449a3551b8b1a13c42f255198b1a545e2e985e49e97189c7a5551580ba533aa89c96912d623b448684c70abe1792a88c59900fa04f40bf550f8b1a14244b0550d807e18fc236842aaa171a94323825b0dd954264e28675135552e612d94e693d32fe4a768b32930b1ea4a5c497792ee27a40d78984aa0f17742ef91feaa0b1914324880eaa072f2c33b8b42894313f42504c7d969a19d45a14c7998fa19d463c550188963552783c2110416084c7834cd58c960c8c3d04cc5998a417c1238fb0998b092c1228f7a98c72ce46628c6319a953fe01d808aa087064458f425184a2410c7c8823d1ee5410e121904284a33ecc830823b218d08fea7f823f04a2412aa7fcf9904723df2a7ec647101d53ee0058017028953e62c78503285153de01e864703bd3d9601a803900623d92a7ac28f03f553ce32581dca9e34ff434654efa0ba091c7d7504384aa410a826d04d046e41e2819c301206541ee7c1824f20f5509ea1387c4a9db069457054eb8036052aa74c23504623dc2820cf8f048e4102a73c64703b917ce33485f2a9cb513c8bc543d8cbe1eea57ec81915fa50f2a71c5dd0daa1e4c40654e18ba21792a6fc3d9262d53762e885030bc9536e2e884fd0bc9035e06d80d7004553663bc925ea9af1d9426b875ca9ab01042ae54118b6e50442ad54d38ce25282a68c041008a155aa67c2010f6a19a441a45a58b4a131aa66c5a9098d532e481928aa9931dc4a63c6430f39530692c94c124c153163ce86490aad530e9309259024253060218142a97f16d42db8384a97b087c13154bb8f9652e63e092a5103952de9138200a453165c91454b58d46123aa59c22d0d561a943b054b190760f642005317a91a4c5c23fd48d033a066c0b2847e9f7b3ef411a90d2a95f4a8441954ad818a032c01154aba4d61c76417871d106152a628e87150ec5128e3f380a50945529e340890111214d6e1d19460894310342e784a111ce4d6aa52c3cd030a0e0aa51c185033552862b8858108f5527e2928478a93b12cc2e292d8a93710f406684dea93320e49495497834a2c82a4acba909ee2e8aa49c1a91479524630b87a0a85f1ea4a17548f907a4912a46c18102c20662a45c7af066d522617e8336a90f1c7c20754858a52045aa41c3cf08014d060c09340a9030f340cd547f82c249daa3ec7c112b21fbaa3dc21f04cd51e62ef86e7102551de340807110c62482a3ac1810b9551ce26b852ea8e313aca37c483099551b636e8812a8d7087c1bf54698fae0e0aa33c18705e94d660b29358a8cb0e842005463819e066aa30c3cd0801517e0aa8151164551763d587a9175d516e1ea80cf03394f369e687c4a547179c95154598dba203aa2bc6170dd951563d59412a8a73f6c123907ea8a34594880830120e5513e8e0886a9a531eac3d48d289a1f1dfc3be8d0ea89b1b74135544ba89608c412382451f21512ea258f6f0496410aa25c23504663dcaa24c231048e3e72a23c6110f41511602094438c96078a587c58f161d510602191fea87f034c08a543d8f5e2beaa1dc823254a1f12a1cc823286f492c2f24b0f8b12165458754358cc2197c2c254338b9e1522588cb110b2235b2a0cd2b10a914ff631e93fc911706f411881ce873b222c1ce5273a83250cc93990f6a8670bf41809066a83341fca0c913aa8631ebc4b0c9610bc950be2e79392a85b3b7c3f28ee8a8571dfc994c7cb2652207aa14c7c1284f48bc2f24afd8f521eac57e54258f521eac693542387061ab41bf5421801a08b2a0fc3930d7a44d2a0ec09904e6085aa0dce411d560be4747541985f24442a0bc3cb282b087c1c2496d844e188a462c8c512d9504e2c4877d0bae4e4aa08c571033149c63d7927112cd227e44f88aaa81f24ac360540d8e2e20caa05c6db2315502638b883092c32584482414d8bbe1b6c2594147829a003c0a35407a74e1332a02c77d0f81500e2938110a8031be441153ff8136008a9fec63b101d4fee06f84e4a7f3135c29853f78d560a3c11648b38d4a22ca9fac7710f414fce20485caa7e30f3c38b8f0aa7df1c5426e53ed8b06067a9f5c1f100454fa632e863d0c454f9e04d822ca7cb1ea43e053e38c864f8634f8622a7bf180c46e840ea7bb1f741c153db85361caa9ecc7cb0f521f9c3de873510394f5e8e4840e8e3f237c448471b8e3e1c6c31153d5a4c24964406813d27a7191421553d18306035c0cb539fa4924e7c41080b3076606729e7c4410b094c6698c8544a79b23ec4a753cb82ae4aa43d7856712cd4f26308879ca78f122425d53c58ede1e729e1c7dd10694f062bf847ca77f10d426e44a38b52128a9dec2951b8d4c8e36a9322a77715bc2c1817ea7731b6c2938764a76f171c25c53b58866) (q (ReplayFast.packedGroup 6 0x561e59c9571aae2370c1228db6aae3091c1258e26aacf08441238b38aacb00c470e556182361da431b955783a6221c42a82e48943164c25055418c824fae01e81dea4a3126c5af521f90c601ba821c863111d397e0d18b1c9cb7150c5f94e4d86462042725c2352a8138ce2a18b62998712746614df38c6e37ca6d3c1a9177107d6111822103ea567c0ff4d919b22369c1078e329b2308446c84e45853e19a43934e3b8cd207fa715c02f1e753876ad181d29c0356b46fccbb91bc3069456941f58c2607d401143978b7a16ec1d28397043e559a6eec30f04c1362e33181fe9b0308849f54c3b9876103461a4cf9805e33ae8e58f3a99cb481c0e94c2b8ed2046c1714c218cc62bde02b81fe8bc71a6c10d4397874a0e5a262c7690236487c0e94397872e0c8c18784c51b1616ec2f785f10b5e56941f783fd06ae20442f1495b834a2b7a262c3510989178e2f8857b95c62cd40d28bfa898b13141cb85bd0b760c3c1a28382898b0e5c6c585bb0af615f42d7830f064613141a7956104b620545df44c5aaae0ac41cb8d8b0b7615ec2be85f10b5e0c3c191834f2ac2096c40a8cf9035630aa1cbd5572aca37e4725839706a20d4c26282031c760fe42f895c2898b555c1cb835306a237e472a86711b2a392cab285ed0bc617bc2f88d811cb630849289561044a561c6f083f919ce33ac6118af719ca33a42c787a902a213149e64397aaae37e47258d8b045e17bc2f8895b040637741f78e4d07e60e5a6eed5571bf2256c1018e4b1b1608bc1f89571072d308614082751bc25724722439785ee16f42dd8383072e0c4c18888c91cbe38048e08637006a074a4add5571bf2365472595650b7a16ec71d8e1d12b655c47158385044a561c8218ddc92b717bc2f883ef1842256aab8c3fd2b7937e66fc81fb03f2198c02b95711c6636461098d90aae3084410795be9bf30d149284df38062074a6f4c66903f5362eadc95571bd2362c6fc95711be63654ac3809b04c1572604d9586aae337e4aab95b91bd2362c6f082031be637726fcd5572b7237a46c585bd0b7637e46f082031bba0c3c1c14df99bd2555cadc8d8b0b7a16ec1c183850136561c1878d949bd337e4adc8de92b965724ab855cbab7237a4aab83512ae237cc72595c580ba07e2ab8d5570b7a16ec1c18385044a0c3caa595871b2937ce18785bd0b760ff46f95567aaaa09826f9d571070d362eab38d8b1be6198c1a881fa9b17084c6c583512b75559e02e835103f137e66fc95c92ace5712610c3f304ee3082ab3cdf90fc6555c2f79566ab931f8caab85ef2ac2559e112954b2b0e210cab88d959b2a080c1048d909b2b36541078e1c9bf356e46fc95610be217bc1f795b90fc6555c1a288431bc255c41018ddc9bf337b41f995c5184209dc6fc95671bc130862f785f119d6494461055c58b7a16ec1c24ce18d321b02610cce118460ee46104ce1877e0f1467055b9ab7216f42dd83852b7202ccae28df92ace09e413e8e4cab8b57143f185ef2b920d4442155c9ab72555c2de85bb07060c3c8218e2b0422080c10795bf1c99410e2f89042ab8f2b340d28b1eab8b56e4aab95712b7a49462de85bb24a1570e6118ce7034a2bdaadcc7e32aae17bc2f895b907de55841a288432ae2398c1018e409c97389c1018e4aab730ff4adc55c180ae07f2adcd5b92aae0d44ade55bf83f607e433180571b4d56f67208203041e398c6d895bb80ae07e2adcc5bd0b7655c4aaa489f913e0b5aab8c25b2ae156de33181fca85b50b475555719d560c8ca165565aae2098cab295671ca955c62f685ef2ae2306c72ad5b71c3a084472a55b78416080c71955b58bda17bcada8c750bda17bcada86fb195538ee70e827b1c7556d637c86f718d956ce2f685ef196a31c437f8ca8ab6356c460e83c1191556c61e383c31819555eaab959aab5f110c2955593843e0982759d1f52ae937e66fc827f2b2537e66fc827d1d6556b62f88b24ab572cbc0d98a44ab53069c0d58a5aab4f2cac37f8b1eab4b16f42dd8382ab47513c05355a183fa567e00c8622ab3b472c053559b968256662f89597963656560d58b4aaa970a34aa5556d809a55b2ac9c26d050209ec6f6954b1c99564633481fcab1f01340f7558d88a21a02ac5c5ef108d56261479566ab0f17b42f8958580a603aaac1c69d0435560634e8218aaff1cf43288680aafb0a5c075557b8aa65102abcc3f1108d55de1a283eeaaeb013c144956caac317bc2f8956107dd55ce02b8022aae319742f685ef0d3e1d24393556f912e07b2ab6c65903d954e634e9538aad71ccca9155698da6188aaabc3572aad559e2f685ef0d5619a439855658bda17bc355865d0e61558e3a9872caac316f42dd82e7070d557e340955d9202226aaabd55d2aae2d2aaaec5f1163528fe51f8c1715ce06bc5324a3faaba06940d48a3eaabb2bcc0d08a78aab72d2caaccb1b2aaf06945645555861e0e1aaa9c7e516a154e6a9c82d0aaa319a48d9554f81fe5502aa6c0310399552e2f685f1013601740754565963a0cd656581a516c90cce19a85650665552604d828d0459551e019840f239202a2aa2c2312a8700ac8bc51c38c6654fc8e186c0a94f1944a535541812e54eaa53c62d294e54fa9edc69f0cd21d3426b93daaa7f00c48bc553d88ce4752a9dc69d04ea0b54a9cc89f0435) (ReplayFast.packedGroup 6 0x18f4b52d3c90d195a8e30786e8ad431f948b5569f8c0e185c3ce569dad22531aafdc05301094cf63e595fa87a70f4c99e569b8f561ea464556998c0e185c3cd51f9a3f20e52b4bd6912d015a563db8832abf757ec9ab56938ad6172ab2ec7712cb95a4630486170dd1544e24184eb0dfe544c411568f89d65382b46c64703c54fc641d93f0ad17139c08b53b3818e4ecab44c0d302255a1e1128384ad0b192c0f0542b8f5250aab41c52109c15a06321879a839f1c540e7567fa19a0914827567d887a1392b3dc7d1102559e638c80d309c159de2f684351de552a641d8400a6df087c15041cf839e52a42e2848b0d124dbab3ac3cf1e1559ce37a94baace3163c2e8878311e959be41d9222925f24bc381566d83aa09aab35c6cd0c4559a63be88f49b030a9c6c082a4accf0f3c9c3561f8a3a587a9d1c47b274611e2b32c7cb12c1598e3229440acc310d4246565f80ae022247ac4fd081a23d42f2565d8c961e72b2dc37f067e0a82b2cc4e109ca10d429956578e4a123a8d7c5ef0fba46bc1c24d118efa1dfc68844a3a46e239c2ec86bd094559569e2879d05e20e0aa48c6072921594e27e8aa88a931e0c2a4565187ae52622aac8150b2e1552b27d1e102fd59361c7877f1a8e25643df54d38f06534a3f5c38f0efe1faab25c6fb28dd5926005800d01c1591e4a982c31671591616582c51671351e3bf86b50fd134863de89590fcd34163d587a91a413406682877f0efa3402682cd050f06351ab21c4070a761612a81d63d09d62f1263ed5030cf631f2b20c9892c7f06ac4e053338b3204dc999563d89d213f45f1563b937a06ac4c3534d8b124d32ad5d5a92b5558e621e852aac6f032c0f89600ac6b3f6c1808faaac670bacb1656238f6e0d6ab10c7172c4220dcb1156318ad215dc0bf504da09a092411890e6ac5f093c11a90d8ac5b0564093562b87f2447ab14c59b01064b9ab13d4e703ba192c40652e18ada4b82b00c43900c957ce04196012be5589623e84770c7e47fab11c7630ec218ec99047ef87c61fbc95f93c2ac431f4438b883710594ab62c492ac9563141c28184ed156156d64db89b9004506364cf899d004501d63d488e9031a56d2039c073000201d23dfc7bf0ac21f1ab0fc719277d58763d4961b8dee5866411929f28dd534e2ea85890cea10349a6d34d0f8d27862c4877d0a8a1f1c20594d293bf277c4f08022ac2f057403d817eac2b0f8462d52338f520efc919536b81a6147c9b5418d831a13223d8c7b70f620bd2b09c5d9081a4b2ab08c0d30e4a138aadac5e9249223e42d3936c835b06b40d88a5aab43070cad051c384aa470aa98c20b2a6152ee3d494baa85f163ca1752898b1a4a229cbc5df272d4d0e2c79342a64b163499255b3ab6a56caa95c2352a5535666a88d589aa713dc6a952218f5e4882b07c161032d5516107954496232c3c58854178742505ab06c59525ed576e2e795daabb31924aec54f58f96490a9ccc66929e90d36030834c92ab059c9cc41cf8bde25520dcc1b9039d24ce0198932ac171dcc30b86110e561dd441a54458656511296bc59725ad58263eb83a72531581e1769268ac0b1ed43d8926b249e20c2779c5391de54b2e3be92cb0a89136e2788433098d02762e5809d09b546e63d491b924592396472849eac0706142f887d70bbe172aaffc4e50a5557e620284070c26182c2cb95f8940319dc8b449fdabfe27f43be8a00ac03184c30586912bea1a32affc7830efe289aafec527096957ee4b292370fcd57e63468474abef103435e8fc0abd31494af45157880a187430585990aae496409f879c946f455c39c915893f71ca427249f793f628dc37f89f693f71bec37b89fa9e2b2704af895ef1e2a020cafb883d107227144e489ab13aa1ea4284858f251625144a79249121a17942d1923f06aa267aafbd5ef2be23c544c7860b0c26020c34880130c3a14ec203801906ae07841d1840106aa05f40ba81ff1caa16141e787baa9f31744a7c4f15abe257bc00986130c1600644c78f1506ae0784afa869112620d540ff55f58a5257a278ac98f2bde004c309860b00321a341aa81ff06ae3c1e0f089319e0e24c481d820f1e2957ce20284070b3611eaaf8c9c1035225caaf7c9c1034a260a129c1c904a2094c11f437786ee172aaf6c7d7102557ae2f7853b080e578e3db95e2943714640a64a17943613ac27e8a169437286c2788a14829b1014204814cabd3101420380830b3611daaf3c5212bcb102420393eeabc7057c2c255e1825a26e2aefc3cb08011236063848d09bd5776a9186e90d4220b2aedc5870bc957662a9842c8fdf0f8c9c346a78cba1a9c31147e98fd2168c3f753458b1e4d12a9ac09b0d5654d2925c5e524962082accc5950f56055497b8945117e0ce2700c3972b322d6c7009570abaf140469855cf8e261c34311542d895a4752700c3972b322d6c2f783231c02077c32395cf177e210ca164e018642566401e857d0ad605fc70055d5834a2c0aae9c00b001a03aaa49c1a5292557460e381c5070d47be02791ee924706ec49155cf8b7616bc40a83231c4d573602b8084ab9715f42b5817eab93183c1164e279c4e09341228e369c4f3a7c1248e26ab33572415e9598ab930e5cae1c5f1163a56fe0d58b64ab7b481caa655b9868a56b633181faab471da4172559f9caa)))) (q (q (ReplayFast.packedGroup 6 0x2ec2690c7cb0f523482badc1a52ea95d662ca87ab27995d5e914832524bd5d561db8bb8a4b7146c92d575381a6137aba6c7a917815cfe3db83df2e7d37861db8de0ae9319d433d8c92ae7f493c9e157218cf62d02971c59b0ba6163ca0992cb285204a420584e725c5584e29b877f0ba6163c2f59612ae2f259c48187bcac271eac0ab930f28524b2c4a2844511f11e9621987a4a4270e4cb9f4d738a4a105425a49bf80be484a4ddc67716a10edeb9081e5ab520edc0d181ab03ca2b746b9896712062d2c1a98ba727622f2497285290f330b2c5fb43b7ae625d340d181ab03ca0bdc1f885eb031656acb20963b174e26ec4df8bfd0f560edc0ab879917da14dc2c485d70efa504c965930f025200dc4a288bf11f22d2c19d833700a2079c08d8b7d025e58cc3f788772776212c04892ae8f3306acb098bd702ae0edc3d5818b2c7659040f283f10b3204fc9148b4b24c62f243cc93b1128a22fc19d81e72e922df2b09c5d90f56062cad581ab07f25c5c5f685890efa584ca0992cb28fa2f24094840b0d6a166c0418bf725c25d462948476ae2f06ac0f28599027e2d2c15e82b116ca5c5c5be53b18b264ec2ba7c527022d5d36b98835303c958ce0c39632ae97149c25b57498fde0f8c9508313063e08ac1bf5745a39a1b02b8bc3e32e2e5d14b9d571787c65c5aba3c60b00454afe3db83e9257d5d161899260ae2f0e94b8b56478f32107c2ae5645890a146c25c4a7b8c5a074a4a9c9532c8e591453d574388164d322fcc2e50bf2074aba0c7a9280b1624a02573f8d6e1fa2b9ecbc709d22f82b9dc3a528d5175620685d52e395ce620e91e129a2011ab99c2b116995c7627493b49a8f4954b7f41e583ca351ab55c5d72d5507960f29720a63b19ec3df41e5ae6207943bf81ab263a35ccb8e896712061efc33895a90b2616245f68bd71792527e20a8083293d4c760d5931d17f95c761df942aa63b351c0d58bfb263a56a2b11c5730b954c76b9997390a4e588cb8e838f0efe06ac5f68ba70b12175c3d592cb263a51f2b9cc1ab03ca2f5ab11d5a903ca06ac5eb973307e2062c4e089bd2e722d941f882ab2c462df2b9cc5270bb61b7c25c8113096e045c2438489090a014c20f80eb25421fbab99d71d2e661dfc1f888490f3e06ac5d38bf7076e451c1f1973785722df2b99d5a903ca06ac5eb83f110925c74b988599071e1dfc0d585eb174e2fdc3d583b702ae5cccb9b97072b295cde4a392370fd20ae45be874307c644fab99c5db09ce146c2928be32e662f22b9ac5930cea10cc29b93ccae67164c33a84332e3e4f344ae85a70b3e1faab8ec1ab10325c72b98c1a303562b72b97c4852d0546c621991b0ae5b31942e5572b8f3e17142da93c5083e190c25957298ba650a62c79428ae4f1e0c3df56b18f6e5ac2b26c229071148ce2698584a42b155c90a926083cb07946a3c1ab17250796b9085d90efe0e3c91981e503562ff20f2c1ab2e420e3c2ec877f2466062c0d195ab15ba5c745d387ab1a8e2fdc0f29303179134562948715234e10d406380cd08ee107401141e582ae0edc3d5877f0bb217ac2c9930f128a251c44188bf246e0cec3f581e50b56169c0c988f9016609e42198b7d1a2a0f8c1534d47871e1dfc2ec86b51a8e593433a947d12ae2f2415c873d0e8a157c474808316fa4a54a1f8be2ae4b087c132572396760b24525572183562feab11d6230fdd5c7e33a859312061f1c2b1928aae3b0fc45fe8b4b0fba0f7c3db92bf2e370ac45be571982420e22b8bc21f297d5c563a593c2ae271c54b8845d591ee17526a3c38f1a8d17562c485d50a8935be0ae8ef29a2b345438a871719d934566b4872519e9343e6b78d0f1a294cc63dc9330ae231edc1ef93c2ae1f1914213570d8f5651f2b12c4350a3e5892b85c2bd14f143e687c901f05fe41a26b7c2f71a1e1e0c6b747958f2a1e3c31153198b124c62b84c93116715c1e33b87beae0b1f748d783852e071abc2474d73877e4d5a68cc6752c1933763bf877d19b934466b98d111a313d362038f4cadd34c1cb7457018c8a18ec23a539b90d2217a3e3c90311c21f1c9cd8452adff1edc1f48834adfb1edc1f4940cadf708c483356f98c761a2a693c3bf076e349ab7bc923009a224ab7ad6f519ea0b2c63756f585620ae465756f38f6a20d295fc82f257e20d2b78c7b70fdd5bbe3c986e310295bb641b9222add7147c8d3564b89da02ecb2556e9902620443c68d4a91ef23b447b56838e2a5a0ab73c61f0f395b9608b84d702194f2630293c8adc709943ac8116adc3182c30e879c9ae734443c18d72adbf182c309868cadbb1614b4887bb2d471814b5156438c2618743dd9642adb7182c309868aadb33afc24e8edaadaf50d434549fb8c26101c30c840913f55b5623d875708ed5b4e069852aada316249c956cf80a60382b66ce411c320bfc74753a9808a4ea2b65c3212d9301040f056c788e21a4aa1fc51f287d5b16020968cad87183430d86ecad8350d468556bf8eda1e7430287baad7b07e40fd8061244d5aee8df8584ac3b0f1cb0e56b9907e1002779c4391de5515e3049456ad6f07040e28260ad6b49249b6567b907259eab59c7330cee31e299dc46526755ac60f8834ead5f048418882f4ad5b04841c156ab8b124adab2bc64703c11aa62e586a92cad5aa635286e8ad4f) (q (ReplayFast.packedGroup 6 0x5c1a9a7d2e902be16642f787b70a7216142189485019a1f442d38bb1263e17442c78bbb176a140c2f2890511d24d3cb258b72a90b169ca428bb0aec74e9c2f2575da4d2493ab8dc5a72e362ee2baac35325d15c6eb8d859325d2169cbaa8bb309fa538448489032eb74ec45a0575586a62e72ba6c21f1bb94de6632937900455cfe33b92f6ae73056409a817eae5f4c0c974571b8b4e5c4c5dd80cd25d25b9c2c48bb31772140ca708909120627842d392e906a62e743d585890f895c4e2d3976525d15b9e9468bb6a47b0f6c91e52458fa220dc92254e38fa220dca719604ad6b1de49f256b1a4c215742cb91d4ac0b5814417559588421572a35c5090a0634aaa09c4f11a7d4e9632291fea69f5bfc37a872527494ba62d38df8a32b0ea4a354d27852a1d7a461c557269e49822d3c5a72b291e661ed91948b4f169c0d5879880eb164c21980748b4f4ba4461867b0b2617aca098d2703562ff4a1292fd0f8a16ac2d389451106492441186f5174e055c9e68193086210cc059894b17c5349e0d58d26a827033497488c30cf6164c0d58bfd0f520efc3e289452492208c37a82b1057a2df45b283db0752087cb2d52fd8f524bf2974c0cd0356230ca09867b0b265bb49748ba716fa58ce3d592f714664b42b08c5df0dce591298cc04103b51b86370881491875cc4b0881ab1186020c2cd963325ce04a40668bfd17261ea41df931917da16243c192ad272625142d196b4a6332d2cb8d92d70bba58dc0f0808326662e4c5a595f306b626f498c83db00463194062919325d62d9442381cb20d158ce1a98d27019a4a341a9942517fa2d2c5f68ba70b12055c9818bf70cee4bdc4a2888324924db441185ab0dea1bdc0c98be301665baab12c1352c6523ee08681170a3e03aa461c1ab2e62584406688c3019a5ac41ad48c3ad622e9c2cd8083251a2fb429b858911865652063d625018e465a461c7ab02ae17acb738b7d25a2230c45f88fb128a10c497b86710cee11f42948bf6adcf4ba43cc56b1adda504ab41c21f053d58de2cd813d2e7113660af87b707be584c9e185ef0fae14e42ee85992bd616146328667088213642e55613838e070c1a7561183562f22a4fc78d27555066104956ca8272fdc1658b4a82d305a4b5853858166465a992c4352c214c660b49636a5db071c0e2837ea5c71e346a352c78a4a045a95bc797258d4ac696c831f248923de41b87d125b11e9e069871912950ede33b94190f7d063e471890a819b0edc5df92ed11ee1df42eb83b72eaa03345dd818f17624a1c20bc90912064c920c7c77d0106063ca098b9c831f166c2c4877d0bae057c0bf8b4102525c1c95892b6819b0334976975511ee15041db841717624b8c3cf8b892c262e74b9085270b121df42eb85eb0f4e23e43de8945129e4924486951b031e2ed49ab971317811e9e3d387a917821f741ef9223106a1c543a78bb509e2456a971c77d0bae17ac1a98b9d02ae1eacb9088f98b1214dc3de9319128a253c47c890d088a179220bc0cd0a4e4bb4baa83b7134e268c47b85890efa175c2a080830b364e145ce815f06a605fc3cf812925c64adca1787a70d0a2f044a387bf0ce211e43ee93ab082e5cfa9c2c77d282523de1db92ed176e0334a4f88f7076e5d545dd858f0ba64e1448489032d062e743d592891761527e292949ead070d4c5c48b410efe5c1a9c2c5e5250e139ca4f8bb091ef0334293949f270a176c8ab8539076e5d544d18b9d0b1e174c3d58bb12dce2e243bf930f285225142789249176a23dc2f684850e2a1f742e59683269606240c3805f0b02544401156e7973a1eac2e9858f2eba2d044a2894f117e492448692d111ee546c5b98bb501a65cbaa4fd229027a04fca4f56698dbe09aaa4fd25f293e59a431e96e6a70b057ca888353019a149c2ed91570a720edcbaa89a317122d042e9877f2cd22ec498e894f121a546c5da85ed090a4e14a8e919d0b965d0ea4d8c64acd316642ed9229082a020c09b84771e9a12246b95345a5c25d0c23b4de18f6e0f7c9e1834f231e0e224f0cbbb0cee2d0247bcb9d25522f02066d755076e2eccbad80cd11ee37841db85d30b1e2edcb348bbb0106166c28185e5268a241c48481290d0a240c4f0817e91ef03341db92ed11ee2ecc5db9669173a1df404194138f564b8a47bd2ed019a0edc5d983b702be174c2c78bb72cd2020c2cd817f0252504c95b88f72e9959a62e9858f176e59a45d852edaeb637861db8ad2819b0334baa4d15854a123602e81fe819b5d8c1db858f0ba637845d98b890efe03344248bbb0a06179448289071212492491b890327b24c3c5e09223173903363bf8599134e268c2e9858f019a2e743d5930f2852251427e84eb24922ec45da92a9010634545e040cd934e268c2e9858f02be5444bb3894f121a179427384fd09d62ec45da92ed010610d424680cd2ed34ccc011576796821dfc98e9765a6062ec2bb1d7632eb60edcbaa8ad317662eec2c785d306a64bee2818b41173a179433b87ab25f54b460ab83c125a15d8ebad83b72eaa2b4c5d989a3134e163c2e9859906a65d745ce8945129e492448692a90bca2f0427e84eb17622ed40418d15a6663452bb0c6450c864962bafc77f261d5d36ba685630f4e0f7c9e186f50e2a4e969d28bb4aebb0d4c09f8b41173a4bdc9d886711e1a) (ReplayFast.packedGroup 6 0x5cbe3d592d0ae431edc41a571f899a132c2b1937aae3716040cb57138e3228429c9c83b27254a7e411929f099d5c1e1e181e7213920b63ee882cadcf18f49e48690acfb003c00582f50c2207fab30c0270c4e1274b25c44f081d588e12d968cac2f03b468e8d310a1a3522357c6af04594f9e35293e6ac1f06ac5ad526ba4d6351a9f7c3a327dd4e861eb93a0a867161ca194c8f830e323a4d0c58713414eae3d993aaab13166cb0b53618302583a2f4c5e926c107d60e181f4aa6f5624a9b53cb8bd24f2a920d2ed248146860de91a0a7270f5c9d08717281a1f6c3b086d725411ac63b184ad0eb9116624386b0867712143eb95d10db614649c9833b102a192422c55eb8eb61d5425b55d98dbe148c25c551d886e11d2a89c3e32785523e133965704c152161278f72a8d75114b628814a827190c3d154098812101425d53f38f961fb29f7c7d7291d4f5629f853d05e94f363928a109a6708a40514853890a59f220bc853082e34ca429c50910a54e8641d9408a7271f843859344a697006400f840701c2137a9a2c5ed090a1464b11934a8a93163c2a453438f6e0fa4b098d46a64b147c99253158cca1eea96dc51f2cc14a0e3449282a58b1f5c9d6875910214a761e39356a5071a1c311518b8f2620528c4c4890145337e3c18cde9a5f14ec9f94d1d9a3a2a5c2878d329a5b12ec25b84850a6134762858509153d34162e9922c99ff1b6c29184b2991f0bbcb164c778e2a2122508c0d3141b146c4f2c48509c127863738814934b1e0c98745498b9e15224d0c5cf0a8923f616182c9167123e60f982a091ef148c3af47c78bda4b123c0c4210aad0cee2f684850a3254748c586d70d960cea367c8d7123917ae39285b9890a145c9df45a787c61c7222cc5ed2a3a0cee311919d25050536242851927dd033629093ee818f204c40886d50f4101d62d38bb900ea11643c080c70b4e2e245a0867b0bd62edc5ce85cf0f06055c3d588f880eb1164974833b00fa1e0406380cd00ea169c0a6812911fa04a422185270db612dcaec88f728d5053622c92e906761e040638443019a01d42d3814d177614245c489a1168105360af807d0a4e1b6c4f0814d096e171c244842d0c1a4abc177812688b31e041ad92e9067605dc06685a725d201d4063833b0b3214e403385930bbe498c2ab8779080a102c2dc89e12e921efc4d2894d0862238c22c84e70a12105c25c8a110bda1b3c3e349e18bbe4a722dcc40b0b725c844d2c5930f7e46ac22a45b9890e12142dc84050a7210c42198a0d0f8d0cee2d3833b177123f65dd8b89176e14249a1433b8f020cec1ad44178a12504a19dc075022e146c27388fd0f02031c06685df25d2169c19d8417171226865db892f8f06576c917931c882f324c647841718ed0cee2cc8b4117762ed4b8f88eb12120ad49438b730b42136c37a86f706762f0220bc783082e576a47ed74f00e91f1e0af8599083e16143d991888f03031c2c992e900ea169c06685eb251a5d543c08d1d1a8632440ab87ab0a6e19ec97b93cd128a10c421988bf1a7a4b4428d84852ea6339a3c0c7812eaa0334974928d018e169c5db8bbb0b9e4a1c484890313c91e062d392e9019a4a3403a8bb70b9e5d545ce81570f02341436d80c70bbe17ac5a0867b11f21de49d6433b8fa25bfa063c8fd018e01d4697852525d2020c19d85a70f8d23f62d38bb925d234bc041859b02be05fc09480c72e260cec2d38b8917762edc1db8b40818f4ba469780830b360d4c06680750a4a5c4c19d85a70bd65b9c5dd8b9d1772173c0ab80c702521eac2c4853717762d044f0973f279a251c21886852741031e2c489a31772020c2cd8353173a5ce429295e92c2e4b845a084772e7e10644a78023121a031caed84f71769214e27b8d2c8f8f166c2f58b89173a2edc5dc878302ae1eac2c485cf2726214c094867126891e063e8883725610cee97480750b320cec69780830a4a497c20a931486774ba4066928d06b6169c9748075019a177c29386db02be54442cc8d2f010610549998477096612244d18f4c851310ec2c240758b4e2ee42d38bb325b601d467f85a72ce22eda03ac5a717661f1c9748599019a177467f85a709fa174496d93d51a0a163c2f289091206241492488bf11062f045ce89a513420f1491f8157261e208c19d85ab0b521f3c3e6971f0f0219640c9807511fa0a2449753d58b1e174467f84fd0bca4ba42d380cd0f8e24243e889030b321774221858f173a1eac98792890ef22eec41b93d4a5b7169cb8d8b8893cb5d6c5ce47c78b4e2ecc2e885a725d233fc06687c717821ea427e858f0bca242448197210f891f1e2ee859902be14e42f787b72bd6161421889e51766163c27e85d10bca1f1c48449e58fa216642ee84430cea19ec4f28c93106e4b6c9ea47c78b321f1a67fc5a719fe2ee29cac6f7272a4a529a7d4350d1933fe67f934f1a5d51ae5db8bc117121e0ca17534f8b4e2ecc2d3972f0ba2163c5e089e117761ea42819426a5f71744a894d2f8b4e2ec267fc5a71772169c9748cff01062ec267fccff1a5d0ede2c785cf0f060eda697c5a7176533fe67f94850b4e17442c792fb177533feb8d94850ba2169c9a78cff2e36169c5dd850325d2166c97381290b4e34bc9a18b889a5f169c5db4cff8b1e33fc6468d331a5e51ac3c185e5245e))) (q (ReplayFast.packedGroup 6 0x163c3d485a90b422582994c77d0f524ca2beac7390e823b429bdd51b0dfe2414474924926f6136abe9c5df0dce5ea28f0c0cf262e478408657d186f64dcabe7c3e103395f362ee85ca8303056c4698181255d5f2e1de92fa9ae7171c2db8d72a75f177c37393aeaf93135c396534f8c824d3a195c64b06555f1e5a98b3b078e0f0c58d9235167d592e315964aaf1b06143ee83e50709557632c869d050e5e324a1c857116a46dc2fd89428cff07b4aae867ea1ab1ea44114f1fa1aa113c78f57c58cf61ea4641543b877a1bfc3d4943aade707ec6f496f2ad3318ec37455e387da037c41a85c50b9213942c0819ea5571ea462f51c98bae1df49554d7d8fc607926b8c0d5052252326a7c05d051a07e262fc7832da130b662a8c2c98af071c0e2838889eb46ac27a4c3182b6065a4a9c95316b630c464982c714ed30c615f82c1153d30be62a8c2e985b30b461849ff93fa27fa62acc5718be1e1462a4c578efe1e0c62b4d45a39202ba616c77d185934462f795e29a0705748ed425584aa18cc70e4d01ad324d9251ccd011a9e35143c28d0293ff28944ff8785147133ce0e181c50545337e6888d7d1a2e1e146b84cdd99ba337c67946a98bde209435457c38f524ab2be0c183032d5a86b509170af7f01ec040968780463194b43470b8e164efa9e7c077010605d49e7520dad7a0d2490657bd8c660954a9f470384f61c0abddc15b26a55ee64749249252a158c40e57b7844a008abdac03b02955ece33d84f119054e063e59380af630614bd85363a6c6188abd8c3e123255ebe03181fcaf5b0a743b157abae3e2412bd4c7d70752204abd3c2e707115e968f088c2af47059c0cc53df88064f7abd0c3cb045924fe49f8942aaaf17dc2ff9556af3f20a414e872caf3b0a3433191b2af3718fc216579988ca109abcbc22f0dd9575e2618510a1eb15c41a480608bf322848e088b70bf1415e34d821ca0371b7c25b406198f607fc0308584a0270f2cb9d4eb388da5e2a0e8c2031d660742806d35307dd08f611e890e9fff196410191ee9b4f575c54e43098efa5ca217cc2f92b52369c52842f9ab562c92128c25b2a810906184824104a20c1c17c90129fef29347facb9303522c82184cff506124194181905086130bec18490569feb3fd47fb82fd1ffd0946120900d0602406a120c30b060a0bfc87a423f84a208fc12b82411edd5e5639c8ce08e6f1cdc670447382fa11cc0464009801221ec098446f88de1a4abc9c76905c5410e016904300e15e4600a800d03fa08840ef578f9136229cbc6c1ed000a086abc5c63f0d215e262cd8f4d004601ec23b5787825250ca1ecc3d929315e1606885212d9106060858181032d5a9e0ae80c9032d4da6041859b0bb6105491485252c6e11dc09b93691e99586e276961a91b7150c3b488da825f046c097561dac3a5a9c80082fb20b15a9e18282f920295876833901d05fe43daaf9cf39089e4492ac4c43708f50c6618c917a981b18f43ce48fb8e7a1d048b94439810630341ab9291074210e420083cb021a5104a1388faa8830034af9443988720e841ab8c0d07fa0dfc112821f2c3a509e00580170296562221cc3a106aa0d5c6068083258e166c21c958902fe056417a86090c22509c8fd96a723fd10e60418c0d06ae045c28f810d26060e849488355258e166c090917b0c121844346944108f610e40a5800d0082564c075539589da4e52ba8d6a31a155b062e785d117a95a9e00695932c3b020c94888faabe7026ca4754278106166c2c094a12ea21a32606d427010630341ab89990742187c0e281c10c1a098c36e879d0382070c0e3898b12621d549395427981a07040e186150c1a020c346893113153036af98c0ca087410c0dc4c8b8f5253e2644c6710f89320e2c7942698335af40fd86631b2130360419333258e166c981810d181a0d5c60c83a1291e026c7a68c1d04d61a94374841b2d46342c23d4c1da3f60784320847a9833020c2cd841d2a2204f42ad96a72941304e3bf9728981b020c08b851f09ce04349819333258e166c96b85dd2c6e52b494683ad01664ccc29c835503c209ac130809b25222524011815d00ba5b046068b4f2d36320c6058c13183a306460a83c32c35320e5a983c5168e2d34b0d8b44981b2eac6448c83190a319c606961d19155b066ca96c112615e0e1f28185270e3c2c2c19535033d54b6315844f00e654b420747bd8b1e19d4943922f0f7925764ae978192065012ba3c1c12e8e07828a1d0a10416082410191431e7a41a4b59c03d1a0f19040f0480b8a7e14e40a547f990161fe263cd6b318f219ec683577f8e7e1cf48ae564f8b3204f4b2756c982b6234c0cb811503024aba195c32b2d915df6025802701de01c2bb3c62b1246103c46b8894a90b5d9ca4253ed813a4fb2bbdc1850fba499ca9a8384a99f533ca8a8165033d4aee2cc92baaef34f547465777819e4b22b8fc8e924925c7aa62c5990bb6531493146a18d4a1a841c2577589ba138421e80e0aee700bc053577186465a12bb7c2112a7d5db604980aaaed7013c13c81ec9ff3015c0454f659eca3fe47af80371eed3fe601780331ff15d9e1248245048e3ecaa42d767049a5212bb3cf7d04964182bb2c54306163432badd227279d5d561ff8362aea70ea4a3d5749823e050a3d1c5390a7a1e8ab9cc3f100e9) (q (ReplayFast.packedGroup 6 0x57843bc8a2324ee15c44fe9763305927f61e694a324ee15c4c188671246a06142c784050c26182c4fe839f0d1a518441e883b2bd6282c3d487c5129e2434b478a1d0efa2882c18c405080e11d4085847a93fb187401082f513fa1f5c1d18382b05b609c2cb96d09447288c4c155e1abc2609c2cb96d1073e165c1e68405004248d4b70d6e12ec70e7c202855b24b20c4495c56e1adc20c942ab56e1a4024ae2b68c405002600840a196e10ab557864e489b5130626e493b8571246a101420385cf133e1eacb6894292bc2139c27b84eb133611d44e289af073e57aca304d2f9312269cbb18d2f0be260640ad8599246a590ac13c5dd2ff95d8ebb18d2f139226d400986190c3a008400f86130c160064c1688430f3627544e895b50efa609c13686ff0e6245dac17c6ff077a208ac16c9a7081214ecb0197631a5e27544d789c90f5226d4be598278ae258544cb57639a5e17c44d392352c86056cc0c4d2f830a1014203801f00320f943ee8d2f0b9a609c947819b0ae2160c059938924ce1fbc42486f50ea603943a7874b08ea5d2c266c9c90b1e133450b9762b0570f940c293910fdd609e204853b2c0626bc1f294a3136a27242c7968f120a23a427580b328de1bd450ad82724cd13364da8a1728de13342198a14b0534e24c13c583251d4a562e787832851158e1de91c88ac313ac2e885610ac617949d39294b04b020c23d58238e9a1d2c0788fcab043262494889a6903b1bdc3d7881ca90306ac4d34fe78a86406251dc185290128b637f83c31fcd288e0d78972941728ac3be8a3a861328ec5058a2d144628ac3d584eb0611607e8618245208d6076a7095db1439606e0d9897cb03306c44c1575982aa5d62c0bc15b2c8560560678c3092eb06ac0d98974ad93433411b9136a037149c80d51578bb6455a822c53b080e166468849dd8356277247ac58711e9276e78a89da84a706944c4423f84a608fa7bad6c9208a08d47ba58138b922032c06c1b314b15ff63eb8d2f8be2061469757b98b326032bd5c5c10b761612bd3c5af0b6250d2985c58d26155dee03f8116ad93091c1188f928e0f1a94aa447058e0a17ec383566b8bba4962b0dc3a307421bbaa7ec6d92cd5508e3218622864f010419381daa13f18a42278f48a13b1a6ca95495d92ba1f9a84dc32104c142165ba8b77081a2dea677c7852865336619194fd03bd27be28484f119dd1a869a289ef16720cbc13683cd2fee586cb6482b50d4220ec5b346a183ce0ad41ff909504da061493b94a30966030ca1182dd266a0ccc84f88c10fca259c84d93550d423364116874b210a09d484e54078cee501ab64d61b079a0ffcb6494a324f25deab64c3c316d9586e948832f28c20e7c1af49f3807a022a4f7c3cd13de0ffc97649efa4f2070c59c932d27120f34a3089ef13e60e7c1e19142a80f13dc64152d98bbe1f1a265c433280d12ce5b684b316d6132c5ad92d930260f0c9a2d32d16a94b6699687d7246a061493b83cd0746528c5ac8577070a02cc06880c30f5e1abc5b0961b2c062d7a265c4cb07720ef45ac977716a9132e2598b65246a2d649968b5524421be44b488ed03622b2cbdd80b301a22d8427b84cd0996157c2d485a128614aae37b97b88d4f13dc37b97aa89675e9c5b58b6516ce60542598acb24ee5ff2259c6a7302a26444c992ab16c6544498b84b3256348d41ad44b38db6177c41e83fb0966204a955c9911326149c97c86a716ae2da45b686db0bbe15049558b5b107a5b243b284b325b21d84068863d0cba1e8430b8730a5571e0c2e789911326149c97c8b550f52163c1de92ab0f8204a44a292ff24922d74411936d26f61bd43e48b61030a4d12353c6a7107a2d6cc0085271322264c97c8b5505622ce2353c99113264ac4259c5270db6177c2e287d309661d943b0863f0d4d60560ad8acb27de5ff2bd3d7a716d14bee1e192faaf4f5e9cc09d23516b160460cb85c724c95e9e3d58b6516da2d7c9968b5507864bec5b080d12f76528c56583cd2ff95c764b488ed2e39336e3d787ab19b5533621984f30dee53349ba521f804e487a397d2c9030a5c443ee872f2a6a5e9c1d8580f8b8e12cac06c13f0ab5602e9488b5ab0131ebcbe5575b82b65852867c0df26553f962c4877d2e193f767ee827304fa433a7eecfe504e23f72a21d4d1288547de8fb975aa8eb14fca3a580788e214ca8c3d1870711502e2ef940a86331dc418c4329865253cac02c1551511592e016964ab007149425c580183622b2abffc3451bd15ff60d88b5aaff70e8caef57f983f637a43358832afef07ecae281f90c26002c23f57f58a3a4efabf9c63d0f365fc63088690afdf04b42a457eda9ce53cc4075501a9e653540ed51b78c761d24375473b892e5402142c285009e46dc05e887511311b3e315844b0e76103c367867caeeb5dd407357678b324962aafc20d0cae113c01686312ece248c35c955e9e9300dc7a441ef809a195c10681eeafd701540ba8084ab47046cad157e982ee0d8abf3c03f27a55f9652f80a517b55f8e526877f14c15f8630b86f08f13150c01b811b0ed20c0c3c457dfa38a156abeec6f510455f6e31c84110e3f1c7c0dc54d5808a5352a36c83d075a51b2becc9550b924e32bebd3590b095eaebd595daaa4f163c27897d72a4e23a4476890512d217942d1936cafaf) (ReplayFast.packedGroup 6 0x72473380110d06380c29c90231cda18e401c85671cde11c408582650a2a378c3d186630cba39dc7218e75061607422b3c0110d06380c6dd8539204639b42df85b109ce125c25a856717aa0c7cc1c46838a7214fc0bb803b028919562a1885b1e9213f45f64567802214e48118e6d2ede5d9473b4535820236ea0a9c443011900466cb802b1cce08bc1079843110e22444448857120222ac2b38e6f020e004473a873f099e0b54721826d04fe39acadc8e710c5a1144abf40119b2e159c73781070056083cc21888911562244480888f11e2218c733822f1b0614d40088e710e8a11440a9865385b606c403940119b2e159c73781070056083cc21888f10c614e432e865327c2070c0088e43009a01c4221844d2f3639b2329ce67039209922b3cd970d06110c32a8e710ca6365c34186551ce2110c015820f3086221c42b8e75099e159c72180f30cc6378c28a881b0e7239ca341cd970056083cc21888f10c6399c0e498371bc636ec13280fb00e2013472186831ce223ae31d87572409206e73884e71b2e00ac1079843110e215c2e085391cea133c7218e790cc601746c581fd0eb632b41a296ff195e32d465985cf1cd6206c64146839cce08bc0e48dbb04ca4f6c73a873d294d195673381c9308a0992329c7510d25159e015820f30862224455888710ae399c11784cf1c86198c28a8e730e720b5413682812366378a28ac63b0eae1a3a267c27b2831054e083820f005618b43a28451306e1a04341851300e201cc28a86510caa194c2ca848302a6159c47584ceb08b14e4221844f1cda12b4b8758439cce08bc8bc81cd0c6e18b417b8e772ede39c2c20c65d27c133262a1849d19915ed629c853f063a5ed2680c7fb1a0160fe29e85390f411e8e18f87a2b07b0f841c4576f8a7a14e4bb74e679cce091c6dd583b868a0a92733cb391cce39e41ff8b5b0422080c1078e711c86365c610834507ee39aa733d83b1ce208447338245167160ee73382453076390c1018b38b077399c12285c30b822ce41078d9718420d141c253e18a7a14ec31d93e0b073150c73b5837809603cc03847a390121e8ab49c7e516d514462b496928703103c1c08510b06b226443a80beb06708cc7d9504bb066091c1278235209560ce7b78f7d04623e627b7c23704923dbac18c247049e38d23d1c6430f4560b630286070e51607624d8eba9aab142c2878d54afff42dc8b8820d1ead5fee00c801f01c15f7e2bf882b09b95f6ebed8fc52292126c8a857dbafb6458424b8fd6afb7125424e8fcaaedf18f43d051df912e249a1bcc5f704390a1e34e82872ada477c10d437786f20ddaaf2c02701fa01c27a7c7b31e9d50de5dc81ad835a2b740d98a3ca7bb06149ee53778ba6163ca1b9376873b0e740e950f58b0643d22d3c7dd0b4d09560188254a72757949c9552d805a54b246dc30311b50cee2ef833aa597175c96554878072521aaf1c29d2bc5278e11989e2aec71494bbd47898c6a1e22baac83d2ff55cee01c97daae0b0c7cbaa51a1848e5dba47ac5d111e9090e12191a0882718e420955ef846e57ba459c25b1165568e14c97fea36f0c0cad1470b8d3e46da245c48b0e153d2631a8f489ff300f47fc4c0d8eda30329a5c4092695527e3ef949e82d30fa40b449fb93f6021ab81c03d2ee1028605097028d5f028435755e5abca021aaf3d5e7010d360614691b30c1e5522679ccf31b0115562ee8554943716ccb82433b94360cea6f0c7dd1bc1596e1ed965aa597162496552c5874e4b12b98c595252d46be0c491aea3431a6c8d049a58b12269267fc5df19fd4d2e9a58086a93f1ecca4f523d8f7248f2209c03908255b860ad9511262d4eae3ef93aaada30ca4bef54878c72521c0dc563f80820c840ed429b85365542af8c63322f157be13980990bc5578e41497c8abc329840d78bfaab032fdc56f94cd835e29729c0cb93264f2b3c0d78a4c883b107420c85e0a0db0bfc181907e8f03176c3c05039a072080c105906ca07342a41089038a06717c42e58577033137e6352889c9a5f40cc8004a2389d62aca510c1c5001a007c04d847e943b166c040817e942f291c56481af1695283e8bc85f52ed527f659e81e7170d27de4fb97311bf127de5928ac703622cba4fac609264d278e13a9580936b0f3406894a292f30ef49c049778e4a578a266c7d1106e20c20f2c07503ca25e2043c9c112ee13344e889e3135e17644da8087139213acaf789f5133710143bc877f0efa266cbdc89b893c7021caf78977099a27444e085d3139226d40098021003e00648ab95b50efa278caf489ab09e227d61aa94290f56267a4f1d5f1010d133626689a692ef13340438f152902283a266d63f010d0f6603a82f8810f021c4e043098efa52ea100c8eb12ce5332043c9891a5e4a441e694a3040248d44fe801f003203940098019010e184c305835f03fe1a444bb8931061e5cec0ef4201a46a0d7c1e6839f080227f400c8013079a022c30586130d22528c0598a1d07b248d40c29463040249e420284cd10760c2480d81df1262263a184c9c90b1e26d450b8309303a1ea448289092e3e240c37f87c513c619ec4fa44cd8c32184c41f872b27850f660c29463136a102429d960307b24d6cb60883d13ee133250ed2770ae248d41e684050042609cb68839f2dc127f64e489b5079a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c7178255093a03ec75b90231b45339617b82350b6208542fc82670b7e12e45af82e50b820c3c189881516d6339476387e51d9133960178235012e040c24d97731c6a21ac8e08a7a8bf30b940e382e7046a025c17b98410bf23b14187802f1c5e21f453d45f985ca0b9c08181c7308200bc11a809705ee029c43591c10bf23a6453d830f1c4917e604b802f020608d4053886b23820bdc4b185f919ca1d145b3874b14f60c3c71f4ce5838e610417b8eb1061e38c40e682032b46394a2fcc2151bb90b9617382e5046a025c10a853d0a7638142fc8ce51d02040cbb991cb115e365c34f8dbb04c2075c0e08623308219a47418e470e8a09bc10582d49b77264474698410e963a0c3a28b669b2f3a042df85b11d0e099c6c1c4b924a1339617282f71c0a0b9c2fc8e7b12c639f40178235012e03fcbb9886b10ce22d46728e872bde37947468d0d89ae1d4cbcf4ce5a38e4704702821505ee1d346728d0d0a4a12442568e7f10b63a2c3218d831d0618ac0e983231c45360e3a691b49a1b08546868e833082070413096c29a1b225c8e082f71a1a29ec7114d0d8d3e14f429d81c10c8e188c3348e4704de082c0e88b3b053a3792672c69f0a7a14ec524896f04c2075cc208623148e3a0c334820b1c8d17e60178235012e21f466142e785ca08d404b82e71d1217e47024a3f805e28fa173c30f046a025c1738dfd1c7217e601785f885cf085417382f705ca33941868261046a14e41898d0d1b06080c108820f1cba394c6c9902316c6150c7274d8385ee08d404b954d110e22d40a48e5904de085a672c235012e3a247238e230292080cade42e79a1a0b9c1728235012e0bdc0178d83061e0c4c1868ea11c4a3a8c0a4863719c90c5618b83151d45360e11a80971d1239ec0a488a12382330e17b831b063e388c6618e8a85cf0fe41734d0d85ca08d404b82f71c0a384c0a4830f062622846fe8e15238237ca661c63703a532d61878dfc85cf0e2c10a82f70b8617048c0838705ce09b413a82732b8a37da463c8c719410b9617285c3071617049664cb3919632861fc839490fb21f44474a958a7a14ec9f14a318cb207aa46fc69d02921cf432888a711a21c0245bc20b1c6122ae1fe8ea68bf328fc0a442e5846a025c17285f911560c6c1918e071c923a8c13791b71462085a455ce1b1c4a37f4137831f042e38f445088b7236d17e611a809705ee072401885f9023622aa172c2e5046a025c17b88ab005e046c2fc88df1c4a228418f88b7148746dc71e48df842e50741368ddb2aa2052471c45f9aaae17e410e48ab846a025c17b8e071bfa0c7c0188e150c6e074c44388b511be052470942e585ca0c6c70342e5846a025c01788ab023600bc11a809705ee0b942ff821d147f21f4452492d8636366a46fc8b510aa087410b941d0bfe09bc17082e5065e046c6ec85f31bfd22ae45d887da396480a40dc53d0a7218f43ff879a8d0716c420585bf097614e46d48cc91b19159e13a9538829309d4ac140118022387c2b381490d060c6cb5946838022387c0a4803d0ace16fc29e85390a7e16c473886831cda36ecb818e772f6a0c6c70196570a8639cc25d849d1942343410583031c86399419f82f48d0714e40088e1f23a2052423393a90ace16fc2d884b904be0c6c99b41498ace004470f85bf0a7a14e42d88d97063605240b5881b1ce21a0c109825f1b7639cc07d874110fa39b49d491d10972148c2928cd5157e2a5452c87831ced21f624e952c9037004470f85670636206c6cb41498022387c2b3831b1b2e052440dc6411036341c73b927b23f65b2c0128dbb045e097c7368e0301f639cc24e885b10f7237c43880b08293004470f85670636365c73882131b7603ec341822f04be39cc3138741029239b42279661093a237449489212a5e1a020a4c0111c3e16fc29c853f0b624ea48e880450972052429185251c06290c54a812d14b11a0e73880111c3e159c18d8d970ae615a499b8e6d08f6113c43d87a32d8a39dc3418e0290f739b46dd85bf0b6239cc25d824f19851a0e6cb80111c3e159c18d93371cda113c10985390a86326232ad1f91259159e2e185670022387c2e095548acf170c2e0853d0a7e0e141c3833d05e904ce22191d0802304cc7018683002110a6b1d89a283a3195cbb54133826639dc0e48e6704c21e8c1324133806a0744738862d0022399c11781c90a720c2c0e9888f2396237409980ed0852042c6dd82651cde19540588e6d092214d601f93a48853399c117803503a239c4316830b03a6223c8e58de31c5636ea099ce67045e00d40e88e710c5a0c2c0e981331cda10a429a8e4303a239c4008803f1122240473381c90a72159c216844308ce081c3a28e6e8acf19141324535802200fc02b808908ce39bc29a853b0a7e004401f81c300ae008c0488e67045e0744738862d03a6223c8e580ab1b7510a6008803f0a72124421493a508ce39cc737849b1b75081e31682070cae1a02099ce67045e00d40e88e710c5a0c2c0e9888f11ba223443d80110a8604ca28ac30d04c107460088e67045e14e48118e6d007218e40e885671c06145440d8e770a860c2c0e9888f11ba21f4099cf49088602340b5813290370c7cbb7456783a200442e1857702ee00ec04295fb00ae390c0cb8203147d145673381c904c1074673381c904c2) (q (ReplayFast.packedGroup 6 0xa6c1ce88b705ee231c3f1839b11924704aa68e2906ea0cb43fd8e3e918f2a041f888c695031cec302887d042a00440e29535074a09acc208dbb045e0a6c1ce88b705ee14f429c839511924704aa68e2906ea1e6c19648b7840622da463c73b10fa36ec10a80112a6a08bc1d2826b038a610414d839d05ee231c10181cd10da3c9a463ce3f1bc638a2436c64f039a2244480886d09225a8c399874b0e9a1c4476b8ecb2c7a081a436c88f2396221c42b80af0162001415b81ec8e77085400881c52a6a21f41d2826b30820a54355853d0a7615cc2b4862329fa2a5437286451b8e0cb426b83752e023abc7588ead0e8a1cea1cec2f7073a386c2fec1cd196622321cec29b118d0b9e43e8215002217f41c5824b05ce0e744368ddb1bbe083c334828f2b823622436c87d1b76085400882f7012603c479d886b238221b41358a811c36095472b486d838a61044368a950cd2231e70d82111ca521b617b832d14f6386c19f9398873b0b9c125838b10fa36ec10a80110d56071417b853d0a760e7479d886b10da4704465954d1c3619a4540862304d6190c1ca832d07e60dd4714439d87161aac0e282f70a7a14ec6ed8ddf039a19a4540888d0c4609ac4658643072a0cb41f983751bd50b9e125838b10fa36ec10a80110d56071417b85c10b62231c10181cd111e472c79d839d30820b9c13588151bea5a4c6fd439d90fa36ec12582150022071435588c704060bdc0e6888f23963cec1c5853d0a7237c4316956704d60e743f18b49169e1df4b408dfa9bc71d2c79f439d85ee0fe41ce48c78496376c79d886b112e231c7188d1b84160742463c38b0b8216c4c2082e704d6205471a96931c7917f643e8dbb042a004429c88c7045e346c0dd8de31bb638941868e23012603c4027825d023638d42fe82090416363c71890231c5a100c24e926c8bfb024c2fe88671c5517f602781bb10ae212c2fe976a9bc708bc17b8203039a223c8e58f3b074a379a68dc8c710fa085400883a5038a39241358669051e2a54196833f03f5231e43e8dbb042a00444638d1b1502392268dc2f7061a0c7c5408e5d1c8e386c1239560950319a414793f7002a07f2463c87d1b76085400881c50b7e14e42d888c7040608241058e251c62363c18f9841204638f4c188de31c69231e35581c505ee231c5408e251a36379a540c2f70b7e14f429d85390b620c7c5408d1b1c7a38c432e98410c4660c471a863f1bc712ec6648e2c9a37091c675c1cd19d6223a540c31f061a0bdc68d48c785ee195c463830d063e2a0468dcddb1bca37ec12381cd110e21548db4a81999a195cbb58895111212f48d089639486388a463ce251bce091c0e691f52ed521f610a80110d5607144b1830f06460c6c6f195a310fa39ec7518e071d3239241058657118e379cbb58895097a46da463c02f038a1aac4b18e990a7614e429f809b2a6a075401191b70092014c45d892d11ba218c07d909f026701c40998e9290fb378c2d8831b0646085400881c50d56258c2e0824b1a36231c7078e15041621f4a9a825b1c222054aa9487d838a1aac4b18e0f0cae082c1498dd910fa03c413c91ef04b62a0439987452a16385c706851b1052558a463c24b05260c6c191830f038a1aac4b18539118e380c70e8b5516c609e42a191c51bdd38762e085b104b6205470e820b1d9e37c43f282791705387659d8b5104f21f946fa4e039bf63b4c13c820b1675231e0e286ab12c60bdc2e085bf0b6254d412d8815118e3b6c769874104162d34773875309723b2424d8b44918f231c7418e870416554a463c24b236e21544634d1b8496378cad1821500220c8c18782f71cba37fc7238e032a6a096c72b91b70fca346a701c24b005e39747238ddf236e3cec6f9d1cb1175378e18d830f0b8617041c149638a7a14ec32e86410c4521f66ec8e0f1c2203c43a095308bf3384424e8e0a8a2b091c1258e2485cf14f429d93e885cb0e945ad423d8d3e190c3fd86ea842b17e417282e7046a085411e8515061a0c3c1308b670ea638fa28ac2e5061a08546ee82e5047a32d42fc82e7046a1ccc04b82f7061e37cc7128e3f2ee6258c4338e29116a578ca0e8dda847b0b941738235012e0bdc0188de30a2a08f41898df31c2a18dc70e423d8062071c11a809705ee0c4c43e98411be65dcc43591c1047a074c31b8eda9be70b3459c487d862608d4018809705ee21f453dca7b03a618dc769451583920b9410a85149bc70b941868de3039217e41738235042a09845b3874d0ea63b726f1c031046a025c17b863303a6221c45a90568bf30b9418685f89b7700c40178dfc9b2f14e42b985691b75333631686291c7917e617281c705ce08d404b85bf0a7a14ec2d885f91c1a040c6cb869f3082383c3a28ccd092212d432286230c9e19a46ff826f04160b54a9988ad000255ba666c2e5038e0b9c2fc8d973082383411a82150a7215cc2b48ccd092e382c6ddd3a52e1e00fc23e4ccd9c1a071cc208e0f0e8a3774666874b1c2d365e70685b1046a08542df82671b063842672c6270d8117e62d885bf0bf212e410a8267046a2d7c6728e9709363a72672c2350b6208542fc82670b7e12e45af82e505ee33941878d969b47125cc0e4d97805e08d404b85391b2e040c24b849b2ee638d475d8ecf10d6408c8e08da9041e07326cbc5391d8a) (ReplayFast.packedGroup 6 0x37fc017863903a6223c46e8539081e216c2218e5d063e5fcc349944d0db62d7a12ac7390d32127436041f585ce085400882f70a721cec017868303ea0fccbce8663073660c432a820f04aa3084811832f098a243c425888f1bee3af48e5809301e2127405544c585ee3aec186831f0c723a1c2628eda909714e481182f70c66243c39c8699111e22448e5892b0d8212747158dee84ab0bdc6c48da9012603c412a46558cc60e6cc18979d005e38e46ed8655111e22ec186831f1486330a1cdc1c50a7a14ec1cd465581e2024c01781c50a7a14ec8e588dd0caa38b43c3885b015638f4c1886430d4a188a3c3c491092e12747178e350eae1a9412e92168cab21d48e5828101e2024c0e2853d0a7614e4811863f1b1e188c02586a5017e60c426180ab1c5e1244bcc43f383ea1a0c39d82e7042a004417b886d07e608bc1239831057e0b046c08e391c62376c186831f1c4638f4666811b0ed2212cbc988bb117a237447888590f0e38b4322865490971da46ed8e3900ae0cbc0ff8605236e22ec45e88dd11e2216432a8e2d0f0f3d242a1867b0f0d195629c803f085a4e9422184670922575c71743f38d0621b402b81f50e7600bc10a8011038a0bdc29e853b07e657040ff828d065e195431186251096376c186831f1c4638f408d979319f222ea425c2f70422074c443830d063e21547418c2b1da51956341886d07e6570410a822b00210fce341886d03ea1cec173821500220fcc71c865503e60d14714827f074a2d5232ac5c30b8215d42bb8d4f2b760a2c41a8e29033e32ca1f9c02f05ee0844186831f1d0629ec769811b110e223c42a91cb2f263cec1978d4f1be107d6341873b05ce085400882f70a2a212c3028663152a21b401785c10aea19546a795bb04da0a2c41a81f51c7238c46ed8e290e7a03c479d83f3237907d62bb8d4f0b8656ec145819f0a7a14fc1088df11d623cec4fc886b03ea470401f81d30c723ae254ace2504223a6232ac32f152a0cfc1a28e230caa38a254ac32f04220cfc1a28e831d6219561f9865490db21b4108820f1b4921b66c782131c61212e34182e7109657040fd8a95196a0d144364cb587e6332465a8e389993083c6d58cb586a209fc5b9484b8d0614542e182e7042a00442e085750aee0a341458835033e212c0ff805710da32ce10f89f8952b2a5471249f996b22db41e28b1c90db38a41078d9e909715dc10a8011051a170c145819f0d064af44fc82f706a60d44425824b10d9212e712884b152b083c6cd49f9838a14f429d8223284609aa436cacb1cbe2d6a425c5391c4a379c1238211012603c474c90231d2618e4ab246838e76085400881c50b7e14e42d8886d118e27e434195c119660884bc891c50c9612ec18d8e9d1d463a4c1278cc88d0727e410a801110da231c191884b1b3636a46d68259049e47143418da0909727e41918215002221b4463873b04260c6c0178e9d1d463a64187979d150239ec6f38e93037e046c049804b0806150c42588d5126527e610a801110da1cec17389f90646092c1c588c7038a170429e853b0b62205454a86232f2232cc6d58da91b5a21f43f2822323662e0c1408d88996714ec29f803d2ae52a562d885c1071620542df85390c9a075c25d8b6316d62d7cb6c85430fca3aea4fcc8c704260c8c125802f13f23b4c187979d15023a2c6fd8ebf037e046c049804b1e76100c90549f98b6217041c5881501f627e4bce8a810a720c3c54a8e871cfe1f9472d4a9581f6019c0178539037e046c54a8543021a296254ac24b1d7637bc3f2809300963cec4e7920a950316fc29c85b12752474423284b893f314e47688ecf061e1ce43f28e830f1230045308eb90ebe149c9d448c7838a14f429d86a50c8e188a436c73b05ce085400885390c9e198c43682131da20c3c191831b1d063b4c74c81bf0ed2092c455825b238a2d8c2a18eb891573a6476985c10b62205476787390d321f9431786bf139e2442436c6630e760b9c10a80110b8216c44368dab1b4a24b41c5824b061e0c8c6cc8dad037e1da443e825b1b5220543f289cf1e9521f629c91c516c6150c6d0486d8c0a085400881c50a7614fc01e80572f6e077a39dc2e7042a00440e282f70b8214ec29f85b11c261cec0e4886d0c0a198c7078213196a3634191831b1c0a00f402b8e151c0e06fc3b481df0046092c12d809b0442384440a8dd90fca0a044fc8f4a90db0bdc10a80110e7607142e0853d0a7616c44368d8d0426383c191831b0c823854703862304961a9470888150fca089c5b5486d838a14ec29f803d2b82015c11480228e77071429e853b0a7236ec6fe82470422083c7078d8d2f3a198c8118dd91c16024c078863903a6223c8e580ab0bf20e6e35292f085cf0854008887d05ce37f41cd8203041e37fc6c685fd8cd20e7614795c0873721f46dd82e71bfa091c1cd8dd905ee33aa1cdc87d05ce37f41238dbb042a004417b953505360e946ff8e07040617f2173c87d1b76085400881c505ee0b9ca9a822f074a09acc20829b0736392471288b7073a0fdc748873b06ea0cb475387fb10d90e760e29535074a09acc2082951c9222dc5a08b3b04ee22ac748439b842a00440e2887d05ce54d41d2826b0536610411782951b760e7445b839b04ee2cea1cdc87d042a00440e29535074a09acc208dbb045e))) (q (ReplayFast.packedGroup 6 0x17cc84c4215a3f6155a0fac1b314c103661f080d882670854008813306ce0b9a099c2e705ee07d40998dbb062a0e6c0e6888710aa085400883a5073e0dac5ad831f07ee382473e91b71d690b9e2fc8133042a004434a82e706ea14f429c832d0c8612f2173c2f703ea04cc6dd83150736073444688cb05ce328474842e785ee07d40998dbb062a0e6c0e6888d11960b9c29d827f10a23a8239dcc75078a302a29dc215002207d418a853a8d2b07d4099831504d62ce232ac0fb016117e62fc82f703ea04cc6dd83150736073444688cb19423a9a301c80926c917e618a81f5074a2ce21d7c27b14610e6e0998e3f02660b9c71c839b1c621cf40fa83af074a09ac5a687590dbe38bc6cb8b45092e38b21d7c31503ea2ce21cdc133062a0e6c1738e391c6a1ce42fc8dbb0a72180c5b38bef075e300471f881b1c7a1df45ff46039c721a6439c8e3f10361d6c71e8e2f0c5e040c24d9745016117e671a85bf0b6209ac71f8b670eb6360c717439b82660b9c71c831503ea0854008839b0cc6386c13d853b9672087c59d44bd8ff61e6a18ac13303ea0b9c10a8011045e091cc1885151bfa38e418a84bd0a7638b225ec39b0cc6386c29c90231b1e133c44a84bd061a0c7c4b1453b873618ec352840b0f0e14ec30186ea8a7716fc2b985b10eae1a1c26e8e2f096a328c64f84f1192d0c5610a8011026660c435282e7048e38e46fe8515045e07d40e285bf0a7a14ec2b985750b6238c439e83150d2a188c32a866f096a36042fc8ddb01e20a04638852714e91a561238133042a004417381f5045e60c428a83151c5a37f429c86431c7a150c5a445f9862a38b471c8e310e7a1a940e285c10b7e14f429d85390ae615d46c0828b09ca376c41a85f90c46190c71e8543195a329426186951c5d17e62bb8d810b860a2c0cf8e291bb61a9430281f30bf2130c71783a70dd61a563ac8e3e8cab1a943788603900638fa18ac6a51c7207142e185c10b7e14f429d85730aea15dc32286230cde36042728ddb05020c540f9828b106a38a40cf85f9098638bc25683a70de117e66428cab078a305218acd811bb614e44898c6d274a130c2568e2e826707d45a7831b026607d417382150022170c2e085390ae615d42b485f9045e092c1f991c51c0e3a6432388c71d26077c337803d1226366cac4828b089e0e0c64c8543062917e62d8831b03ea085400885c11672096c0eb85f90c060c8c40a46038a722d2429e879b16a21df476d45f9842a00440fa8b3904b616c418d813305ce0bdc2e085392faa0c3c19188150c0617e47708ed31d161944313811b16922d344c68b510ebe139c32a876b2e522d2a32ac1bf0d32245448c8927117a095417187ab259517e6aa98ea11cf63a643b481bf0a7217e43be8b488c07384c7078e071c0a38540df87690fca17e64f68f4a898b46ec16a43f38496093c74e413382662a040fa82e7098a0fcc2fc8b4d0c063aec29c8b490a860c8c76d4603893a1ce475e44c582662a041f98da3098a3adc3ad8ec0898b2a046d1849d1d8e1d6c76e43f38b6204cc2df8a81097607d45a241338c8207d410a8011038a16fc29e853b0b621a9412d825102664a0c3ab8b39238a092c25a86f1074e366c7498e97089a125c64b41338266085400888b3063617042d88e4c82670854008950b092222cc463866304a207d4173853910061fec1f98e491b36381c7508ea301f6009c267804d112a226446b886310b604ca1f9c2150022096c0fa824b167107d61738215002214e42b9857503ea0fcc10486550c061314463825b0cde55046d78d8d0eaa340443e8dac898b0854008860307e622dc10182091b1e14e481182e71c7237f435285bf0b621a5426284b48d2b14e48118e2d0d2a5a6471f87fb1c7a5b1c2a18e2f0e7e2fba34ac7551c7d180e32a83f30412080c17385bf0a7216c43018dfd116e38e46c78e35204612ec7168631093a095449391c710b638f418f826b16bd180e301838b0caa0fcc105820903760b9c10a8011061e0c8c34a8ed11d063b4c32c876911551a562d885c1071620542df8a8109761a546d4873b1b591a562d885bf150212ec2e0838b102a14e401e95411096384476d8ebb0a862f546d18edd1d8e11c434a484b8376212c7098e0b1c0a385432c8699080618c412a87691221212e0e2853b0a7e00bc39d8ee11d7e09ec318849d04aa2ddc49482212396008c79d80531bf51cee0dd87e50c5e273c5ee849d1d7a39fc32c87390d321da4904460387e6082c0dd82e70636381c74e8ea11d320c3c19186990cb22a0473d8ea31d261da431785430806180c46e89328cab092c127865530620c6c74e4655857e092c11783f30412080c10a80110a7219546dd8dfd116e363c28a830d063e388c71e90230c761a942df85390b6238b43c388db0a861f8c52c86f12bfa1baa32ad4f712590fce0fa83f30caa092c18d8e488cab0fcc0fa85bf0a7216c432a873b2752474454084b91ca6119c1098d928e7707d432a8e571bfe00bc1738e591c9e18c424e825512521a0e8e580ff016119561f981f51bfe0b9c10a80110a7215cc2ba825b118e47143378e4f1cc21d5445987fb1c6639721f9c1f51bfe00bc1738e5905ee14e470d82470422083c7298d932046393c31c81d3112224ac12a8e5707e6125c72884c58eae5b1a1f9c2f71c36) (q (ReplayFast.packedGroup 6 0x1eac6414c1f907a0eac1ab8def07460d5420083b31cb61f4c36e94e70d9229ec58787832eaa0eac3e986dd14f62ce4364835729ce1b5472d83551cae24c464f8b62961f2ce46678cbf1982331c66985d124e61a842c684fd05ba307c2f28157120a22fc19b833319b6079cb288b5494f71f4c36e83ab074620f41ab94e71c0920ae4158245048e3eda415d06504963e02364c7d30dba0eac1d1883d06ae539c36486d51cb60d542008def100e1fdc41586110c2618543d08dfd146a29ec6c8958694f74ccc2cc85390c2a184c08b810d0e9a2c3c09e94ad152a512c53d4b0f8b32230c97093bb02fe002c006866f02b655f251ac599146920ae3e9880707560d5c36a8e5b1bde38f43a6882b0f42166408b8a3582ee5e92415ce3d107a0eac1d187d30dba1b543648807161e1d3473087190bda0d5451a87f70c3e14f430e8a95070e06240c392af022d08e6c0f882b047238ba730c4010e625eb40894e3d8fa61fdc40386dd07560e8c41e835729ce1b2436a8e5b06aa1d8c29080871c7a071471680a10c46005404f853d03fe567c2e54e3d907a1d8c29083ab07460d545878e670fa61b2436a8a350fee1b741ab94e72bbe0e1c0fd85c30b7a39944988e2316712c3e1d1883d290520ae71e905c8fa70eac1d18355107a10041ab880f1cc21d943ae8521161e1f4c2d785b10bba52444158e65021a0a741e78730905720ac733c76d0f751f4e1d5883d06ae0e8c20083551cc21d942908b0f0eba204cb3d85c10b761f4c3ea87310f760a740868e6582fa4f3a587c83d101e18145874e61907a0e8c40783ab1bde0d5c9fe8691161f2c3ca234e5b9bde20f429393b90db6384c72d4e5d8c125fc272dc5df0d225e2c31e949c9bdf4c0c1d5cdef07560eb436e82669bdf0e8c6f74e59a9d2410272bd5c52b760432729cda1046a08dc440cfd506063e9a0e8c20b04f222040e84e51809a195ca3b4e4f8ada15bc3374e4d8fae0e1a6f1c4091bc537be6f789db107a0eac7234e49846a092c8624e479c8e43341258f9e9c8f08d41198fb89c87390c85082712115390e137827721a538f6119981e9c5f08c48614e23acfe08ccb7d44dd880e102426e8086961f177458749db917a15921d5c83d1c4638f41d5935b101e0c8c4ed8e2e9c7b37bc1af4e238746388a719c2eb127538c62038409010e14847154e2fa90a1592716d755045938ae26e95350e321abc26f4e299c1e188a711c83d0802276c36497a10136044c29497a1002a003404d808b0219387e95c8810961f0e8caf649db929220f41d6946113b637945fe49db8dba20f41d6821f044e518440781c51bde2c3c4ed8e1f0a42386ca264e1f9c261e541af4b0f907a0eb420083b30dba5ea42ee85cd28c2203c3bc8b0f13d138760d28b1a9c375c0cbb88e15aba60432587cb0f0f521f04a14894509ce4924bee87609c271d8432e87649c1f17743e9878d1021383681a8233206d382612282312105378e2038de3010d3816702824504963e0a702cfb9048e419a701c07f08f937fe38c80872b9d37f629091ac9bf737ec7db8235219537ee12582331f3937de6fb820b04123bd26fbceed04263e226e1cdc31cd2092c6de4dc3846a08cc6e14df59bea37dc11a98329bef37d4863824b1f3137d6126824f046e3e426f7c3c91bdd37c629c97cc9bdf20f49494deb95b62cb40d28bec9bcf076c01e810c9bcb376c59b4de38a42137a6efc0170016052a6edc1a515c9035606a847e9bb316646d54dbb8a3e4b926d6c58f0bc936ae2ee9337288659aa6d4c5dd0ab936961278f609b473e7412790e69b4308d411b8f689b3f08c41238f9e9b331a7c3a492109b270034a754d8d9f0608d48274d898076050a6c1c03d03b5340683d8249048e3f5a67cc3cf0d1a21bc3da93c299d7190434647218e421ed4a894ce1afb20a6c0ce47d98fb21db441a4ccda44e5702664c1850709330e31d96d6927b184449e4cb38fae27862ef89e098cf319c6594cb58c120782659ca651946305a633ca4703522d2a39dd5b10e76319a656c357011932ae1768776994b2d2c0d58b40994706a458d4ca18bb64f1a64fc599010601f40bb842b0ab532662cd932e821f171c2db851b01a212d401f810e992f03440894c858efa23d263ac503267131c63d4858f285231b62d1898498570ee4a184c15879a4c02100c7a92996080258ac7dd07112c462bf856f30492a5611686af0312172a08fc11f074e052a53dd6bd2e11290e8d7822c946315d49f649ed836629224c6c3e527b9258e14a805309ae042c49647358e6a33824aac6310066103a496c09b01c92176037885d2ad9249e56e850315bd0a1e56f8acd0df62b6211dcbb317ae06c456b4205812e081411d8286923317bc2f6872c9227177c25c4911804e5bda487c5db0f8d23c62ed92f491b7021c39594ab0e4d162e5888b0f0b0e162c58a48d7851a0432465d4d104d51f6e3ec87db24aa52ba463c77f13d122f63508b589177070c0e282a0916f1f643ed924f295d22ae0bb810c912b00349a8488d82be47dc1a7487d8352293a42dca332e5d21661ec8b248343068452d4851a28e0ffc88c484b834a2cd240dd7610eba1e1e31f863d24b11dae4aa835c8d2b15fc419467f801e02222fccb9303562c8229dc04f0cae09e433f44bd9afa2cba1cdd2af02fd0c562cc921485cf) (ReplayFast.packedGroup 6 0xc5cb2e51198c5a46827f4c7bd176d1c3e2cc8fe88917147424547098e1e1c2438a80870c45426e18e909aa1a74bb4bdf472f87ba1cba865d2ed26f107963f181e499b30c6c66c4fe58bae3f9250dc5bf14350a160e197f6813302641424d71838a35c262fc12d18bd0c7e18f92ba862b1dc418a50c5a9a2098277fc0f11dfd430e48196b488ab19d42c98454a1430fb426c508b8dfe5c74c17508385d64d02768c0cf1da2478283dc7870d151e060a08780a0cb4d041cd50578a4e473a820c6631b290a262f687b9051140c62449229082a148c09b978898af06143ee83e518ae609ca714d03890640c21cdc15b11a60e6a3edc60b0c3a340a38ec4070812336a26cc7db0e3910f621e84d8a06f021c29084dc951f087c547503189d24d9a7f4c13d0f013e461bf946707093cfe1f080df198e137a793d2691cf13bb68ce93628ac31bfc2b097ca9dc34cdc8ec441b8836156a768c1c3038a0a7a767c08729593b2eb12818502b6234cb5381d500453b2636e97529d8f1b7ca3d4ce3877a0ee46714d039bfe10249fd808681b7056c2f893d101b6340c0114ec58b6216fc25d4ebd85920adc6374ebba65a27da681ce751a053ae62c292272f5d3ade06f89e49d6b06141f094149c7b037c71e4eb187ce5e8a757d0270e7e40c26bdc3a928b134563c28d7a98e71b94ab44a8f9a2a4dba53eca7d056e0b246394a7d951e0ac453e4e8ba7123a2c3da8dc69d5b191423c4ea1926232da74bc22d001a077a73ec3ed12ee523404380d492ef0fb44bb80df1cf93a4640188489d031edc1f5883299773a049334833906632ec41a4e8da6221b449504e8b87ca3c2a744d3891d030f9473ec583033939ee1f2818507111b3e32886ce98170ae41658c0a9cf31c9404392549cef020c0884e758b86065a739c5b7032d28360688a0c9ce3034492d4e6f8b86483204ec5e10139036e9e880db004539ae41b982880cb03240324e3d82b65f3a65dc7d110912d261f294a29373037c8cb45a58bce1eac33a84f3251610cc4a2975911d216923dec7bd13724a4459649b993722fb45a480c719752d265f78bed16922f5428185d117e2163c2f28909120639ac71e8ba4937326e47378a5893731ef47388bed17e62d245ea8bf126062f1c27e95191212240c73589b89ce32fcc5a48bd517de1ef45f8835506ae2e945c887ab0efe53e45f64e6f83522fb23f6c6b50fd939b635c8b6a9cd70d543de4deb8a4259e2667c083287d26e64dc8ba494633d7407c8fca8f7b1ef44a48bf515b62fb46f58ccf1cd51ef65a485e115b62fb43de8deb14622fd491a8e6b974a1ebc1e6818516922f540d794a314b2518c0688b7b25f62f823decadb17da2fbc6678bf1174a2d245ea85910f7a5372734c7af25f53986b2c852e946320ec5184e5b8b8a171c1c14e2f8b6617144084cbd8f964bf25a4c49104c7098c5f64a2b907660a245bc8b72c0928a60d88ada93734ec45a441d583aa51324dbc5b50b8a12d2428ca2b1452008a1d6c3ad0801098e5ea8cbd10a226dc65e8bd510a2098c1aa8ba484c7098c4dbcbb72eb6396a131d291165a32ec5f8858f136e2fbc1318bf512924f345f98be10ba613dc2f287bd9cd22422131c9b717de4a4459683cb078a1ef41e5826316c60b045a449b7a5222cb45f887ab0b1e26dc4dc93f127de5c4c5fa8bf317c20f142e992a90f96259c4b0890309e25d7c5e38b9101064bacbb19625295921464288e671cc20d54428ce2f10a22fbc5bd82b9176d21469488b2d19762e945bd9291165a0f047178bef1cd62fd44a483cf0f7b0d5c5f985d317e21eac5c8879f0efe1ef44288bc7072610e45b14e6b97e238bc5f7858f16f648844b38e69920638f6b9f8b489c5f38f47178e67a46a2cb2717ce2f1cc306ac5db4e3d96f638bc5db8ba51c7a2fd49158e5b83562cb271ec1b30f5e0ed44db89b914b2149c5f8858f03562cb40c2815b11a65eecb5380b301a22f84c1786ff2a4e50ec4b38bc70ce2240c2cd808308f211f420c84310ae6008c94f962509022e44b01975f17e538be1aa9291165a2dec5d283c11c5e2fd41e787dd107659d438a8be101763fa4a8a835722862d22717d291165a4fbc5f992a912ce240c5f8858f2ebe0d5c5c84dfd8a4e4be2699c489031203146994cb3875232ca6f7d01b23f659a266dc4e5010d334e29292e4997b32f4667d2351bd5330627b971e84c70e8c3738cb3232a087c8d28262997b2f5456d8cbd19822b6a663c581033933060d281af165a26e44db8a59030a0f34a31931716f62d2466082b517dd33065bd85272e9e4df436f8b490552276a65ec1b1176d32ee0d48a5894631f740c285f107ca4e245188f0a9933020c64c47ed8f961ebc0ab83c5247e25944b3923711821f9ca4487ec99730dcc1b8871f8142172a209c71f082532dea2582611671325e498823f1671307e2908c96961f0344bdd494b81a21484270894b14f7171cb8d47d38fae49bc364c5b7070d031e3e986c90eae031c08b43aba0fe083c7ab40c78d920eac1d18def0fa61b5434886610c224c8472d883d06ae01f40bb817502fa5e9cbd588c3018d1b263e986dd075620f41ab94e70d9229ec7ed907f2ace45c253dc6c9107a0e8c3e986dd14f60eac1ab94e71bde0d5472d8b3908020ecc5878c1f197a32ec65c8cb709fa174465fc67b193f)))) (q (q (ReplayFast.packedGroup 6 0x346c0279834a3d7042c0444c1b806649b460d886b10ce471c45a91eb226218ac225840ea3d71d24128913923af433404b81489c77419c0dc9119040644c484c863b0cc61a426b5c0970066040c60d848310ce44c445a886919db052489c48ef9f7200cc8338e0511de223c8e58f3b1fc6306ca8f912a9837040c93680b091df06e488c82032262426431d928091cb1ccc89b8631049e00cc29688e51fc603c479d88711256095489c87510e221c6489895c11ad5239601e8053011121a632e931a8b5b3ee401380fb20ce3814107863929ca02c2289d12b004e03ec1278631093a02c4435886710e2471c439892b2c96095489891390ea214ac25f84d71fc6012c04980bf04da09e413e90992b72446a264c0052bc9126610980fb1c9643343528027089e18acabf8e51123a248484c888910c64464bbe90671fc6096caa441cf839e140cb2944838896120a249c0b1239a1cda241c4970c56551a0e7caaf0a122a9204acbd723d63ee4241809500f201fc9c48b4b226e073c5fb85292256125c892950d22621d8c108820b20ce42648e291fb1c76568c12d9252839f2d2c16082b505962d945be8bb9043e564ca47830f202502562418fb917ae47ac07684c90a5244ac0888497224a02545b28e471c0a4f749d493370fae4a6204ad12b093644dc79c80271d4a3aa411791d70dba2df45fd8095039e096c866827505ce09bc89c9223183642620e7cf3920ce083c5a540958932124c24d8733088626f44e084bf039e144c5fe88ef0f964be44348957014e02542d644c99f723ce4013848317ae47ac0768bf70992147c67691d711c933b65f18bf716fa33b415c86fb24462ee489c82e72cce43343328dc689932fdc7dc8bd723d644ac088849b092e1d14276873f226e44948988be32272191406995231b322df44a482b91771120e7dc8bd71792120c26492fb16ca391c702824f007a475489b9623224a1a94323840d0de258245f652fba3d62f5c936912b02163f8c07693cd27322df43a68281227149b624d8497226e5f9c89244c989062f247dc8bd723d603b45fb84ff2256042c2958fe309924f34472cb650d72391c702950b226d13265fb8b7d057209cc1408bb9219a4ee489c448397923ee479c926d09062d94702824f23aa44dc89295f3089a44c43ab912a890749b47dc8f39004e2f245eb91eb01da475c9cc8b7d0d661b745fd85d925f6139c29087570e9a2f8c8989139090610cc227828111ca132297dc11723d549b65e48fb917ae47ac5fb84ff225614ac9368b6525f61ae489b93e10dda4f8e3528e46a7c3541431d8d52a4db2fdc79c802701da475c5be82b9177249b489c96750df22ff29eec09b2a6a52cc3b08763045618ec3784ead8dd25a6475653cf89361d0c5ec53cd843e475c13080332a7a44928ebc22f04da087c8668097042e475c053526d89ae49b49dcc4d71fc609e413e9099223619a41e79224a73344dc135849d11f94e2624d849d22564de62339124a6cb29545a2806b178503f624d80fca6c744e44b18fe281df024c07780a681fb03f452a49598cc64c6a47ed1d522491fae47e970b150d196e4ac87ea80a3196c02881eca6a3135c9de4ce7adea32446a482b519cd4ce65bb8b7909d22dd28f5ca5b01fe3ee26bcc85723d535aea9890989aaf1acc9f94d53abe644c215dc2bb16e60b3c52542bb85760ae45284cfba64e1bdc37c8b7899eb354c6ab84ff1ab933b667a872d227233ec37c8cec99f735ac37d8cfa99eb35a46bc872d22721bfc67a532f80ea2ef205dc1031f7102de05a8a570176292a05ac0b5016e2de2994cb29164e1034596532798062e1437d8bea85cf09bc139827505cd4c8659783d917f14c265de877d1fd14bee3778ccb226d4be62ec93f29cdb43d452f4d7794c61be45254d65959a1be45724ccb999635dc7368d64a5cb0a4488d4cd1a3ae0522665d2e519a21ad466552f58c12185c3754c3b987630da978c1432e925ab2975c4872f42396a972c6b70d7a3582586cb0d022d4b8e5088c36a5c3082481f4ced8dee33b2966d23513ed4af61278f6a9dc353cc77081daa54b1824bf04fa78b324cdca21976698830f0c9aa4b178a361214ba187c6961b1d64a424b09961a2c5c35e8b08961b1adc35c8b0c986b3df41808fa68403310461c8c35040230fa94fd2d114664c2218ac599062a4982949c7af2442231496843d983160f62862d0c5291d49b686682731fc5499e4b388c11511496e10f892c89eb13d498e52558dfe13bc05c9618a4a348d41ae524fa98e099a6bfc7850f0635fa905c7ab02aa482a90bd1bf2ced48563c992e2a4231e5c2ee960923f2211a905c3b5066d0b9e89c82e71fc548263d49401254a5cfa901c5992d7947e61d486dd231947d604380d11bc627ea06cc18501b123de36f88f6a3c35444bb451d9a7a609aa8e7c30d26813bce29c8ef32c72161275ec7870d192a2e0f3833294f33af454582b7056229e28dec5270db61d7a660c6f7198146ee0a085db2b2946d64fa943ca35f0ecc96a51ad890a3cfa66cc0ed264d30be66c81da8e0719643814c2d985a30ba50dc5c7143546863ed92f8875b20f41d647358c4e1cd27b7c24f1edd460619396d0a1eb16249944e7b8aee43d23edc4070fb532ae3ee8e7a92ab12744aa47df8fbe32aa11ec74b047937e612e8df8862f) (q (ReplayFast.packedGroup 6 0x4494019939d08e203b412a41cd800a03f404a8ea71d56419c0e6912b1f7238140188469224a1014a8686450a6a5f9c01f91310b2e110c22f862d0e8a446410894a7111e224489c91cb12021a7c79d87ad040e1a047f180912132193c0e185f30c461eccb5d4469a0ce00c405d80fd0c72125c6a280b1088621ac8e08e3a839b419c00280fd1f72381401881cd088611c4898862d26350736833800501fa3ee40188e052fce449471d88ef111e1d5c8e591311e7608447f1810b01fe291a002cf3901fa02540028fb9093244ac28e8469226211e41098745080a4ea42cb923908fa10dc24581cd27c603ba245c51d088603ec01380fd012a08bc16d84c910d622bc430865288d33ce40028fb9093244ac28e80fd0c8e070423481110916495c26e86351c8e1a94a85809b0de21a1c941924d260e539c14882ed0f2a387a31ac4992256122c79c80051f72147431a854fa38a4492245cf39000a3ee424c912b0a3a03ec01380fd0c8e0704117825b05b618d48668867224a025c45a84052752052489c87490cba548c7078d4a88d344ac28e80fb01fa191c0e0809514aa25cc24b84eb0a06449452b8a5d27520114234848b0e924a0cb2b81df277e1e4412d85b32136498228ed1d5224a125c2268bc289333ce47dc80fb004e001407e84990886147489882130a9e14a4a8590cd1c8e025c053886b10c227c4039862b0c5205bc892913b128240722a7cf39000a3ee401380fb093214748988213088603f4323854f1492355472391390d4a1174378912527524cdc190878a8a9f03ec01380fd045e096c16d877b219a219c7f18097116a4bec676451d8886139c7dc80fd0c8e070435980950ce21d5c232950b224a43347238097014e21ac43391cb238e22d4457928102921a5c2fb913908221974aed890b126a1d1c52e89c50a3e1cac393826d21420b5c289c1ab1661126679c8fb901f6009c07e80050c8e47548928255226257cc31589f110d60b6c6aa913908bb1cf424c42db845e096c0538097219909567dc80fd0eae542c8668e47012e029c43388b50292320489c41cd8c8e070471486f081df2d7c2758b60800b3ce407e8ea71d56419c107825501da001422180ef22563ee470290430992449444784050c8a4464a9f954d226218dc17b846908ba44ec4a0961d038e1dc499a87a10b0a50d42a783430c460bd40c391f081df110c0769067041e00ac07e8fb91c0a410c8928465226218b488c89f1111e21ac33e400584aa3ce4002912b022238147dc80ed20ce083c04a80ef178613245ae85032a0622bc5e580d105b651345938bcf1afa2f32077c20f012a13f45a2400584aa03b479c9067041e00ac07e8fb91c0a03bc8989119111e472c43180a7000a01bc03895f302de191493f901c81df03f412a8e051f723ce4833820f00563a9c755863b0eae14ac077953f0372073431b912522765c3c93f854b2c3a18ec99a96d681df03b404a888f2396218c07780a71fc600140688e1d00dd095679c9067041e3ee407d8a4681fb3ee489b824f04aa44ac24d93cf16be1d94709826b0c8203f4a86912511ba1a4207ecfb9226e0954895849b279e1d8407e8f3902220a6c84c82091689095607e80ed1f7244dc12785131e72042c7f1851d2a7a44940198631093a237443d8f3b10e224ac12a9139168a21a4898867b17b521a63a888688a3b03f42898f3902163f8c7dc9137049e419c135803116be3cec24e886b224a4704a8691192261144e27380fd01da3ee489b80950a3a144c221852910f6449423291310e82084c5a645139f7244dc28988fc8a3b3ee401380ed226e093c833826b0c66083cbde888f2396218c07780a71fc6001404b806f219a06c4a9a91a90e7244e207ecfb9226e03f489580bb0936295207ec0fd1e723ee489b851d04d654f489288dd11ca14ca28ec0fd1e723ee489b824f14922d7c078849d27123f8c89285330a5a5434a6b40fd9f7244dc127802701f603f452a8a49225612749cc8267224a110c23291310e82189c1098e5114ba1dec84c851d0eba3f8c02e828f12590006108826f0c5a195c103891b123a215c44481ed000245e29cec757300d35563a6939c955f0d2c2c241cf839e14146aa4a2394462aba9dcc27304de237e7f1829b21311eb60538505015d132601391cb10c61324053477b804e03bc9cd98368cfb218c053800500e106f686681bd012e103c2e893b91fc6042c97d91390e7a09d434e86510292237c450891f238e245433e84110f5a1deca1453b980663cec4339299916a50724aacfb92256040c4aa822f1c8e5504a8591310ec6120ca9a80931fc5255624b81030066351405885f70c56219c89888b504a24a0486648dd88864e243188955049e21ec46e8d45081e03c4494912b012e3f8c94c90cca6374464108888f1122472c4808f3b2afe3f8c89c810b25f71d34a394d458066040c24b93d70161103e0198d45081d4a66238896322621cd489c49f18426247c430957f00e260dc89c804d1fc64f6c84c463588863ce407d887b226e191c0e08033081644ac23c8497016221ac43391c7116a103c2fb863522764a0486686a52a16096c378868713e21e54a5c5281812e54ac10d909904da09cc33191b31fc521ee019824f093a21ec4aa50439f7203ec01990671c0a083c0dc9043111e0014ace52538126) (ReplayFast.packedGroup 6 0x44e412a90990416195c05490cd12c63f8c13fc0f12a61095601e80570cd20224ae0852718c60a3c13341e9a26e0014025806f020e3ee40e9824f22621d0424886990ca21cd449289291256215c45a88ff239622c40f49099041609ec68d955d0e060ebc38082d305aa07b47f190cd097e0ee4076804901364b9407241e9807a0014248805701fa02247f180ed012602b20e9c04b11ba4de2083c06f00960014083865d012a3acc25b41078096001489c81070ec212dc0dec46d0d25041e89b8fb9009601bcaa0822f007a0014248847101fa3f8c04980f1015a21c449597032f2a18bc89d40fd80a647aa04ac47110d101be89b80050922419c124806f2256025405fd13101773ee4081803123fa4462054c69b04de503cbc74095a26e01bc895874320ce0924319804b000a12447dc826b096e040c01890230162124c2ed886b10e244e425c91c112561224bde86c104061a6c84c93f72199024634d8a832bdd01be89b9067049200142488fb904d600c40379099012a44c43a082112232470c44786990d36472c89c90cd015e02449fb406f80620924319804b000a124410195f1110e223c44888b5239624ac84e806e812b012c23890670062092431980050922015c3318c2103fa09b419f80512c3a074c443888f112222d48e5892b23e601be79d979526c64332028c17729fd012e00284911e72025405d80fd045e012c89581071f72391c35280512262084c228806f1fc654d4aa49139213209ec488406f804e024cbbe939b0151014679c8005012a02ec07e822f009644ac7dc80271c8e041c2488ea51d5219c40de9099009a082412a91390e9254d47f18111012609e4054886b10ce225c430887300a207a4af2806f017e5d642798abe84ab08240268fb9099e226443195e5089a153a0dec6a50c8e0704331825524f6471474b84dd0516188c1768e5b257212d2025c22f0c8e07040028491095a44947dc8e47005a03ec35281bd22721d34a9a8fe30096024c054886b10ce471c439964b2262095432e909904f202fc25f88db05261caa0dec0051f7203ec2569125005a117489887571e8e42640268209099e226443180710347110c34940fd8176025479c8005092203f489581071f72009c058886b10ce225c43088b5034606f4898821308a257943bd804d11bd06f6002809501763ce407e8fb9004e12448958107016221ac44b8867116a068c0de90cd250217ec12a9099009a082413781ec84ab1d2432e869f0c8e070414d8c81232e1cac0e6c29911b506f605d8005012a3ce407e8fb9004e12448958107016221ac44b8867116a068c3a4887304b654d47f18111037a012c0499099041209e4543877b09e202fa0d1cfb91e7244e4267909923ae44e479c912b020e096c3838fe3022227942618a8481fb001424884ad224a3ee401680fb016221ac43391cb112e471c43088b5115e592c89888eb2132013410484cf2272068c866928104de17ec0f640bb812a3ce40028491226e3ee4013824f01f602c4435886710e2472c48f8897238e218445a892b115e03f486680bb225612dc3a180452a5e073412a91310c4e084cac642559f72093c0138005092203ec05888711256219c4358897238e21848e588af116a03f486680bb22561d0ca978ea71d4a3aa4755867104aa426402682092b1e01bc03884492eb22d3a12ac1c10c9a1014355865d008a0a3cad69791237e3d3c90c41cda25644dc89c87370c5e5dc489d40fd849e1a6c94091310e82339205dc491049e03f489c80fb1d4e3aac0d191310e82084cb2582d5224a129425581cd213209dc05d41cd84da07347f1827d2b46446a0e6c6690d56135c2f992230e61068e43980fb004e1d4432e93511fc6012c04981bd2132082413c806f05a2068c05e41bd8cba19048c791970d1d03f6bca84cf0e6a18c484c9131224a198c232978a812b3ce400284911d4e3aac833802b041e02547dc8e050b5a03ec89280b1080a12c425684a90c8a21ac43391cb2256470444b88b5115e4464aa1954d226217d42fb8637227606f407e91390d3e1c2c3a4865d0fee073486680972a56086c84c826d05ce070c6cc8f4f069a468cb7c41cd9d4e54d4a9b8fe32ed6426207ec0fb0e7e392c07e90cc837b0bdc256912b095212c42028fb901f63814833820f2d6e098437380fd227219746398771243a587207ecea71d561cfc16a827f01770ddc88d40959e72419c107802b000a124489b82492be2223c8e586551f71001600280fd039a191c01e81df039a025400280fd037a110c4aa9125275215047dc912b017600f4323825b291e0bdcb65830f203a43dc017811b05b6205c09841bd9f72025489582552262073400291d524da44942258bc2812b00140e6803d01fa191c0ef8469088600140e6953d224a03f47dc803304aa44c4315840309ce0254117825b037911a607e8005039a00f432381df000a0734a9e912501fa3ee40198255226200f404a825b219a025c234852b0a6612fc076810b05b63f8c433827324a621cc84c80c11ff206aca478c7d06ae2ef2234c0fd000a07347dc825b219a025c117953d224a00cc12a91310e661d3489c82750292229445391cb11a20b6c8c180ed097e14b212ac1cd000a03f412895412a1a433411791251f72095489589550886306c6b5425581fa07340028fb92a1a))) (q (ReplayFast.packedGroup 6 0x2166186839f0e5f2ef4224cbf903562cca186c44924560c322c1cd2309e2349218fc50b0a0a34aa186c72f1afa0c341558b1e861b1cbc6be8449073e0d4c59195ab130e2624b1287dd07161fbc1f1858316521af47f28b2d027e0c7c9dd85b7061a5934957472f873e216225ec4bd17711126224839f0e5e60ac56181b1174b0aac5664ac3873e60ac416c2ab16f91cbe1cf89f688931124416822f073e0e2c4d389a325d22c941f2872f173a60a44248ac30d661af45d98527262e4df408b4ac38f560f944d189a70b1e174ca3e87792612581c50a928f262e1c242b88141084a156a224c82d073e1122416c39f17711a5638a86952fbe20b22c1d625073e1fbc699856f0b064abc18e817e957f576c55dc4f717cd2abe3bc877d23761ef2549c1af16c922ee0688cc71ce11e5638b83d7117620ec38b93a107ae503426c85b50f292a361eb93930e2e22ea543c23521d1106e2cb841a950b176cb2346958e2a1a540a642d18e4a0b422f3c7ab02ae179a541c2c505562dfa507ceff1df527c67ec823521d52556924897917010fa61f484d8927303c47f94929a6ae4d5468f491f87de0e2248ece450549246e2ca87a918be1e0c63648ff975e47245d242018402310a47ecc9500ea303a478c6fb0b4903d608280f501fe3baa477d23127e523ae5508a590f062a4a472cf6705fe3e8a46fc2ff21f92376a9a94a291b34b6c90b45e78bce5cd206ad48d01a9234616582cf148d1c7e1b9871e91631dfcb8648a7878a50aa32dc7cb0f52196c94b4897878e50aa43dc3bf163d158e2b18b7490e72e0460386ff17cd158e5e88bcd179e158c5e348699afa2c72429c5d70efa16248dc481b8a062a6240bc11705f11c1612d91c483db23640f644c5898a1c123a3c6050e8d1eb61a48aae8f2b15bc40d479194462aea3bdc1b119191d1e30786f08e6f1a9412d86471d2d1cd63a681128e63020c4fb44e99ab2356c6b084e91ad11a460d6869115a51c168938f31089e4472381cd5119e91c0601e81e08d571a9435546c7ac2a27da268c4d101411b0e71282471b811aae3eb8a948d2306bca1b468f9ec63eb42a18fb68d074c8c988467d8dc63a32332c66329e118be3178a9e8cab0f242004653951a2acc37f8ac28c731b0c2fb86c68c6b5e84200462f83662eea313c4430a6517ee32e84d71b8d015602a91da88e711ccbf594348beb00f4b4245adac5a4aba2a7c5b7301d14d60ee81db0c0e5082296c5b5127114762da938e8a2f16dc9db44c98a62214c29940918c3a102473c8090898b131488f84511e5d1316225844d1e6512c60fc81fb002a572224ccb511706079c5d64493977e122e0d88ae285772dfcb998bba80970aec0254469802a0034045445da3aa23c48e8440f881e5c8c15b82b1148d112652881af15a510ae2ed8786881f2dcc5a082b314a10e7628b868a869b190443742e78be25f5a16dc6650e610b4e01e95cc81632c7c05a8a4a815b011425d4003815a000c05842d187d25a5212ac1331b8109460d78bb883a717b42688376839b190490240c19d463a4c2a18e06817f22d4aae40bb81763c24109905e817708441078f32812b0f7462d4091880e336a037c4430855012e52e8b7f056e2eea002c04b00de02ec01e8647015e024489580bb012a01bc025800509223ee408181d3219a4ee404b80ad10ce22d448b40bb9c0a419c05f9131012244ac0028491017502fe8338e05000a012c03780950182426410180912256124405f90cd1f7200c408180b110d6219c8e088b522f203e62fb952a81831d2432e863b0d3e070c64095c10536465c0e640bf812a0244895806f009600142488fb90062040c058886b2382225c05f8fe3018242641018a0e818319741ce40bf838a3a9c7558053052a5e746cc90990fba080c0dc9125080a00fc054cc650de50256037804b012a08bca7b8e04812b02448959139000a124404a90cd1f72040c04b80a9029102560489139012a02fc3b1806f22561cfc12d8b66817f0244895806f009600142488251219a1a747dc92810206025c054c0a911490256048912b000a124483380bf20ce024489591390e7e02547f180f901823ffc84c40c1a0ce0254025866318425704c1d91391fc60a04048912b098603e439f800509220a2c88d8fb9012602b443391cb10e623fc45780c10e0a0efc16b4095812244ac89c873f000a124404a9099040609ec7dc8031020613140584095a2720014248979d219a3ee401881068123012c048806f0c8e00f404a80af845e077a04ac06f0122191c02580051f7212b489280330922095489c874d0d3e0254898862b05a2433404b80af081e21ac221889705a6426468d8fe302164fe2169c03d0382015c33495c101120a6428d88da85a3012c048806f03a7191c01e81d284ab01bc0488647009600f40028fb9095a44940198491020e43340e9c25b03bd041e04b8cd1015d024603780051c0a419c7dc84ad224a00cc24881072262024488c410780de00147028fb9095a4494019804b092211c471d80918d06223a037c04b000a124489b810722621d04313806f22561d947dc824f0206074c89c8091213207a61058b4c83a7189c39a84931252000c054d1cb0159024689b829b0cd23f8cae0828f219a5b24048406fa26e041c89886270e8201bc025800509223ee412781d303d2) (q (ReplayFast.packedGroup 6 0x33e43028df29b1b07d46c64e079e9a3af423d4e01a5da5a1a6fec4e309d2084c8ae4df399f2486c20d4af583ea2bd26f3c26104d6089c374408f811e04e2048c08701a602426ecc4fd19050b8ebb68df305c519fe00b867e989b143c6264d9f8efa4f62370c5df0dc136660bb81169b1b20eca4140918c1602426b5c1f51c65108e372937d0845356e30986190e5213726acc84722c5355e0c2815b11a648d4a8896a7004658941ad4d51a86a24c2583c5230bb6105458384b49a5707d4b364065a5fe04dc04185292bea056ca88859911a65b848d08065068a34aa09ac08325fe166c0ad88d3027604d41a98d2b00c9206e287881a9a7f13e469f406580463d3403243d581a2604206ac3d501a93536349859b269d350601e97469a6717242db962729e6539c1ff88149a5717c4ae28e752d7934963dd8e64921f14e448743d38fba20ec1e9835e9633033c1f082a48e37177c73885730f8d10962029359084a1c6a57ed1d523b12bee2db927491bb0f9446e48ef91de488257ccde92b5a1d7257ac21f1bba404a40fcaf916320d4457a8afb15fa0f0c40f8967118249dc0a78a8895ff0f54a2d8aff28c5237650a88dd2f19347e27692aa8d0720dc3414cf389124baa000c2310001338e0789252820f08d40834b0788122c1a381c1f5233513a638184e88d2303b434845fb852a17ea1d2c3eb07490c763c9831c99c34a346ec4c6383ea4ada621c57d1cf530ce0fa91e4865b07d419643b183ea0ec23edc6210fb5306e0fa8e00974b07d4765471d8e3a33ca583c70f20612b6e1068e50952f07d46f347e18fc2461a488ce091c1907560fa81d48fa70e8c3e948598fb637f2416c20d122114ee105853a8ac74cb4ac043e9878648221d3d6b903eb0e9c0fa43a582ce33821cfd50316890e6e2c3859115b50c762128da8863713f454b42e58a425a220fac31b17f60b940fa831b181107d618d839f18360c6c1cf81f505ca0e7c1f88843063630140c283a516d60e6c1c59815063a310cbdd8b0f25aa158c0598be90766549a1cfc31b177e0d5c1cdc39b0636122a1cdc85906370b941f48bfd07d20e7c61983e9073e0b944218c6306360e7c1f48bb917f226f44e0838b105a0e6cbad923517da338c8e4482d873e3aec1f4839f177220b4631431b863650da47fc6df0a4e145a1f4c3e9074a0e7c47f8b5b12bf06ac58e48ff91fe06ac47f839f1a3d23fe1f488ff12530af458d48ff87d20e7c59243e985ca0fa449488ff160e0e945b68185302a0aac5c2492987d20b9452088ff873e257c1f4c2e507d20fc447f892910860e9418d89ec925324a447fc3a507d20fc4172838b174a0c7496a8b0f2eb648d41d98087108623fc1cd8c43132123fe3e585d30ac6163447f8c2b09e22f9c8e48be091ff23fc5d54ba5874a0fa40d8932d174a2b2a494c1ad07d30b941d2839f16b6210c1f4831ba5aa0c6c4944c438b320e9496a918112530d9c67243e9873e303c172839f10860fa45de858f0f521f2c2e9838b259a4cb45ce8b7307864bf44948c4312c1348e5928d1f87b22ef267acc0717a22faca2e97b299db2cdc0d48a6299d32c7c0d48a4a99cb367c6c64cdb95ca06bc5314cd1ad1e546c5ef976317a1331e294977a988725942738671246e355c3b24c33897a2fe2548c5b725850fa61f4839f17ee2ee41628c62892748d45d343e989260e7c1f48b3503562efa249c3e91802124cbad83e915222ade15c8b8295230e7c1f48bbe89270e7c1f4849295072a4406f8ab687d30fa41a98a82960b48d45994a8386a24b324afc2e517810fa61f48b0512be06c456f83a516ce06ac598975b1505257e4af82cb03562c6a4afcc3312be0e941628b5892bf1f2c2e9838b0f5e490c1dc950f12ca06cc91b895f27e6163c3a18c2a986706c41628c42960b0b945828c02960f06cc5314b0587d20b941d282c516d929060d88ae492bf2f3418e8a5e903b06ac59b462f92b62cc21f4c39f07d20b945e08bbd177618bc1ec8c328c5f163c3e585d307160e945ad86b727e6255c4af83d905f24924486937526fe4884a6e86f518724b8c61143e9873e0b94663862f07d22e72317c5d317fe353458287a90b1e1f2c31792d5161e0c741d9841712c10fa666382e50ba60e2c5e087cb074a2d6c35b93f312ae257c924890d103a48849aa83b3160e163c2f294dd0a1e4b541f48a40960f2c1c6a08e3d19d1331e5ce82e5177616440b585d307162f043e583a516b61adc9f9895712be4924486881d24421794a6e8bb516e608ec27391ac992b06c456f4927924e2b5a186c2bd16990b96172830d074a2da2581c1b115c12c0659a81a914c12bfe2db85711da11a56242869487d32c0428484f715fe4a1458142d187d20b440434c8da926320656381af148931b60d28b309097212c5714ac3834a17945988509164d0b961728ac318c70e945b24aef8a1219d4641431d863a4bfa172c39f15860b941ec8aee85cb0b9456181b12456310e1d28aca85cb0e7c56182e48737166409f91cf0735303e3488a5095df0e9458e430d861a3014561c30d15862bbc607922b18352bbe1868ac315de0aac5c14aef98862b0c186839f181e60ac03a81b115dd310e561830d03ea303a60dc1ab1669303e1868bfa95870c3442cc39f177d0c365618859061a0e7cc1582ab17012b0e186839f1779) (ReplayFast.packedGroup 6 0x2e9a20ec09d083a068219cc33917f1209e56e8b93165e2df45fd8bfd0b2a225a20ec35706aa319c20e812c884756ec60c441d85e20ce65978b7d17f632045fe88c112ce4a72178cb130b1e33b46748b0128560f0c1e38b2281c70c84191830f2572498204ec3cf28ca0e841e787dd125a4bb419c9291131a5e3475a923506be0c4c188830f05da0bc40718339169e49dc2bb923525220d7c1d0898d061e1f7475a83cf050a2854a51978d030a20ec2f7809d083a26d4573893112c640e45fc8abb17fd107619c927702ca16042bb8571246a4a441af83a1131a0c3c18887dd1d6a0f3c1428a15294649e40c2883b125a038c07284d70f8e108c20e8931169d0ce6071833906aa27a2265c03b25e1109603f8079237e008c177834e86730e841e787dd09960ce410f8af51c1a31fc1af813d291d0ce607189e9079e038c41d87dd2de60ce45a783a10996109429c89ef125a4bb42f7859906ae10e4195893102ee01f40ba8c87194e230c2d98caf104e16142698cb1207130a662e82b5185132c65ff850317b532be9e1857f2a41329e29c85db22ae2c5a643c93100ee01f404392af18ca58b4b0594c50a5613a481c44cb93de038c64389e9079e1c8454787250dea1f74a0b81870742087c1bf92ed012224b41ab8439255e523cb3e968b01c60f3cb4180b317f21ef4aed8be709962f32643c83b169e2bce5ff82b5170127be071812d825a2fe2496c01f12590cae2cc832b196924b600a800d003638023c3c12d0671109634985970f0d0ce66588d75056a33da096ca5f03522cca071c12d30520e84096923525220f3c0c287dd1d6a038c97685ef107649dca518a150aee027437a8339084a26d404394df2ec6179c5798c87193632bc2d28ca68bcf38cc5fb4339825a285437a818524ee15dc07187dd0bde0f3ca51809d029e20ec1d0898d246a4a441af830f06223ad4a6782dd2f1a1ef42c492ed0b9e10944da8ae7010e09aca6f86f32ec6011c63e896306722b2459f8b43169a16945a34339a072179c19c87ab29290ce63e28945117e0ce45d48aef173d0ce60f383388bcf27bc5ba4425825a061493b8577142a038c3ee85ef079e528c04e81650b0215c493c883b0742263491a929106be0c3c1888eb5299e5e3492d87c709ae108c20e8931142d10762c08571195a5fac20e847488470e84bc68225079e4bb4b6f8cf908460b9a0eccc7d190504b61d083cf025a087c1bf8ddd0fba04b4a0b818707420f3c10f837f0e42038c976879f0f624f0c3928087084a179c9d5833f24d6076414f45e7884a04b41e787dd282e061c1d0821f06fe1ec49e18725010e06249f880e325da0d7c21c92af2d1624b43de8d8d174e2fdc5978be30bce2f226c6c7bd0b9e31f464187ab1d1a2ea2212c12d079e1f74a0b81870742087c1bf87b127861c9407193f1084a21f61aa81a0884b319c2128bf7059a296a212c7bd0b9e109433b8ae919061eac43e8b22884b2cc40d48a5c825b04b42128aed86ae0682212c42515d91f0e2c487c3128a22fc640cba7165e5cbc5be4c5987561904bff4b13964206a45264aed879e5192212c12d18ce04b42124ae989ee143c52b4425907606841aa84251c662ea473d8c58884b20ec0d0835519d20ad45d48e7b166106860d08c80825b04b41ab955b1b1a1092573c3a119f2190431d826a884b0d5c7518357084a2bb4563442586ae38cc0d28b12825b0f3c1d0812d06be10e4200883b084a24b67228b3e884b0d7c21c8425175239e470e44259c663a343d582b51ca104b607183552cde556c75187bd1c6638245908ac7025a0eda071c3a1079e4bb43ee80e325222634bc68eb5044a48d41af82ed06260c4418782f185e20f3c93b94a3142a15c40b2855b084a24b2178c3a12f1a089c3ee8eb5296226d493b8a150e5615c430292631bcd038e1d083cf25da1f7457383512e222ba410f8725282e0dfc0438189030e0cfc178829f1a8e0764071800b291d0766a5681d92b252ba6573966f1cea2c6c5748b308343524c0d08adc9ceb2b9c1aa966f1cea3a8e3178bf69ceb2b9c1aa8c251c6638260d28df3856a2b32612c3552ab52b9e1e783a115ce0d5c70483a1079e52a45738df316460d5c70e8c6716620ad46748c249c3b10e45988b2f0f562c8459a8e1d164d37ce73a8ea310fb21f45d34787879e27d46f98cf92d5e4ae43c34ea39cea2ea4573835708722cfc5d38e8d975a2e1c5cf877f0a124c7491795189ceb2b9c1ab8e751cf7319c73c8e330b1e33a442dc85b2e7d39d61ab84391c8a39d473ccbf70f56163c5ca8c0116fe4b44519975e9ceb1eac15a8b7d1ca32dd45c18e1d16dd39165a687ab16962cf45a88b431c3b14246094c8199022cba573c35f1b1a391457a8ae716622bb65768e33182d2bb670e8ae9856a2c7a573caed15d20ad45734e4586be2bd46c68b131c8a06945fb4e4595ea069471dcb4b1c670ad45be4b1395922b3415a862f162538a61e1942a9c4b2ff45d38add17f616544534e1f8f565d7c1e092a69c27231c4254e0d8742087ca0b837f030e480249dd4c312765302195d1fb06565a142ab800f2a4a4ae265ac59923f65d9c2ad92b9027a32d48bd4e09843e0dfc68b8771249d345ea5f976723f60982684d7fb13f531fe10f94bf1c1131e663c8c7f1a2e19e46844e098aba47ecac94df38d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25244fd83a10cfe14e42cc85dd1c1e5ea46a5825b1fee5874a0d817302ee354233fc09d002e0ff4be987d7074219fc8fd825b101e204c2fa85b301ea3984bed8a548cff02744a4801707fa1ef41ba83a102ca1de4329c12d0f7616249f28945128e3fdc45f86852c3a5e1c6404165874249cc7fb4017813a1f5c4a483a106be005c1bf8f91050a1dc449e8d1701ef03dc3de4017813a0d7c4a489fb0fae0e8400b89191bd21cb449e982d262a48944378667016e4ae472d838309be061c0b287a108020cac329826a82cb1f5c4f0918d04b614cc8698930816f4f5417a800f02b207842c2817d1261005e1d08401013a1f5c1d080170706170c2de835f016e1664b5e8187129227ec0b286538b321f5c37186e70ff61564b35817302ee04f493f96011c0105961af83a1065609aa05bc7bd0742005c72d809d129203dcadd8c7b09ca03d405b40f7825a51743dd81650f9e207c3f3867e802f0e84200828506be0e8404e8017065609ac3fd85592d5e05dc4fa8930802f0a1404e89490f7a1e1c00b87cf0dce1feca2e87bb103e2c4c33f878309ce03dc0e791a71aee194a07bc10101ee3d6a40fcb7d0df22fda33fd2951625005e04e89490cfe005c17a861103f61f3a00bc01703f21f3e0b287bb103e2c7cb838b228f7733b45fe467f813a25241d087d70cfe48048c689e10b660594b2c88968cff4f541af800f02b20bcc0b287cf0c0a1eec07a817d0cfe4c7c44bd3272b4e207e16687ed83522fda3f3c1a90a1e2cc23e7c1e104d50c262c483088ee72d4c58d8b51167a2cfc5a687ed168919ce3ab89308cab3d5c7a285431e09126678882031e31124e256826a874f2b246f98ade816f29145278a4b14c6295c05b8a2c873f2e645cb90f517350e5656f8c0116fe26145d440e1a882038219cc60905e90bc63b996ae850b07ec0fc8611002e0bd2071c20f042641da04ec0e305e24a4404e8bfb17fa0a1410f8add07422fe42ca8af517260d7c3bf96732cb50a1617880e3013a2df49488add17fa2fec5a5841d0925059652e82b51495038e178816501c50636af08ae282cb4a4457a833881c70bc404e83cd25220e8411783f10fce19541a8828501c6272c6028b8316a2126457189cf175a34a42c783c3300a425445f88c1073225144b388c9157a1f149b686290ce61f3c3e6891481c70bc404e87e70caa0d441e69277074e053c40f81af01c62eac5c0841d169d038e39992770ae20f341a882f7074208bc1f883950f7a038c0b28a2104c105963d4859124ee16042bb857124f21f2c2e983cd050a0e849768165131e5f1c52382e712c226d4b348cc7073d05963d4927702ca51fc2e98897130a293c0c689b5198e2e8c9bd8b9e912f49dc2c085770ae20f341d0840124f24bb44cb8a4b05ce26d4b348cc704d64ce43ac875520710e563d485910ba6214c3be873b25960e54a5d97290d321254318940f119d207e3e59291103e2b245688acd0786236454448278f525cc23f3c2f1013a2d4c32a83511812174c4ea83a1079a4bb49488cdb074e26d498b8cc719e919569488339a46a0d7a178c3a1013a0bc410f83390ca91cee3d487cb104d195659783cb06fe0b7439d8add17fa2fec5fc86550b2a2e9c1a8965b17261bd43f3473b97fa2fec1aa8655174d0ce61d082f10796087c1bf82dd013a0ce45a98b1b16a219546128b3e86730ce442582f115ea1cea413c77d12b91cee19c83a105e2087c04e835f2cb61bd439d8b33166e209c590473b8e763792413c58f0fcf1dfca5d473b93d206942c794bb1c262b3a19cc3a105e20f2c10f837f05ba02741ab835506722eb46028c09166a055c1e287af066e2c0445f8439128a4ec45e7433987960e842e983390f961cec5998b211646163ca2e877f18265d7ca5d84e7128e100437a9237107e2a3c9b787e70cc64d7a39dc7cb0ba6087c1bf82dd0caa2eac5c3858f28ba1dfc3e094bb128e1bd491b8a8f26de1f9c302967d0d660784a5e465582ae0f1493892a886730f2c1d08ced080210e441f8ec715750bc619c82f1013a209a19cc2f12ab20274178884b112e0ce220ed805078623149aa433985e210741d0865506bd0bc604e835505e20ce45a542f1874202741ab83550e760bc45998b37163e2cd45908b230b1e38a239dc73b18b90bc651988a7175a30145c1929305e2300421c8def13dd229e5738b8116e22dbc2c788a695cf0f1c5738bab18322e1a573c15724ce4aa2519cbaf173630245c28c070efe163cb978a33261d107604e8ae7083a209e5a5833917f20d44413441d95ce556404e8ae71096107444bc351112e2ccc59b8ac7163e2c8c4c2d80507862366460896726ad225e6ed94ed034a2b34568929d118a5cba20ec09d107e0e8420e8def15ce0d7c1fe92ed0ba6225c5828b37158e2c844c48b290b1e1ea43e58c5f0efe304c4c287bd09fa13ac37a8b2716565fd466388d90686396a44bc9e91bca0694566858f112e2b3a573c41d013a0e841ab8439107e37bc5738b4b06aa1cec1ab8c5d96a62d3c5a88b3d1833163ca154ae786aa0ce41aa835713df2b9c5998b21166a2c9c594945d13dd2b9e5738bad180a34a45c1929f179d2b9e55d87cb15ce2eac5b88b870b1e225a573d23f0f5e259c48188c125a22e049d88b7495772ebc5cd8c0717a22f7c3d589ef89fa304a4b1cb7d2526) (q (ReplayFast.packedGroup 6 0xe6446691cb000617440938c2917022eac5ff9293180d0386be9869301c207ecadd81f92b8a19ac30286111b22057408987a10b323bca070d7d30d263954498817700fa01dc0be81752c860ccc07087a10bba28d2070c07d0dc60382199c61f0ee23194b1697b71c990bee00b809d06aa0d5c948808f0ef2031c3eb8949074224b470681d906565dc401e800b021a045c07584e70a362bcca2e81b52d8250a20ecc08f013a0e8420081b78ff609aa0dacb2f17fa258c5fb417198da069405bc5031651023e0da809d0fae0e8404783fd24de177440783c9079a278400b80c712920d7caad80b7061e096c3e940b78f7a0f241e581712b7607e4a7d80b682e30f241e683cb036e0cb409480dd00ce162c4f4945d093205c45688acd15be0fa45724171a8be05c20dbc3a1036d06d604e808f07fa49bc2ee87bd0742203c1e483cb0fae278400b80c701da25243f1822f07e205ac1ab84392e1e395c0f381d904b6595c020803d0fa6001408b82dd09ce195410481b483cf079c3de41d9802e02741fe80c708721a4c3eb83a115f6574493785af07922524498817702fa05d4b2181b70fa658b411292ae836f0dd4130408f813a1f5c1d089e1002e031c4a4808f2f62464c10f91950b6e061c0db835106aa0cfcb2d829f0dea034c06580872196564ca6a803d022e139c3de81d913d20bec5c9891b17f90bee9c1949683b30e5c56e41b7813a0e840479195036e5d341af41b7813a0e840479193260a1b440c3821f0fae24b49768017018e25241ab8f910c2218745478727255e5b920dac399119a22140db81b52d82576c48288bf024e2eac60383c50665049ea2e81d881c7137c270843b244902de06e95ad03f2002c9d280e30ca9023e047923506aa556c04793ab06aa005c91a809d07421f5c4f080c7129202dc1a4833f06964ae41bf8383231a089c2e185bd030e1b8cad08eb90c2607dc70081150b3a049c08b84e713d231f42f3862f1bca1ea464185d1056a2dda177d497159d049e01d97e70ab9045603f810d022e147cae940b7811e0d541a8809d002e0e843eb89e1018e02dc2ee893b231a15bc2b88597069e1a4c1778115028601042658930822b5ac41d6855c816f023c1aa8351002e48d404e83a1018e25243de858b028e1f5c4f082fb2d820e5c08a811709ce27a4aed89070d0a5fbc05b411585f6045409380870a3e356a093c07900fe24b497691bf084a38046328343024d0e5e5678adf15c22b9456b878319150bee5c98add17fa2fe440f891a822b2b0c48389090d0a240c4f48c7d2fde1f143d48b9a811f005c1d08401013a1f5c4f08115011e06144da8385070602841879033100209aa047c11506ae005c72b955b013a04543eb82fb18c60d5c1cb8017074224b497689e1018e2524217837f04b60cb4094808f00ce2bcc1d3945d28be165424c8170811f14e4086811712621a4c4fa96df287a11bc047449990fe180445f89510f8a19dc5d48b312e5e2dfa217c5dd061e0c443c5855d0d260eb6bf3893085f7027408a8017018e25241ab955b0b162bcc1d3945d039e1f1433b8c6d17ed073e4a288bf190206946f2862f163e0fa45914115813a005c1d087d713c2031c4a4835f252210e417d81cf1bd256ecae28c7b050a045472d95fe85f71f5c4f085dd2ece156410ac04315f9073e3de81cf03cf2cf45a58b4f168a59c45a141cf8f7a1a4c57980b718fa51743c187c3228242b4b608277210a4d3205bcb95056a2dba00bc0b7002e0d5c50b416586425ac205bc01706ae02dc080c3cd034102de00b809d02020d5cbd883ad016e5602080caed002d03de6588bf881bb126410792e0816f0ad41668a4a802f005c91a887c802f02743eb89490742005cbd883cb2326087c8ca8e0d06be24b40c38f911a2e3b244f086110c2e27d45478727016e0a7c26b80dd18ce09840e491fb1a8237dc23c87bd1fee03dc2178101039e296a07bc10526ca297452f94d314a502deb3e948e802f02743eb83a1002e20f436e946d1af602dc007920125720f341d0809d002e1b7441e8d7b016e5924633809d0fae005ca3683a10dba20f46bd85dd01ee059400287bd0ef22be44a480f5025a3fdc5258a5b149e298ca1781e705f6424a0b2c5f5289903de8d2826a802f005c1af929118cd005e00b929106bd038640780b7aee209aa00bc3a1002e5104ae2809d2c92038407396cf00be016c2f680b72fa65924ae296cf00be016c07385ed016e25241af82150d26059407b42158b36509c6b78c1d1c1e50f449840f7ad9e5924349853312625dd4bb88e2e816f25241fe835f016e509c07b869302cb60b478340b78a7216641958585236a24c200bca3b013a005c1fe894913f60e841af84c9123237a449e982d262a21bc05b87a10a7216642ee97a92d6e352c333858502ea05cc10a8930816f02744a4982d10de24f498a8de912320d7c3eb83a115f6203cae88d4b0cce02dc3e9825b02c9132604e835f002e0ff4be983b312920e84264867f0ca616642ee90c48ca71ef43dd8653291e00f407a8a4b149e29149498a5c8ca704b4a2e87bb1fee1e0cbe18653128a0b7445f92491902208c67486f915162ea2264c66503f656ec0fc8c7b0c0a184400581e11b22132429c92028993002c3de94271bbe1e848ff84c91bfa195233fc01706ea071404e835f07fa) (ReplayFast.packedGroup 6 0x2d6c0d88b5b087a2db456581ab24562c7221ec43d16b512ce3008454887b257c21e84b30996179a259c81909661152300c4b312bd179e2e996648b1731dc4214513877a43d2265c58f16d111565248a9315962d940d48b1d13da602a21ec7a916d103be5b0899109f213c40778a4926d22d72214c4fd197d0c161828578883f5b24119824d21d10f7e422904e872f2fdc35c8bd68513146434a41698f6e057c94d81692c260fac214416987be1edc2f781691ade057cb3b92d7208a02a4b7687d10b16177429c9721293e31949a1933e82d316642c585391a2210f429c85991a2202a4220801502be488c82285dd0fa20a2490a81692ece1f44b7f85dd0a72527c9a19761083e20541b686a885131edc2cc85ef0a723444054844123ba057c8fb96ed0bba41ec946971107be1cac6e3933f111a0a2434f836d072e325a21fd2350a2510c62ee96ee85134a342c583a9291e0ea4a4f87d7015217740e282890402352c8c54289843e0ea494685dd072e0d540548599080a155c0bb944d003207f44cb8ebd1262279c15c89ea840307144b641f383562e22054c5990a72057c14487b90c2a184c302858b251a1774054839703e64cc4a1a92270b0a199c21f82010ab25d9c09b817724fe008c498848908aa10c408b84ad0fae203222ac6150c26177429c87f52e5910c63588531169a0856bbf916f0e8a458a100c15f0a7216643dc81f30b0a199c05487ff262250d4404875d087e489c998928d0bba0e5c2c58201169a23ec8b5873922dd08061aa85990a72057c14486150c2624c40bb80890402419419e96e084031d7410083d917f206ac5de420184020b2c59841f3a51a17741cb83550152193c19787e3042a1ffc40481f30862197476f8e411cc63b9431987390d32092413d82030d7e477c0f544319caa566a0f9c6690cc61d740f98e40842b4a342ee839706aa15640bb84cb2b3502a60af85990a7202a49138345067e5692054c355042a33842cc85dd015210c422a85e71b2a39540bb846d0aad179e10a8ce12b0e02a222acce12b0e17746ca8e55146a1b6c34944319c4e570c5ad40a986aa085467087b90b16057c2cc85dd0a724cc4a1a85850862199c21f85e70ef202a4a428b391262019c0bb8089146a155c8de840b16d22d745b3931d235611522ced077040642ba054c58b042a0d5429c859902be4cc4a1a87b90b0a10fc2f387f70ff633842ee80a90b3a28d475040a999c2185430985990bba14e430080a90aad18060bb89311c0a2ce22f3cce10c0a177429c85592ece05dc93f89311672521436d8cb71c0a1aac3908846842b0854135928d0bba0e5a2bcca370e7e1d0c8b343058e7a1d148af4215a51a17741cb821483e73b942bc87b90cde3b640f982112b65085637386dd0b16177413082150fee1674182821f12310c162ee858b0dce098410a87f70b3a1fec36e822f0b3214e40af828902d61504182852f0a5603b404184431c82375c6d8820f00e65cec42f8ec311124cec88c8ed8842b1b9c36e801702be16642ee85390ab25d9c10a93310b76562c40843058b3214e40af82890b164a342ee87fb0fee16742bc8ee51d9a3aac7208dd70e7e13a408185e71c320c145ca45e78b32154c9898a5c8b3b166429c815f051202843dc86150c264cc42c285cb118610fc04f92c08b1717740af964e899741046c844c996e62f041e38b24893308cc7b085431f29109616082bf14b910761aa9235002e159424c8355083a031c91a842489330bbc91a83551095107691a841c892b1df43c28b9685df0d4491a801705de0d542b242efa46a0bba237c393167910e604d86af0d5a172a217d3372e950bbe217966f06aa27a46f282ef01c30e4c070442fa46a0d5400b856506aa109631782c12ab510761aa8c8c87d32f3c47a8bdc8793176cbb343ad8b22545a1d3c0d31d9d0e865a88c01056a2e0a05cc1a5161502d628f95f8816302c405a80b916550e662ee96e8872f16648fd94d12d0a5d9a1c1c7a90b1e320c2d192fc8693536459343438b2a50aa199c3c324a903ce50780f301f63d72195c49526790bee6878d131a2a35b20f3cee71d82150c70b41d9970e0f1459041cf96022fea0dbc7a90efa5c5c9ab41b58a0a313204ec09d169505c659f8355159103de2c8859517f103863bf930c813b2ff45fd8ba716fa107456e408f8b8e16dc25a401781c203dc91a955b01ee0f24047809d0742005c10f82670ff6100200bc08f013a252400b80c701c203dc91a81b50ef2179c0db89e902e2379463681a518e21be458f41b795c22b7c57289271aca31c20dac01701ee48d4047809d07421b9cb088e1b04d503de07b80e1011e02743eb83a106be0c4ca52955a824f4004108902a81ef027400b81b526b65f4c070835f011e0c4c80987970ef2031c4a4858b024e249c07b945d039e1f020dac0e106be023c04e8323074206da093c58b024e2ff45fb8b7d17f20fa45d34127ad8227a4a2e942881c3023c3bc809d002e031c4a483a106aa10e407081b5024e0d54bb8800f24020d5c8fd83fd0ffa1fec1958e5b0976079a0dac09d002e031c4a480e106aa023c3bc81d907fa049ebe98b4b169e2d145a6969b29f1038604e8017018e10e4349835506ae4a4404780ed12921f8c1d0822f07e20bec1e583fd01c25dc401e8e57000a045c6fb84e7036a))) (q (ReplayFast.packedGroup 6 0x2e4c00b83a3083a006400f8e570042021ea7384448043107400b80ef122227f45b7401f802e006429a80ef0746007ca4293e70219007e00b80ef0746006429a80c70106021a00cc01f00421a940e2801701de0e8cb2880c717260064a7385dd0b325d843769369010f1a4c63c8cc48043007c00b80ef0746539ca25401faca22e4c063801701de0e8c00c85991b56521200ccb9117362e5459e8b970b9e1ea4a038aef171e36ec5c54013810e17b40098019003e25244e0841d004226243328973035e260c2cc98168043007c78a8018803f007c00980190bba5ff44c4401f939201d44b981a7134d006604880b50042007c00c89c8816b02d40108407010e102406687a723ea27246be8988816b00842038087081203343d391f501da007c4e48a1303ca275a010c60b012202d401086190dd2007c4e289d1135e1ad4424814c816b004c05a8086829b2724309860b0d1654248b5409192e627040d9801f134d008600f89c10026455c2d5401f9382274420e89c90b1e005c30c860b133e007c37889af00422714a6e890912065cfc4c740218ba627242c7801701de021c26584e70a4217944b98907035e128c4cd8982803f004c04384050812186430585db0965004e04889a70026265c00f89c501221854424860b029a1864374867f0026265c30e879b010e10240db9175059e1d0435a917112f64dacb6d401f9382021c20387a70fb625d2009c6150122270400981e3055a094c00cc23f1bc5004e15681e3029a270404380131afa27640d9897b01a2378a009c2ad1382078c2c781df010e102419584dd206e5fd427385e5120a49241eb801300321df4c0640199382077c2c784dd09ce17944848903261e006447a971114090066b888a028027270430a80130042007c00c8851141623d450c43d7877a4d5a195c2ad010e1c5404886150b161bd40f189c103be1874305879b080a06dc4ea915526ee0ef419542ad85722712129c1b312fd08fe04380130042007c00c80d100ea277a0f1c1e3057228ba0f1c9c13036021c6f180d113b905364e4808703c6146426e86f5080e053430a80130042007c00c89d12b6a0c244ea41e38122269c0488087080e17ac1eb41df8c2a173c2e98a26836f18540098021003e00644e889c90efa56d2048c9c1002e03bc33f81b701221adc4e240918c32005c00f862104a618540db860b0dd60ab441f8091045a03bc30e879b0026077c873904d0466078c0fa913483bf094c30c8017003e188430a81b70c161bac156883f012208b4077801313fe07d40ef823e855b005c077861d0c1618543cd8619003e45d44ff81f50c6a107a129c017036e144c07741b78cfe18743058621036e094c384883b2ce9094e043840904a6587c4cb801701de0ab44b9425387e2094c21e842912e6062c32942539356005c07786150c32182c37882530f7a32144d74253880a289450f866b12f906de33f8087080e579c81b87a70dea265c8fa8565083a1ef44ea89c91312094c4cf85370b0e4ddc1e38983279606dcaf484471355159600b8e310c2a159233fc61513a1132e00b80870812101c71584ca8cd70294afb46158c2a26244e08f15290118ce49c8fda8c2b18cc332801701de0e8c3eb86150a2519964da80868ca706bcc1089828c67270404389a7036606c44b98b0f1305185600b8619003e1f6c1168601879a33222f5ce712c8116aec0c89a68acb005c30c860b0de2132a2a2c58d29b5144e4b982c71389132e00b80ef0026182c222884d209512cea0484b50a321baa22ad48501dd11166fa826784ce03ba21ec0870a321c6426e4429810e342428c934a87af269c4b982cf13890f063fd879e84d309a411f80ee877f0e9c08643b59212240c4839237120a49246cf43838f521a144a39404866b139c3be85372d5615140b684450bd1064e3d49781121103be0c98acb066a2d6c72f833516b603bc22a923516b20ed49a2433588aa0cd458e8b65083a22f219ac335032703bc0c9838316b646bc1aa89f88707064c5b680ef07720efc5ac92351639064e1c18b1d032656fc5ad419387062c7407783d716b2064c1e08b5483272da41eb8b590f561f740c98b6b27420d5c5b38b570efe2d942e9972929f22bbc27b8b5f16ba17ac5b043d7883a2d921c1d1af01dd064e07783b303264b5458e419396ca03bc1d994992c1d03be5b28b6901de2d9c21e841d0b1e2d642148b1d02ae0f5c5b68b390cee5cfc97e8383128a16ac27b85030a12220c0c98b6116be4e145ae43d7887a10745ac858f01de2d9c25983d716aa216c59c44b3887a10745ac87ab0b1e03bc5b3845529322dac2e98b390cee2bbca03963316ba2d849928b54885310f420e8b590d421152077cb69087a2d9420e8b5908aa031c5b5858f01de2db49ab896712065d7c25940ef887a20ec2148b65083a2d643d58455018e2dac25982f70efe304c5158289079e15948a380ef0f3d12ce21e8b5706ae12ca214cb5f087a2d9420e8b5908aa031c5b585d3167212cc981842916b912ce21e845516ca10744ed443d96ca2da45ad85130966144c5b587d7087a583c58e84cb07ca06145b389372dda20dc5aa94cf2f06390a289cb5b0a262db4434922b3001144e5ad8455132626440d881ab15962c74bad8d5716aa144c5b144cb88aa13dc281850916c22d7c9428b5c887b) (q (ReplayFast.packedGroup 6 0x168c37b8aef168e333c5a14019803607641ab801902d605c45a781a7018e163c5a687ab03be259c4b58903121a269494494dd0f7a055c5a141d982d6006c0638357034e005c0778b4d16a205c459e8b4f07261adc2e981d8834f006c5a54157a6d22d12063c0130666069c41d852706ae077c0638599079e22dc36b842b0ec9031e063801b16a20ccc3de801b169e16241ab80c70f3e149c0d38a8d107605ac00b817116762cf494883cf0512515458d840105e641b40ab8e1e834f0fa400d801701de069c3de8b5306ae2d3c2378852834f0c541ab81a6862b004c19985db0e1e166429c8527018e005c077974f022601dc1ab835502ee3b8493183152d7e5cac9e48c65162e58b473280912ae20fec1c443e9818e006c5a84333818e006c0b58357002e03bc5a88b4b168a05c459e8b4f0ba61af41c981d98b1e22c200dc33307460fa400d833303fe13741ab801725ea531c1ff80ef29ce339435286eb0c8a0f241fd837126020d540ec81cb20d2111c83f43e9802613741ab80170036539c1aa833303fe0fec1ff842903be03bc3ee8831105e1a7c9508645162210f40e583e920ed137619983ff002e03bc680801b06ae0d5419984dd002e07fc1ff80ef238a0ca454b8d8303ba0f24302848d18b20b0466f44dd87fe07fc00b85df080a471422ac51d2c4d10f600b80ef05822e52214c1df24f61a4c0419369284e362c06e43338036005c1998693010610a496391ec8853005c1ab833324f61152199c33306aa0d5c00d801708524c64a798d8303b6539c0ee85352776003c30483cb05ea043420092b92a6a46349e1883e88530ccc00d801701de331421489311b020432214c08307d331f45ff867917990cce1ab801701de021ca2541e7851607f20ecc1f5002e03bc5ca8b990d6e137200dc35506ae004c00b80ef03be4a440f381d9079e4fc441d96671e161c5420082f307d2006c009929103b24fc441d83cf1e161c5400b840105e6077c45b97f903ce0ccc07743e980fa3852199c9310c76412a00dc07718ca2c543d8801b2b0a1cd482542f383b6574c54b41d983ce005c07781d92896076400b80ef03ce0ffc67241d983ce4a4400b80ef266e076c04394e70652077493d8327152e360c00786050c120fec1ff848d05ea37dc0ec8e53049e10a20ecc1d91f79079e94880c7002e079c1798535297249ec98c94f31b060f2c9f88f0d2e9e10f465a8df70f7a0ccc0ec839e86671ef400b80ef0c320ccc1c9824f22690cce3de83e917f50bce00981e703be031c00b80ef0b5a100441d9571161a52140bb817d00ee01f43ac8c650226026c048924d066614fc06982f3298e20ac692874724c61ef424a8619173107660ec8b9a8c331e0c3c28c048b5b0ff4258c0171c0a03ba223c7bd185a111c6bf8495078a2eb20f3c36b06e2077c0f3822906660ffc00b8117021a360414a84b129ce19ca258c01701de1d7493d8d008667004c0bb85ac83cf005c258801707fe4c0c29a8371018e0ccc926800d0136044c08685210a4e1d5c0bb817d1bf24f4c72a855b0f7a17840f3871e8667005c29a83328c2b200c422426b84d611521c6c393071a2efa309c0130afa15dc02d8c651896008a306c1ab1815105e20b8d311a7a13cc6a4460b835a303a2f5c1b1159116ae68e96171539162e6528b1a8acb21247854513846a36da17dc1f505f513763de81f5172a2e645c985d709ba03b466c92911fed13760fa838b172629345cd841d27e62e1c4ab88ef249213749aa932d03b113760fa8b6e8997172c3e385ef0e4d12ce72082471bad128e7ed8fc50a863daa223c1f50f7a12545cc4195a94640cc0ca8c5a881352341b29340880f36f41238e2083ff102400b81f5080e4c646c183ff088e0ffc00b840703ea076c00581dd0c0a360c98c927b0946102499b961b01de132c3de84b306e20e8c6658b09182a1074b6093bb03fe599c3b9824f1bed132e6d4855b0b322c22259c2371b4608fc2a18da48947101c00b8328888f005c07792bd02de093c77d4429a1b243448438f2321c210a47cc441f889e20b2204c409080e586c1ff841e887b360c46b441f802e0ca48ba841f221a0c0c193902e883f005c077836b083d10a607f844f04ee20b220fca871fad10260fa8b95002e03bc16081f51679101eb0d8405802e03bc1ff8d00866734040774331b06236d2195c32b049230d2195c2491fa90b3e00b8ce501dd0ab616782ad065613bc27c8d6086571e44167cab1059e13dc27d8aac859f2ac4555850f1ab90ab66b48a230a0a357a129c24f1f0908feb178f9483e71b7407741df834e077c4d141e38ba6163c32d41df83c626644de81c5038e27340f981df13a507ce1c785d32c7648d44ce923b0efe271a0f1c1e3036226f20f1c1e3038a071c4c08987030a5d6c726899507520aac07741e582be0d3a0f1c1ab1379077e655963a836f41b469741af838a0704b5b944b01dd069e0d383ff034e0e8c4cc801701de187c0e281c10c1a071c0d781b71cb2077c180879d2891077e0e281c10386071c7ba8e59066240d411a8f6c836f0fec0d341af802e03bc0d78a090c3e18343ce8a07038a07043bf90ed046241fa0d7c41d1379069e976801701de07140e083fd1c45053665980ee819b1ebc19940b583622b3a048c013038a4ffa010d22b1735007e0f98b208033) (ReplayFast.packedGroup 6 0x2036117924c8fdb08bc74b47e9a8f203ba3f3c22f1b051f6e6f780ee83ab075407747d3845e38b23e7c22f152d1f0e1178a948f77584407747b1845e290a3d3c22f24b9180e1178602847b08bc11e479b845e254a3ccd75301dd1e56117963e887b10f40774327845e0c9a3c8c22f24f51c1e11787068f17406c0774329845e0ca23c3c22f2fd91c2e117870a8e0708bc3814781845e22723b9c22f266d1d869d780ee8ebb5f4c0774743af6203ba39ac22f2f051abe11786ae8e5759a4077471f845e51aa2aac22f0aa91c763cc80ee8e135b8c07746f7845e5a32378c22f2d891bbe11794568ddb1c7407746eb845e5502373c22f2a911b9680b80ee8dc708bca9a46e1845e539a36fc22f28891b76a2680ee8db308bc8e246ad845e1ab2369c6d301dd1b46117917c84bf097c07743a9875203ba12ec25d01dd096e12d80ee84b309640774223844603ba113c22701dd088611080ee83bb08bc0ee41db845e076a366c6cd01dd1afe36f80ee8d7b08bc37746bb845e1bc2116c22f0459099613280ee8d631b9407746a98dc603ba350c6d901dd075e0eb80ee84c309840774695845e1baa1d8c22f0761087e10f80ee844b0894077468f93c203ba345c6e701dd19fe75180190cfd1a26a3195808d070ee4a45467f8fda297233ec01701de156c24c46738ce62eec9488b308ce719cc601922b166119ce40c95788cd71ebcc178b0f17c91996be080228cb706cc5fb465384ee557a31ac24d1f99188e4f486771d45180612582331ddd12663de83998732092c1268fc11faa150c7b443cb9bf612643478235200a150c860431d802e3c4c1e58017074603bc3eb831d06ae0c3c95c94a524de165441e82c11d450c761e5831d0746005c0ee81db1a66182400782f528d10f2e00b83a307fa5fb46178323061e00341e5880e8933092c24c43cb802e0f2c92687d28b2b319c00c955a8a6b1f5c300431d802e0c741a894e6863b005c78983a3260a0f441a8831d06aa45fa18ec1c10746005c07782f72fda539c93d81dd03b64c64a79883d0c0a1824007831d0f7a14d417a87d7083a188c5fc8bd70f062d2c5fb86b9140114d600b82f703b600340ee860729e6539c1d184452f424ae48c64455a38a539c22a40bf90ae02fa1ccc68f049e4064890854322690cae00b80ef265a5214043c535010d0926894824920b905b6123832a82a3055c095839902da2fec3e5801915ba2cbc2ca8b4b02a22e9c1e2937121ea4bf43bc87bd0cf6497c5e4415186a205421ccc15100324cb41a8809c8027004c1cc420180260802311c0130dc1035e00980d681ab004c06a4135802604d2310c0131aad187e00987948c3b004c34142e780260b9a2f4c01323c116b60098eec8b4f004c85040db8026036a2cfc013174914de0098c7289bb004c33e44d980265d7206cc01301b1130600988b688ff004c26c446f80265b82223c0131e9d10f600994fc8857004cbc2442980264eca0c0c01303010fa60099358878f004c6b843838026169a1a4c0132f110d0e0099282866b004c6a34333802646fa18ac013268d0c260098c6485e7004c98b42ef802611fa144c013255d04e6009813883b3004c95041a7802646720c9c0130c45008e009802282a305440b68bfb065e006456e8b931c4a0d0c59783c3265a2df20a8c01915ba2e4c0b68bfb002e03bc3bf882707262e9c4a392370fd2484c3598bf70a4e0544597851707a105463bf859529761bd400b80ef0726209c4a392370fd21acc9098bf70a4e1d7c3b0922d0b3e251442987bd06860ecc3d4801902a20f1c5be971317c64a8c5e4925f1ae61a24b829654825704ac00c8171883a0d7a095c013083a05c42c7815702da4cb41e688bb02562eb44ce8b7117464c5c37f8aaf297504ae009817103ea055c0b683cd265a163c0d3812b26ae259c48193e5155e4bb498b412b8026055c0b681710032107499683cd034e174c45d81930f520f0c4ca8b79167649dc98b9407072a15c409587810f79069e00b80ef17060aa45a84193a65a006420e858f15a22b8c5668c4112ce240c1e680130032260498b8aaf261d05c600c815702da05c420e8ad115c62b1c95489671206064c3bc877d0f7a497c56a93b11591064e00c841d15a22b1c954896712061ea42c787c082e3055c0b8801922fe055c0c985d3003205b43d4801701de06940d3862f0d6e2bbc39d8b272eae1ef20d3c15702da064c0d281a700321ccc09587bd2ab62614ae39713165607644818abd27620d220ecc5d31212546cbab8b26834f107459141938032212a0b8c16d0032005c07780e1109505b66048bfd00322b940d2816d166e0f34009841d28ba274c2e9931711762d4c5578beb2852501c2788c03198e2f420b6c013083a174c2c781df166e2ebc5cd975f079a26d44a7931717d62434668415797be2f745eb817102ae06945ec8b2902561ef4009841d15fe2e845bb8985168904ae3be85370ba6165400b80ef01da064c1c183ad2866268419a84e7025605b42f483090e76130435d838082e3006456b415780322b5c5ef8bdd0b2a1ea43e58bd7168a0bbc0d285d30cee2e84594940725fa0f0c99689b516f1031e5828baa80372f2c5fb8bff18062f942e7945d26f50066063801b02d6069c0ec8b4d02e22d3c9488b1b0f5625245a983c50032488491f88231676)))) (q (q (ReplayFast.packedGroup 6 0x105c1e988f917ee31242788c5291f323e446684f3188d23e628484f718892376273868b02260ab2354c6b10d523ab427448cf822e29d2466cc5107a634f2458ca6d07a62a72429c3d3265d1fde5ff83d90ce50a0e141955e8fc3256c5fb47bba17e0c0487646c5868a0a8a2f1c1370045115685b903f0602424a1e9c1ab2b525ce45fc42a785460d9c153412b83ea077c12e88f90879007e0fa8b9303ea007c2f181850fc2005c1e6929103364e040678b6f02560f4c1578b948257007c2f187e103ea4a449c08185079a066c0678b6f01a22e3c91a8b870f761b145cd8e6902562e5a00fc1f50316007c0fa84551fed11a629284688fc31eec0fa8b888f771eec0fa8b968f770fc40fa801f03ea1eec5cc83f103be0e2c3f08b9b0366214c0d88acf149a18845c847bb8f7606c40fa8acf07525d6c1558b6e8fc307d439a47bb8356178a39ac3e525aa02d2362c1f507462e222f1c1f51641115600c917e87871cd4bc643b5976a2de415c8be4875b5b2c0bf439b8fc21f0a0cfd3610511038e45e801b01c61bd4506932d19f5060e190814a820f0ee446e40e3a65a22f400d80e3020e2e1415c8bc0820f115445e801b0af2038c08381c10736067c5dc8b73075a060c3968bb509ee0ed48b1858d0a4a2ec20c1c51b01a2060c4f243b58ba61f2c27b85e5273e24121d6c58102b6059c7388ad3173a2ed42c883c30f5e13dc2f3419f88aa1f2c45e801b0af2038c0e08185033e16040ad81671ce20eb42e982b9159a2de45b8859109ee30aa0cfc01b076a174c0cf88f3120a4a1c36296a7032e234c05980d10e5a178c3dd88cf178e458c08585e88f7714949b488cd22c51b1600d819f120a06c42e9928715aa14941ea872d0d8a2b620cfc7cb249220844bc83b3033e02cc0688cc116f10e6e2ed839b17da006c5dc8b7d12f2259c481974117f10ed65dc83adae6e006a1cdc5db0b9a16cc00d87bb07361fdc5698fe9075a0ed45de43ad8b9a16cc94383ad176213dc9328bb48fef0e6c51487f703624a1ca8b8ad509ee499456c47f7920a0ed44aa47bb8bb617342db87cb0036056c9808197076602cc06888210e5a25944b58685121a4a1c2f18bc717c21494362c4f722c5178e3538bc525fe04d40948cef171d11569968107117a038c00d8ab7177d060e396982d127a39c4b22843b116214da083c8bd0036060c2ef87e30af2115447d868b0f761fdc8fd82cb0be2124425d85bf0b8e1b1408390e90e821ce487292df21d5041e076800310ce22d404b810722a20ae42f146c58b8e16fc7eb87410e723f4c96f8fd8820f171c2df80ed0be2000c019886710e224ac362810722e61cb48cf8669019e42cc4a18fee8d8b18c436248fb88aa22f4162801a8fef07d43fb445591f6177c2bc84550af21d7247dc57903ea23ec3fbc68b0fd21fdc40748fb81c622f45a088f78582006a0c1d32d03051fde2e285df0fee1e5c25d980323a11c6e1258dd48cb706141f09468830715e43ae8579117a1abc3eb81852c061c6c396801b19f63b8a071c57926b6060c071932d0af222f4459872d002e006c67d91730d6e0abc5c14183917a038c99680170af21cb400d8cfb13e1038e99688bd0a3603442428e712936038c9b081830cb6160473945798af222f418e883e91bb4b245d348d9919e2f8c2798bc8919f142427b8bc4919b13dc5f048cb87d2065a2bcc8bd108d0c1618287410af10c5630784870629060e0c19188917b149c45e8112919319043af48bd917a1afc3238527118b21fc08b48bd917a230e36c974a917b030c06481c10f160114011862f23f522ee32380af0d7d1a265208bfc8cff06c456a466b8be251d432dc1c10046011425a462f86420c3c9a045638c56113c56d45359f563dac1818fda872b055459441a596522f5c0aac1ab1765006e21f801b2522196a00dcadf17ee006c0d283951661006e21f8bf7083a2ea456f81550a6a1ef460189c307462ffc317856316fe0f0c3358945120a5834aed867109ce56044da83cd24ee006c17985710b02380a335c41d17521ebc45f9249066e4db416e87c92949158e2b1862e8a6b300c21f8bf7002e14d45ca866b166217c49488bff01c230041e681850fae0e8c6f883850d121aba335c43f031619fa29ac43f0a6a196e33f8b308a6b14d41cac43f17ee4a44601841d17fe0614ac09463072a2d3229ac43f17ee1e5c2ee929115be17c40fa8539002e14d49d686ab265a533221fcbbb0cb629745fb89c303562cc421f8bef0c42325221fc65b087e2fdc0d58b3114ba19ac4e181b115be5d6c5878b7f026a006a21fc43f17ed19ae5fb81b115be2fdc0d58b31246a196c5fb81ab16622ffc5ca8c0314ba270c5d4975b16fe19ac4b38903134a18845f7422f845e3c4a22ac22f08a9021e1178086916f08bc46e48b1845e31aa453c22f254910e61178438886308bca8040ef886203ba44ec8cb01dd004e00980ee84030804077442f845e10ba44bd5d901dd223669580ee8927124c0774889925a03ba00bc01701dd1fae11787ea8e8f08bc3a3488591fe03ba441d72501dd1aae11786aa90ff08bc9f5487d845e33ca434c22f2631217e1178fa690b708bc6704851845e3552426c8f701dd212e8fc80ee90633b240774827a42203ba411ca8f01dd167e2cf80ee8a6f14dc07748139af603ba26ec4dd01dd) (q (ReplayFast.packedGroup 6 0x4eac2f4879e863f014400b831b04da0c7c350801705f214a493f87590eae1d34399825d04be03b4294904f0a1a22d445482d707a62c9c8359077089e3c42286c91704321a747bf44e989d2005c18d831f0636005c40b44e984be037c028826d04ba13a47bc90471ff6025c51f891689d3037c00f826d04ba239428682ff2172245c45091c109d21d54880450d81be09b412e838b200e245c45091c10dca1d5481344e9803e0e2c88c88df0dc90c7e0bb89f6820f00c407f82d5115a47048bc9119063d014602883a909d20c6c06f825f003e07d400b969d020e27dc0bb881685f7007c30a945080a301441d4975085470efc17c41f1802e27da028c05104ba07c415182fb054912360868e6085f7005c1a283da83e30ea4274825f003e07d400b81f110925a740d441f18636005c4fb850d00a20ea418d825f002e07c417c801f02ee05ccb4881f503be031406585e92826598c58895130c2a41fc4298c5483e30ea40bb8173002e014417d850d2d460c6c12f848d0aca07c406282f8891b00ac0188ef50e7a3be20f8c1f503be007c49882f9091a07c42f4879f1092214c62a83aa8acb05dc00b816b08860c6c136825d116215948bc81b90c4a17dc31686371946169c10c88a110c201cc7a0957b1ea1169e86b957b21c5159600b831b11620ea402882fb02d6110c274826d04ba221c44788b510c6159437486970432169c65180728b4f3c8439e8f248acb166c0b58443003e191432193a301da2c4403995130c2a3cac1808f5680a30ea4b5184e9002e1a7ca9196990c8a01449ed829d0a1a135c97d810b0e4e52841ed85338f6e0d3a028c01700a20f6e0fa835a836f007c0d482f9115627da028c3a92a46190c34f96a309d20c6c12e825f003e005c1ed829f03e214cc30a872703520be4086851f00a106a60db81a88a670d2c3f741a9a0b206a4888450dada614ca283c65d0cc60a8227dd039021624c2276d14720d20c2c80f44e987525a8c1b783650636097400b84e3067e0a7c150869f257e1c9c06982f889c707d4270c01706b51376bad8395a65a182a083c10720e2414c1818ffa820f041c87f82ff20490c7e31b915a86374cac06780172eb6182a153d073204e0bfc88041a986164052083c3010616403a06fc31b01be2f5c18f80df03520f4c153810709ce005c35f8bf70a1a13ec1ca84e90b72311a1caceb717c50c7e06f82a714b5037e0d481b306360a9c52a80df054e2ba415386bf14b906d60da86bf063e2aa427b8aa6863f14242788ab2836b2aac2788aa481bf041c27381b501be138453d84e2836b0c6c0d483d3054e041c18f88450b7206d4534431f863606a41e982a70d7e06cc534431b83520f4c153810709ce0c6c18f8505072a46445224395863e13ac28282a714ad0c7e1538a5b063606a41e9850709de2fdc5f191e7165d0c6e15382ad063614045e4431b854e296c156c50509fa294a0d4c2a7002e06a41568da70a0a0c6a156c1a9002e041c1538bb9002e0ab428284eb1536479c17c41a9802e041c15382ad0d7e34dc54c831f09f234d48f381a9186d0ab61ca82ad0b550e561ca8a9d0a0e2fda1cac5050a062a7a156c2ad072a16e440d8d38872b1aa469f8a9e855b2fdc69b85b90d510a9e00b82a717720f4c153810704ba2c6459742a7820e005c1568395054e0bea1cac25d020e005c58c84e7072a13acb44843f976a0f4c59543958d7e005c1ca43e383b2544a17dc43f07c61592153c017020e139c0fa82a71422236417d80cf11b2139c398811685f7005c088871d11fd0a9e1568733020e139c27696a301a60444153871d15ed0ab608384e703ea077c345880309ba169c281850909da034c8d38bc2820f208417d81070e320ab4273801b0a1e1424b44801714a6237447dca4507a6294246ec9b914a92116422850f0a163122422ca670a1229ba410c2fb002e041c2738bd7177212141e98f3f165d0bee083871909ce0bec5fb85072d12296a17dc1070e320ab4281801a820f0ab417d84170b4e1bd4359838b002e21145eb8bfd17722fec5f192f90f960f4c2778957165e296c92480cf020e2082422c017108a13ac5d9801f17ba2f7c0f18bda908b2f4c282884507a6295c9968b2a908b005c5da45a783e6006a20bc41709db140c27b8bd2882f2f5c2768be285f70ab435f801b002e139c17d829d02260f842d342fb855a1a7c35f826d04ba247420b88d90d3e1afc39380170b4e1aa434586bf108a007c0fa93c924be237417d8fdb0206296a46ec50f09ee2a0c55a81e31571169e35483d309d2143c27b8a6a882f1afc12e82ad0d3e247439386670cba005c27381f5019e105c2d3859b119b005c1b145a783ea169c23e42ad8e2e0b4415648b1982e0f4c64846a98d5234f427d8a9c8d53143c27b8a9a89d3233427d88b085a3005c74842ad8e2e1c9434f84e703ea005c16886b10d5213a415685a781060d8a168c7170e4a1a7c0fa81df002e07642d3847f053a2374aee841705a223e447d8bf703521f846698a9e91f7139c47d88cd09f6044c45848fb89ce143c27b8a9b0222020caea48f9987a30e427b8c3e85a3005c392871703ea077c2d3841708fe0a7416884e707a623e447d88cd09f622c408888ff81060d6247dc4e70a1e13dc5358111010606c457548f989ce2fdc62984f9036229bc73b8ade882f) (ReplayFast.packedGroup 6 0xe600b89f705a2049c012825d04be005c01c858b02fa05d400f8285035204ac3d182f90106037a142c28505f2020c14f40df99ce037c18f904f207e09bc5b9431f8422080c7318cc3215d0a7e17c88530d2630442ce4285867e56ea10bc33f050904ae00f81f503525b3440487a3241a16643cf40398256049c0bf859b0b320b4400f801705f2045c4298039165e2ca45938b2d2ce22cca095c1f5002e15dc2be815f02b204ac1b682f507520dbc10b969082570b44093825f003e005c18f81a8824f049c0958017259904ae0938017025606de91a858a8257005c0938e9102f605dc0b9802504be07d406e833f068a04ac17c85f11cde4c02095c25f002e3a4406e8025003e045c08682f123660bec331886d244d049e00b8e91024e05ec0bb8173004a097412f86b3002e04ac40487a3063206dc19e85f119560a7c06e801b07162cec1d08b3f16a62d2c2e988ee867b049c0bb812b002e0c7e17c811705e320240fa80392d3906de086935305f104ae093817b02ee05cc012825f002e0ea4028812b06ca0db41b782f12d5e4b549c39691127a06dc10bc123102d06de00d85ed19f63b92095c25f002e009412e801f025632ac0db82f901da085a14fc05d296d085e10b829f217e44447d58f2b012e18dc01880a7289e551210bd04f1f063c4404b8027014e219c45a8149042e41f413785f3207d0a7e18090ed1fb60eac04b8031014e21ac43391c1116a0de4a9f4051803e07d402897788257007c095804b053e2c3c2e085c3123d0a7e00f82fb0256012c08b810d0a361354b6e4205820e0a7c18090bf1f563cac1029092853f43b47ed90b7040a3d5a095c01b0e5a33ec83e8107a21e0c048bb40f987a629da055c0f92a7d014671f83011dcd00e6256868b0922009412e825f03ea005c028879f020e04ac8aa90ed20fe3f6c0dc80970072521c443888f088622d48e58149015645dc07693f90c6504ae00f81f519be28e415c8cdd19e21e1467e410783ea1e7c0838cdf059628e2083d07f07560844b63917081bf0f4c158860d184d014634584af095a1244012825f03ea1504028856b1c820cf492c820f04064f246d895c11cc5014629c8017095e12b4012825f03ea01441b185990aae48340bb80dc80a314e42a084af095a1b4c358868b03ea005c1b19767278a048c028868b002e12b43588491004a097412f836d06d2061406f81070826436c8a9913d04ea04761fb8b72820f005c1ef8f8320fa41a404b80ff07ee159a06fc1f52f9224f43ce81b680a307d40ef81d9270e1f741b48122804b01440128177007607d400b8143023a1b1a012c02501be12bc02881f503be005c14b8173020e593c09b80d90545041e2718051052e05cc08380250d1609740fa81df02561e7c91e93ab0a6d0a5e0fa88cc820f07d400b836304be041c14f893100a205cc0bd8017004a1afc34586b10da6037c14b84ad03ea077c1ad839d0a6e1c9c29e87b3063d0e7600b87232b1214c4bbb8383ab2e23f219ece4108263b0a18fc5ed24650a5e0fa81df052d0a7e028817b01be009436986b10d7e07d40ef8017053219a429b829f1d22236a14fc53d0bda134c3d6835a824f07d400b835c820f009435f80170d621b4c748812701be09740fa829f020e005c0fa8363004a1afc358805102e6138c91e868c85f73a3c72083011dd10a7e32e839d0e4d049e0fa81df0705037e01286d30d621a2c35f80df04da097412f81f503be005c093829f004a1ac434586bf01be097c0fa81df002e3a441c196a505f50a7e01286d30d621a2c35f849101be09b412e825f03ea077c00b836d06ca0dbc14f8e910a0e11fc29b801b0a7a3b348398fcb21be1bcc0188097122e452445088a52382472c0dc82cd01550a7e13681f503be049e093829783b21fba093c61520e63f2c86f915d2232481c48b4051804a005c35f8e9100a1048e257920e80a30094369868b0d7e097c00b8051095e129c09382970246184429e877506da132a091c02500a212bc25681f50d16005c12f825d0d7e049c14b84a703be14dc1b286690e460a7c091831f0682585218fc1f508120bd2091c1f5063e0bd41ae836d06de048c288833c863f07d41a0831f06c60cf60bf810b05f10c7e0fa81df063605f42cd80470a62323c1d3431b83ea0d8a14bc4af095a07d400f82970351049e0128051095e12b4345825f003e005c09381a903ea0a5e3cf85570b320d8a093c25d03ea005c083c12b06b5014601286b10d16037c12f81f5003e41cc813830b05fe45948f49100804b009402886a103ea077c0938dff0ee21d343a587490e66037c136825f22ba41cc7e58211020d049e012825d024e18440958365104504ae19f833d0541049e012805103ea005c1b2812b06b5009618d801705f2014418f829709d21d643ab874d0e6609b412e825f003e03b42948127004a4f4c7b241278aca049c16a88ad1152470445a850d05fe45e4316902a8a1b14348274127824e0bfc83b82131e2115967d590bf1e56443c88482131c950c7e02884e90e9a0c6c12e81f5002e0be4085835b054b1b1415242978636005c17c84e9063e01443a686a1002e1d643ab8733063609b412e825f01da14a493f89f71156042c14b893105aa22b445491c1116a06e486d89171f890a5e45580cb018a07d40ef81f3002e0a5c1ed812b02be))) (q (ReplayFast.packedGroup 6 0xb1c038408b9b0a361c2e540639f3e08dc7eb403982a227a2018c23704a608fc7c98f970ca63bba012c6e30225000601881f5002e000401292d506b1009691a8001802e00942c5800107a60ac458f400183ea00940008217002e00e40f981df0d9a1a8401880630b161324421914280c70764b8a84c08097110c045403186ca0006018802504ba005c00082f100c500060188001009600e4399825d04be07d40ef853d00225ed46c78db5087a03ec33486631c7221b472540638062012c01281f5002e48340bd8362806300c4000804b00721ccc12e825f002e018c81d8f7b209209bc07f8917116a22a405f82d480c700e400b80010096009412e825f03ea1d5c3aa903f1f06413c07f826f149636641b1403189c60cbc3388001009600e40f9873304ba097c00b829702ee24c40fd903f1f06413c32b826f01fe35e40f5400183ea005c1ad804b002e4ad40bc803903ea077c00093ab0879000612f80ab0ce200040318017007207cc498804b02f60094018828502f2097400f87b901be199c0db820481bf19bc3a5874d0e2258d4a28847d01fe037a031c1790156012c01c81f3004a097400f8017037205cc0bd806303f256440fe834b068a19b4bd5972110861eec083821104ea2cea031c04b037205ec0b98179007207d40ef806309c60d2c0fb97ab0eee10f20dcc04b002e4ad2000c031009600ec0bb95cd009605dc01d8031015600e4399825d003e07d410881b906020a9c101865704fe3ea47c7869d000224fc221938b1eb109fe32b82110c5a005c88c827f110e224442b890106ba1a041978443075e4e2c7ef4203a12242041018f86854f00e43a59093007205e43a5801f067a58d20dcc0ab009605dc018817900721a8435f873304ba07d40dc874b054e3f6c19ec0ab0cae08440bc825d003e07d400b9119110e215c1ae832f0f7609bc0f542a782f2097c22a801e837306e48448f8d216a080e04b8203223106e61088177007618b400b82a7037254fc7e18f9d24fe110c00042a78cae221c44888571202346c340844306ba4e2c19783af1fe100c601c81f303ea005c01882a70e96047608e8842854f05e4b1a801e840b081400f40318096097c00f825d02f200c407680ab0c5a0844a9f888f239600e40538097002e07cc3dd870902ee27dc65588428407481c0a441fb8e9606deb88884282f305e400b81f5036e0d6a0bcc1f50072012c3d180ab0ce2009412e825f002e02fc0f98017063e483421185bb0b7a0d141c440ab809600e40f9802504ba07d400b80ab040607ec0bc87a305e20c7c9064179803e07d40bc83011d0a3a0c153417983ea3b4c76a820f241a3d440bc92b483f702ac1018039003e07ec19e83010692456c3ac9170869302ac10181fb003e0cf41808fd104ba438c01c87330206392c8b6874b22e10cf60fd80ab040600e412e91071f4a42ec31b8031012e45e444388b5029244143a5910883f702ac10181fa863f15343cf42f18be217bc2dd85bd2aee0e220fdc03903e600940fa81fb279207f20fdc0390d4207cc0fa879d00ae017401c8733004a097430881fb068a0bc43a6875922de3f4c87280f31c950bc6012825d1fba03d44674203807207d40ef8663087a14f43aa804b004a097c00f801704060bec153d20d02f64ad2101c017007207cc331875700961afc01281f503be25043cf96e706c657040fe85512c6e4ccc00a83488157012c01c802504ba097c00b80ab0e921d5410182a703ea00e40f98c0d002e5b9c1ad836302be4c0c1a783dd05f10a9e00f8455040a041c0bb827b18de31a40d88af0840700e43aa804b04be005c0fa97e901b902ae153804b00721afc12f801f002e02ac8468f89060242b44a090a305a202fe4988177256902ae153804b00721a8435f873304ba007c10180bf02060b44178826f05aa22b445491c1116a02aa178d0bb0602169a168c103092e06e444791cb000502fe101804b00721afc12e801f1f4a3e5c1808fd112823efc4458887017e3f3c3a58fd2854f00e416882a71f8e1d647e942d180721d5c3aa90ab00721d543a4875700961afc12e825f003e080ca28916321be250405f9149110e222a153c039054e42a43ac90ae854f00e412e82030e660a9c8ae90e50e9a025c07f953b22dd0a9e39987590e964374aa79158853f112c3158d44850b29e464841b597aa296428284ef1acd05d67348bb48097012c00b807c824f4e34421407d83ea4ac2025c04b0f4600e40f9825f03ea005c03e93c9298e1e7c093876d13ee166417c85211cca4b9a07cc0f914c901f600b89f700961e8c01c81f5002e138c647807d05f1049e00f85ef10865b3203ec15f0d7e07cc0ef811702264c0c03b807d08524f24a63879f08821db42cc97a50b5e1612025c0390d4207cc12f81f503be005c02584d9023b5c441ad40df836a13f42758aa68097007c42181a88073037c01c8127004a097412f801f002e047465586150036012c0d4864302ea0a9c39f829f050a41f214fc69f0e521cb4a91843b1ce10a1675782ff221d05d612f8127003e005c30a82f10351047600f8809100606a206fc0171d2200e4093802504ba097c00f801701be05d41b2811d209e0c2c87641758072097c09380df004a097400b900b06ca047600f84ed04e20472095c1f506ca523491a82f481bf4cd41b683650331) (q (ReplayFast.packedGroup 6 0x11dc06d8243026636cc6e480c11e9261043ab950b11aa374400888b504ea1a741bc8218818314e42d885c1102a373c0608bf285fb028c1ee85c303ea191c01e85c1061e02bc12d838684ab07d412a40c18a720bf43f280c117a90f7605182df03ea17042d888150a72036c5ea8bf305fa04cc6e742fd85fa127475f87e51d250bf66e087e51ba5036e051824301b604cc05142438266374a06dcdb30a863722051c4130fce0704209803d0ae615a4b5984750852096405180112e060b4416f80010876007c00b853d0a7e15d42b482f901b604ac29782fd080e0f7439982428147170c2df853f00f2042c05180228877005c3054429882600f4b2b8413007a070429f8445085201ec11280228853104cb5985c3002e15cc2b48475007a15dc4fb8197021657ea209c413002e0b44b188362882715a42b9879108f50aee15d82cb056a2dca203cdb31ba60c0c6df43dd9c223b6c1818e8685fb3afc70583031cfd0b7e17e82df0b7e16c437084ba85fb0b7c17e85230a4a16fc2d884bb03ea0de400888b3063a1e6a1c0c01106f308d41198dc085bf0de416885bf0b6212ec1bc80170aee0b7c50e965686f316fc2d884bb0d16005c17e8523064221240998dd4860f005c16f42fd8b7e16c425a42df8b8617042df85770b62182c4fb852511a6065c064866a85a3010440540b981721b0a118c4070462144a167c23504964302160c2331f2906367cb82331f61055e0ab82331f621cf47da41579f361cf47cb40b9848a36d2046c0b9011a05064f480190259023605c801705821af416788a70d4a1aec39986470c8a0f7441d874b0eb2190c31d83ff105633140ab810f079a0d5c51094a318b62034996828d169e15c42c097e51bee5c0404640b9802e0b3c35282c10d76191c1ee864307fe20ac05c87bd0bc21df416f83cd25aa06140cd8195019e063205cc3dd07fa005c16086bd059e229c35286bb0e66191c32283dd10761d2c3ac86430c760ffc4158cc502ae043c1a881c501720d640a083688173005c16086bd059e229c35286bb0e66191c32283dd10761d2c3ac86430c760ffc4158cc502ae043cbdc8747038a06842ca80b9022e044c33d805315ee026c05a80d309f604e420d95031791055e31282f702ae0df41ba924107be00641bc4157802e055c0e58307060243c47d082d121dd055e00b815720a2092c7b84157837e0bf43b4906320ba416c7b986510212112c019849727be0e04367877f02ae1bf456243dd859e0f741b3837103ea104c96a842387a20d7a209c2cf07ba0b0400b801f0d4a1aec32186470826073c2ca812d03961dfc83f4413802e007c3218647003215ec463945287bb0b3c352801705821aec3238e0485bf073c00c857a85830b3c16f81ff07ba0b0400b82cf0d4a0b7cbcb863b2a161bbc0ff89490fe6331420483cd248110261b6801906910b0600b82cf0d4a0b7cbcb863b2a1607fc2048801198a005c4a4801b06ae0db41608a17265a0f340ca4409859e0b7c0ff83ddaa1612c21ddc2451eed0b7e16786a505be0e8c00686d507ea20f425842cf87760b3c1ee42ad855a2f0c2858a5487770b3c1dd823e869f005c1ab9291069d0eee00b88a7059e191c1fa840907760c8c3ce4409802e0c3c37043bb84060eea1fac0af002d0b3e00b81f50dc20ffc16743df9c2627a43bf8bfa87bb0c7411f43bb847e005ca6a804500820f2c3de43af8bb22fea1d3c3cf06fd0e7e120917e873b06a400f439387fe08fa01cc039034102e600c81571ac602e46274379839e1dfc096436f803200e21b6c6232ab506563578a210d5a06521b4d4110ab90d6662d8a2107d10d3e7fb8393039d0d2e18e88b2869304b4633867700350ce63238041015d0a9e357837683f7076c0ee800f0671043e0fd8ff5021d07ee0b8810f01da4a449c041f78eae09aa0b8c0211711043e0108b89149a00640b88b92816b026c40640218bf22e4c05a8185246a2e1c0fb8b9b0f5e00845ca810f17260d3c00f9815161e2dbc5c797cb171a07ec1548b3c83ef1cd45c9410f821e60a45cd410f972602d40108b95021e007c9238b8d030a48d45c38b970f562e4c1a79815161e2dbcbe58b8e821f2e4c0fb879f021e02d20fbcb99003e0d240878b91092a44ec1fa922b03ed043e1a781df05c1008691a835f172600841a58a4d2eb62dbc0ad9235170e077c910896912d623b4486810f171e602427b8b8d26a6576c0598b91054e4da45c5410f82b60f545c9810f17150d3e526834b83662e4a1a4cacf03622e4a19ec41524be33fc96b878d090e064a087d3d103be06cc2a28a4d171a034428d8485032e4d84a4d810f00450b4612382d0862b181c18a40b181da02c2178c1eb09910b86948862085bf1f4c00b42d5805a158a153c4f30f490a5e2eb873a850b21f400b427f84f2338a137c703000109863a885fa84bf412c132425d8c060002129c781000108fea258260843b071c3b88192842f00641ad4211802e209a102cbd517c22f1cb9e93b4840716d436441fd8db222ec25b41fb8af21caa0fcc053012107de1cf8b9083d707ac43d8b8483d70eec1de8b368373294c5238a5f14c629842c9867b197905e61268fc8820f191c46440df8d1612da003c8b510aa0b7c17080070bfe087205fc04d1126133a055c9231136240444c88630cae0134315844f0d02) (ReplayFast.packedGroup 6 0x43ea115cf551e060c0c794421d8b2e0cf420a86872a39085e04980bc83cb0cbc17b8216827b04f42f141b78c621274360811da39a000a04ac11d07fe3a4404a81b704dd02561ff825d012a0874423409584ba0ffc17c82fd059e0ffc04a81f5060e09c442187f50456198c32f835b07ce0792115c1f503be064c0c2822b307909c641b83b10e4209c4655430784ba0ffc207425d812a0ffc17e811d108e07d43ee81df10de0d6c19a8e8104ba0c1a08ec3ff03ea1d3c186883702390c361ff807d908601f41d48d2307a624a2183c85316490bf616783ff012a07d40ef861724d2210c3fa8777088e0f6a167c1b707fe30cc3ff83b11092210c000874f0fb20d9c13242a39e4e0952150c113030509c6100836b24d102de05b8b2e84bb0f4c58f82b91661090e90f8898836f0ffc0fa836306b6057c12e874f036e090c1d4425d8d26028cac58d4c848707d43c84095848618fc304860703ea077c00f867107fe097413882a10e9e0d0c0db809516822ef45d88bb9125e1e0c47a84f11766502c5da409582be007c1e982a32e4e251c4a78685121a0b3c04a8b2e859f007c3c183d30a82173c4d082cf2a3648d459342cf87a648d4994940b087d0a8e1e98b04854319c41ff825d048609c430488470d261fdc15083d3160a19c415083d302be007cb9389470d0a0a8c59783eb02560e9429942a3803e07d42a481292c522342150c01f03ea2d045de8bb90b120edcb9385cf0252253c48685e50a1e58a4528427187fe0c6a12ec3ff03ea09741b1426f86d6097a12ec3ff048618fc31e826f0e9e06dc402976704b909be423884902d209767f483d31ccd090e0fa83ff06b5018e6808063049e092c11a913721d2007c194917504ba01041b5824284bb093c125913704a707d40ed406380c63f5c1268fb90652007c193836b0a6908de608823700ea2ffa11bcc1100ea2f3433c8b4e82e30e340b84231858a0c32055c01f0c321ef2018c1f50ee60ca400f82290062368411b88811f820d9401b8fbb04e21f9c77b82311f16082405587911f9908c619f81fa80630ca411481f50ee6007c7cc8da31ec20c0c7c783650fce1e440fd833f006108a600f8235049e439c1148327201108a617b877321b20c0c85e87e71e461e440fd90e1065e0cfc84f908711aa195c10688572b1d087617c8185245607d43b541ff95be2fdc3f081b1187d06e61488295106505ce3c9878d0152064a09bcbf9026706cc52f40d9a38e24ca02fc05f07521b7c3ff88091a020ea2045c37106e61b8c091876280c3043407a808b07a606e202fc05f256a0c9402f8061002e0ca43cf861f07fe5a7c6808253092200e40c2842280c30c94b4f825d00c20b3c00b4061a56a017e192879f0aa24f2490e969f063e077c0bb8173026e04f406c805f04ba0a8c0ff80191942381c696405f864a1e7c09e977100be0ec4000888280bf0c943cf813700be18f43ce8c0d027a5dc40ef853927920c7c00b83ff07f60d5472e821d0452008c2598d6e80bf0c943cf813d2eb605dc0ef83bf05f20c943cf813d03be05dc1df81730a724f2418f801707fe0fec30f832906aa5afc10e8229004612cc2c2806100be24c407a8132843b08c412f806105420c940ef86431bfe1dbc389870d043a094c3a6826f07f60e242db85c7030e335c25a42f586ce0dac1b8839a85bf1fa4345851c84d307040e2826884930924126824520dd03060d980c0859f0ca420242c1859e0b02141c0a90f4109d652880a5176509560e2822b07c5030653080c114c5090e8868303205d07a64408f688117022c55141e586b607941b141b9811629ca0c1c08b14c504ce0458a7e81c340f483a820d1e1d02e628a80b8818306ac1f8860b148a03840608a4f29ea259c48183b902b625bc2e987cb0fc620640998a59027e16640bf8a5f037202042c7930f245230ac3bc8a5524c213ac2db8a57032e420c06b4133949e0ee473640e186a6030606080208117296c04583a3002e007c53080e114bd022e5288a5b011606c451e408b8116296c0fa838b14a20e8c948841d14c2291452787cb247e259491b8d052fc6297a045ca5b003e022c53080c183c6297a045ca5b035629140ad961507520aac5254011803e170c2e085bf0a7a14fc2b985750aee16c42b48dc9080e022c6e6836b06ca0bd419f80111b8a0a0c6dc40a381461b640518539275216fc2d8889704ea0c8c0c18243018209543f280a3061e14e49d481c10a7a04cc6d98dcf1b7e12b43828537002246dc45c88a313c6374432e86691b9a36e418381e884eb47ec05141838146011429c853f0305030629f8539018207d405180450ee6052c9d485bf0b62000425c84670aee15a40bf80c1014607d43b982748183030429c853d19a9030605180450b86170416f8d07061e1b64060838685bf028c36c80a3008a19341fa8539275207042e0868f05be119c8fd830f05fa22ec426876509b2210a17ec0a30a724ea42e0868f008a19341fa82fc860f04cc3a28dca85fb30044248c0513763b5a16fc0a30a724ea42df85b1112e028c022864d07ea14e49d485730ad211f429284ad10923b5c76e8daf1baa1d0407d8ac084eb14e418393a88183096c54040a381460c84060421987e637041268dce8183028c19180c081b71d5ca8540c1814607d416f8443038215cc2b482fd08f6))))) (q (q (q (ReplayFast.packedGroup 6 0x21c0cf951313d2068400b83df0af6507c0a840bb8932005a04fc24b1ded0156008803b0889011e896873d226500ee00b801101761ef401d823f0c8e5b2c36c822f079500ee05d8055008e023400b8011050a00ec4008839107a1fcc3fd831d017255c42e59603030e06840cd8409028a3314bb18692807702340238011050a02ec1fe8055002e090c40692b9013e00ec1a586d90eb212d204fc08d0922011c00b8011047a190c12a968100721dbca52403b802e023405d805507fa090c40687bd008e004441580d5065a00ec2bd877d13d100ee00b808d00aa0ff4121880d0d4a00440d7809f265a4cac50b803b00861c1c115893081ab051c120819b265a4e0205dc0bb011a176c02a801700220354352812d032a1a543d39761198a15c493b836c832b005c008812d008e035435280bb00aa1fcc3fd8555294a0db43498cc4825b0234023801101aa0a1405d853900aa005c0ca88b32c06068206ac011047e015406a831d002202342488047074e00e206ac011008e071a05dc055002206bc0468491008e20ec41e87590176071c01c40bb811a176c2488285096a108401c809f879a0d6202ac011035e011c046801700320d5c0f285390bb6217c2cc97610e1e08fcab88285013e20f43aa80d5278a46642e594a506120d3c02a80bb18cd035604681e50bb6011c0088357002e217c11f8285013e1d6425a859924c64a44096409f83ca166404685db2ec200441ab801710be08fc35295710e1e14e400c81af03921a542e4809f10721fec35585590aaa035409e815d2dae0d2466241e586ae0794400879f06ae073c0f285b70459079600b801106ae073c02381e50b9252940f483c110550796046804700220d5c0e7823f050a005cab880b90392172c41e87592e5608b20e7c6e1002d0726008808d008e005c11f80b92ae20a142e587dd0fe620fa0c6ce490319055e0ab82350e7a092c86441c7879a0dfa0cdc32d073d06561a586470eb22312096c83d10761244008836f039e04b40d081950aa604fc415877f021d0656248883d10761ef420580110db25214359836f039e04b40d0829725960d546769424808f011c18780170dc2011e008804704d61fec18994c8808f072404680470bb614e40f28017002206541c9819b06f612a4ab8937283370dec2ed85390aba496409083110ad636240d0837d0246045a0cac08d0bb6005c11f837b079a066c0cc8195078e15c42109258808f1ef40f281c9011a071c00b8011047e20ac05c95710d4a0dec1fe8243101a0df4379812304ba0d6499683d10332285c1af85710b020c441768047195a11d41a1842484bb005c4f4955b0efa15ec41c883d11ed090e04d8a210342044c234810c845b005c008882b07fa4c040f4422babd61e9a0f2c011047e0df400881c9011a079400b9571017220ac37983c9252207a63de801906ae04b43c18ff683cb0dec1c941c9802209aa0cfc019065645fa008c3ff00210096012875e82eb00f437b416d90520fba008c16d002227da0b6c01103ea494203ec031173a2dcc0ba8bc0806306c43448acd15b239a4568401180fa05b4008803105f1004603e83d3002205b442196f1163e0ac42c5416d8022056c947884280fb01f49158d22802300441d4414b90a60be208ec5910b1e2b8207cc15b019e234c0cf810c81c3047431c409583ea3ac41ae4031803e0f4c0f28b22802303e407088030ffe025401881f506621dcc16887e7049e0042018c14b012a20143fa880307fe07240f480e1045a00c419389f702ee043411588d72a960bd20a5c7ff01c203e40a5824f02d9052e0f483ff13ee200c0e481f50ee61f9c40287ff0fea0ffc07081e9045a00c46d4811f02962cbc1b8810d2b964eec05986e30872034c9e18cb9087e2cdcba586a70035052e0e483ff10a5047e59683d3176d00c67b789f710b600c40fa8041023e5c640a5422d81c2200c1b38f6f064e00c20f4c1c901c20ffc40187f5100a07d40ef85f1030a4cb491a85cb05ea3dbc11683e501c600c402086d103d20fa424780d1201908b60fa923525aa0d7a115c9310b1508a659683d31fd107ee03a8b26839303841ff81c903ea1ffc40183ff01c203e4434824f03f507260e48f6e83f705b401881c986ce08320b6c01f1f023dbc7af830306d63dc207cc1c901c203e41b58f6e81f3200c0e487ff02da007a070c8030ffe007c07c80e103f60dac0b641fb81f2200c12f40e181f2200c12f83ff01f2200c04a90751efa38d471b87f5100a1ffc00f836b05ea0d9c0fd826d041a03b499689f702d605dc78788d7207a038402682431245083617c92d50c1507ee0fd820d22160bfc816420d86160c0480841fba0f23ff4181905483df013444981ee83d3225442d8d9281f307d43b983ff100620143ff8095003e0c9c0ee84310c1207a407c9169229640a4181854322063fa409583d3165907a60fa80ed25620be207cc80503ea10c41ff88030ffe03e40fd9235067e0d040fa87e703b60c9c3b989f7143a0be4429838303d208dc106974b26523d0a0f4d0032162429478b844f0a862f1a07cc1f503ba181c30287e7064e1dcc1ff88030ffe1f8c00f81e904560974114826d083e08b462196150062084c37387cf01f108b680190b10f12423a114c01f03ea0c9c0f481dd0c0e076c006822d045109768a790210606) (q (ReplayFast.packedGroup 6 0x9ac22291d523f61b649d4808300f247bc7f0809b012204e4841955a806f0004a9e826a8057000484b802b000244b40148f35006e3f840858fb3088a009414f9128806f0004315873301da013c13c8d1b03a214ec44c83f110ea3ecc03a821680570004135800101d6425c0148f3501c201c47d9400980020bdc201830f064200ac8799019023600dc004407180021bac00b96b32252102c24b80ab0e9e5c0c190802b17aa5ee42ae8da901ba0d842da812680570004b8183211fce44d2014c209000203840148071088600ac890802da3aa09aa015c0010e6603b416a844d225a03ac8944029800200b401580292242418480c864d2d9501c6000804d0e6603b40388865120202fc89682d5040e2b6c89090610c5247ec1919134817f0004076913700021d3c05f913281d700043ad913681c3000413588c301c2000445e81c10a4e1e2c442852d01fa03ac89690230bb6318c06e905725760c5c09f962d051103ae00088bd01fa11143c585270e6603b4338875f01d63f84a9885fd212d03ae029809b052a03ac06e8c9908b903f600084451f66005c2939129226e03b479a9403004e03ec07e912d0ebe114414a829b212e20b40f78277065e05b488b40fd800203ec399874f2f3a44cc84b827b1af2133a07dc0010412084c84b979d22590386000842f0fb5037606a89f681b300f457b8605015d035601d80ab800244da053c001116d025e1a9802080c3000403094ee812b02d40894061848a092c7bc40558076212201cc00104d5007e6a18d3b09d62f52008c6f32749000600092350072138a000c039075200e400b872f003e01845929321000201540088b3503c62cdc9118b230f565a2c60940618072005c0a5405fa74e151202ec3e926a500e604a8039002207d43708ce4800300040fa805d0dc2025202ec05f002e017202fc0ff00aa00440828efa80bb00440c1982911f5015604b805d0022007c0fa8061000200f438097032cae47ec3048fdb0a6a0d8c0be80a70256156c02a805e814f017404b80111ed607d400091fb1f8a5c0c7ed8543003e14d41b2806102fa4c042ad811e800300e4008800080c300e400881f500c1025e01c801103ea05dc1b18061802e1f9c672400199ca000202ec05d00720184000c00104c9018602e80390022339202ec039002207d401e96b304a600040f0968523f61814312805d01b203b406a80970d3606dc055914d2fb6042c7f5953100c2429c1fb8af72b8244f414c82a4812f03b404b916b22a2120c0199161014e042c43391cb1fde22d4457953104e6052485982d722e657041fb82992289035606c80ed00ba025c01e81f503c218948fd968504a60004b59801101aa45ac8a8874500664584053810b10ce4a647f740d58002004406a849d0155036602e8097007a07d40f0862523f65a1412980012d66004400f80d922d645d48a880ff00660a7c053916110d6219c8e380dd088610443c18a5e81bb597c07e90b31fde082c4a140d980ba1a6c00881f52d6600f4129800123f6078431280970c0a5a1407f80ab093a035406c9185124a22d410d909d04da570485340d9802207d48fd803d2d0a455412980ff002e077c00f877f03062a845388e7d14f902ae34d80010022000c4358871238e24ac36080d50022007c34d874118c245c2030d5ef04e6227a02ec03d03ea47ecb42825300025acc01c8011003e4394874805d21da436c3a080ff00060384435878501b1017601c8011007a094c00090e90922126c24e90df2a7a436a028c65501f6128a01cc039075207d401c801700ba0144928405d80a200e40f8405183ea00e400b80510f3e089412c81df002202ac9118147027a48d40bb858b00c2017406e4147815648d401c801706ce0dac055821f04b2004400f90f924460bc2055c1f500721382045c27d03220fdc611405f83ea28e41e98c2c8073017c01c870302f5017e028803982f60dc40fa83fb01161bc401c8147260205dc1d1879f015600441d58594807305ec0fa808b0de20044259817b011a176c29c808b07f60dcc24883710d4a004437987c30746017cbb392590ade15c441781990071022e1b9836b074605ec0fa86e107f602341b881df0022068436b84c103921e7c3ce983f24523974259819f0246022c07f82a083430dac0fa86e10022007c0c381a882f705ec19481a0839300441ce417b80a2025400b405180a209640fa86e102f5071e1ca89f682f7014412c80958022018a028c36b06ce014404a83a9043e4b34008801f05f606a40fa817702f64b542c5820d075603744298c550a72483204ac011003e0dac17d81a906e60dc40fa83b1038e051c29c85dd05ea02544fb41c780220dac00f81a906ce05dc96a858b039638fc0e3405186d6004400f81a903ea0144271835d02ee071e1b58011003e0bec1b9837106ce0ec410681a10ff2045c086812309a106860088d00833f004400f8fab1f060bfc7b5419b829e1a0a0cac56f2781061e32181458d4a1a52096c837101d03568a88741229902ee24380ac80ab16dcc09403b80aa004401d83fd010f09ac00b887f0c961f9c36c8795061e02ec95c855c80ab004401d826b00aa0ff4008803b002e1b64117879506d202ea02ac3fd00aa00ec00b80110db208bc3ca80bb0cfa15742b785990342043437181a1002e08bc18e92b9061e) (ReplayFast.packedGroup 6 0x412441f580020e620f8c0010db907be000865a83db00041e141e980021d820f3c0010e5506be00081ae81df000407741e580022272009c0010025076e00092ce83af000424941d1800222220e7c00115f500160008004839b000436141cb8002391a0e4c00104cd070e00087b0837f00044c641bb80021e1a0d4c0012c390686000918c833f000419d4191800249120c1c00125d906060008a1a82fb0004b15417b800255c20bcc001198905de000939682df00047d8416d80023a6a0acc0011d31052e00088108293000488a414780023a5209cc0011f5904b600091128257000489241278002430208fc0011d2504660008814820f000489140fd80023cda07dc001225d03e6000913881e3000482d40eb8002366a074c0011d4d03860008d9c81bb00041c240d980023cb206ac0011f5d02fe0008ef0817b000479840b780020dfa055c0011e3502660008fb881270004895408b800244c2044c0011e71021600b81cf0109021e125824f0011013e0048741009d021601d806280e701cc0008085049e3eba042c25702f101ce004824b1f9101c6000821880af0004200404f8002093c7d8404d800208e2024c001030a0f841c24047800208fa01bc6050c220a0a019c0011c0900be11990de805b0004bc64027800204b200cc03b1081002600091370076000489b8027003244cc004802d07ee445c017829d05320a4c7f09097218e474c399874f225a082c32b9531013206ac3f5402f8012103a016c02700122942013c001004d00a600084448033000400c802781fe3eca00cc0190012291a00cc0010072009c79a803d00323f847d980f1001200a401687012d960bdc187901921e6046c0df802f01e225c40498f3b10d621e4427812f009205ac042402d800200e400c8fe11f6603c40138f350052005cb819135007a111437a80090c0a19040eb912d008e54c484b805705a6079cb2f8177222e106c1fb88ea80530004b818fb3001221fc3ca86d9057a1f9c1cc8a59150a035413a4027800200647f08fb301e2111414080390012084c104912d212e190401380af03ba0af40058d8b06a22942013c009043e292a00cc00100323cd407d8444803300e400c80011f66002401e95fb00a602242cd8e9d1d3e11140488159004e425c105912d08e611b46759121096e01c2013c28d199900660008009007200f4afd80530112166c74e8e9f08e2118489684450416425c3d68d4e80130004004802d1fc200dc8998281005200640238b7e80330004004802d1fc200dc89982810052006484b80271e6a00cc5bf4027800200b47f08009006e44cc1408209167500660008009005a3f8401b9133050200a433195c1039a3cd4830820f16750026000826b000200b47f080290032425c0dd804f004e08241058f35225a5acc7d98093001206f4890403380021cfcb639128804f000401b91330052009c39f804722525b1c0194027800200b47f08037226655d442b88a901da0a0416c865923de00a41184019800200b47f0803722660a0401480ed1f661114049828b222e01cc043804d193a256489680271e6a3fe400c83f71925009e0008027089e44848ea86d9092254ca026c00100e6021c222828b000200b401b96eb088a3f8489980291952130c8948525009a02842464087800200dc014808680e7000401b802900e6021e0e6804680e70004134802900e6256489682131e6a3fe400c80f9046d01ce0008445051600a40268f3504260734896404d800209a40168029007a020c177808703fd00de0008037212e00a42228669051e463cae096e4806f0004135803700520d3201bc001088a00048968001005a3f8468d889910ea09e4027802901da3ecc049827f017a12fc0c8911705261cb4414913680670434016c001005203b4016810b1e6a1114055803326a2098468686e309ae463c327912d222e425c10983f7009a09dc0f64033800200b40858f351f66009c135802901da44cc01980470c82073484b803702de5b2c80c40378412013413d885c805b000401b80ab007644a4014802d0e7e1d14899912d0cba03a40008037225200a4055803b005a1d14896846d022d00de000912900661d14896873f22661974055803b00523a74423884923a6209488b83f7177a01d401b80d1277a111201bc8f9016e153c96c4033815600a401d802d97ee2eec015c1ab036219cc56f4029805600b4088802d005600a414d80370ebd00b6000802d224200ac79a80ed0a5203ac89b912d0ea6113c31591330426326cabf892110c600ec3bd8072805b00040158029005a00cc896803780021114bce8110805b00040708529005900ce0008671005200cc7f0829b0ebd00ce01580b3022100ae000802900ae00ac294826b007a27cc01981db06a60362019c0010052070c015852900ae09ac4f9818102163f8489b803b0066395c0458345222d00ce0008029038600ac294805704d627cc0c080e1006e44840858fe1226e00ec222828b0442445c1fb81911876166409e97030ab500ae000802b0052015c0e180e101da44a43af86632a1a56dc6109121065e3ecc1358445092e00cc01e81070dd65acc0f3979d0446064c37682f705d23f843b3811905c643ca015c0010052015cac8828f088900a600080e1212e00a479a802b22425434896820b04d2195c01f873301da))) (q (ReplayFast.packedGroup 6 0xe429187730c9a01142168c631086018a0cdc1850075062e00b884283031b6401c81af0db2053c32286cb008e17242de85c30b6e1f0c38b83e282d3393c8f1414f8db2053c0bd803901721bca0a7c6d9045904de29c80a323a104ce108814f012d047600b89a2818f005c5e040a98106025a042c479012d019600b88490396018c4598032805b00b45f3808517f206cc0d581b114be2ccc5878ae08027005c0b480a9108e004a016c0850336078c0168b33097e031c439402d96660194016818117fd00b6016823f17f2078c0428b81026614945ed8561023a301a099c137010900b611f8bf9097e078c0428b8103022ffc0168c070ac22f6c2928132830308dc11f402d802e078c39988491d1600b2032cbf9166612fc0f1806517fe13dc06380170e5a356208ec3e5030a1f4427b85f1097e021424881811be22fc4aed890511d251bc05997bb160501965998065018f2fe40c5808480cb0214599823f17f2078c5c08c070ac22f6c08e8065305e1ebc063411d938e174c2e78c05043a2fc2032c96b121a49240428bf903c62e04603856117b6047427c8a5f16062fe404289c7160e056c5f8858700c904764e395db0bca2fc4583811c847f2fe40f180851702025c01584f10b1a301c1de823f09b616a42d0924a847f23a4476890512d2546c2d19528846f005c5de8bf90a5204ca110c48503db4efc04b41e3802e2ef407b8448831f081c3ac80008307063c985414f881a3fa2015c097029e078c1f2802b0306088441b8c57032213340f688130dea1c543bc8be317da17545eb422187ca4b540a781e3005648d45d3809717ee1eac9458945117e060c0df82dd15ba482c5be82c50e85060e015818317f500ae015814f030648ac245402b9cd607ec915814f265a60a401581b105722b320a7c017030608fc528823d1cd6005c5de922b15a606fc16e83e5012e015c33a823704421c940688243259206745ce814f0f563464acc8945117e09dc19b4221802e025c11b86f500ae2ef49158ad304ae16941104237802e015c5de922b15a606143ee8e81197608dc5ce80d1048623c412b423f87ca4b5411f4257802e2ed211fc23f04a3005c569423f802e09420c1c18303f508e615982528307005c3f1982b0fc608e41f281833052285417987530e9608fc08b4239802e00b44248e8901a23a2a110d235173907ee0c283e5260208820f7c6470dd105de00b817683c72fe40c5c1b124562b820bbc2bb04a5025e04b8a53047206cc5e44097979a005c0fd82391792025c0bb8bd0812f08e45e481b314a62f240d5818b164e025c4d482e12f762c3c5e380b30d4e2f120c5c67f1791025e5e58bc903562f24593809702ef06c49158ad4812f2f2404b81b314a5025e5e48bcd012e05dc587867e812f2f245e6858f178a05dc0c5809717a21ea45e781e317861584b478b75120a5ddc0f788bf2c2a2e7c16e814f07720cda0f1c7d703b61de40f19235173d078e3d48bc90b1e4c3c4a2924901ee60bc5ba4177802e0f64593409797922c9c33f8bc9245605dc5cf8bd103c6025a0bbc01724562f445e489a90fc60ee487a80c10c422f1a032c90504ae2ffc2948bf911e6271c0d881ab15c22ccc97f91a107aa0194094813517ce2fc4a19968f0b9e1de424a8bdb0a8e3014205817684af2fe44e394dd17b606c40d58ae116664da41ea8abf17e1094e00b858b04a6095c5a6425384a6096415c8b3a84af094c5a581b3148e095c5a98259167609745a38561168a22f415581e684bb094c5a581b3148e06c4564898b0855096600b80f70b15095e1298b4b0bd62d2c12981ab24562c6a129c017168109263aa875701110916227816e8487005c5b94241802e2124002423f807a00e211ec017177d08e600b8bb0846f0fb49c88834845b005c3ee87d70457210c01941c7802e071a111c0170d2102260958089089a024a110c0170c15084600b8bb2833706ac5fc4171802e05c207bc01709b90086110932d0041027600b83608043005c07b87a91772066c5f18b7d305e259c48188c1246a2e9c1de89bd0456088c010809d17da43d45fd859f045a2b7204ec819137a0b84108809c84471ea43e0877928564ab45fd8bed0bba212a0cdc0f703362064111422b830e2cbc11582a91695088e1118c1f003508b6c028b4a8457005c26e8b7c84432fdc11082238cee2d2a110c0f70337005c3d48bb90f8a251445f924904462e9c1dc935521aa2fec110819b103d088600b8bb90f521f144a2924904462e9c1dc90d50dea4cb44a5822116f903de5fc87a9137a157c07b85890b262b745f68bc908de056c032936907aa0ecc5fb8bd7272a2f8a0cdc0cf03de0f8416e819b0339088e00b8bb92eee4b245be80d1044350ec5f14187802e0f620a8c22f0066011c01c87fb030d050600b82f881d31c6c074408d802e1e5c42481cb1166018a042c0171779015e00b8bba807727dc00bc0170076015c046806280af015c1e78221063a0214248815102820f3402b4221802e00ec01940578076015a042c03b010a00cc00b41018db21e5411781f4810b021401d83570202015a000c0010989055e0008156843700041c0418d8002063205cc0010171086600082c0842f000416f42138002370a0fbc00103ed080e0008202841b000438f420b80024b4a104c0010795081e0008d5283ff) (q (ReplayFast.packedGroup 6 0x177c06a80210b66200440380db018203ec04b80c12752139c0e5950b02061d8cbfa86eb067201440da410383961b8c08140fb8a1614045eb40db81b6025c2ef80d5100216cc01086470396542c2ee93a909ce16dc0dd887f0e6e58840888deb019e0a44b1e80fb25ba2f5c5948bdf078a160a06dc5df01aa200401086470396542c35288070bba4ea40e084e7037621fc13a810d0fbe0d0a06ac039100200ca039c4170dc603440f681a480430084043880100e6025601980938c8e21fa039c02104960002017c02f0125008603e80d50bba177c01c93a9023a036c00d8073004217340948fe9042208b404a95db012e241c28f88e725e6095a094c6b9042104767e0824d0271036e2ee807d01aa01cc29480210bbe04ca06ac07d0bba177c4008fcb039600cc06d93a92a16191c7e98fc50a52025c227887f1df501f60608075857e094a010c02105860302010c231035e008441b811d100e018a010c5cd0bba08c4016807d0042179448288e900ea0fe406a4075805a01d42ee85df0b9a14a42908097026a04a404a8bf5040a2f8437f932d16f504a65ef8bd30f524dec9968b76812b4d7447a81290ef2025209acb2d165212845954021846200b40108075165d047641b80271f961d3430e4021805a1ccc010811d17f902562ee85df012a200401c93a903e9025601993a9094500ae0158bfa809b240c9d8802c805708f40d58b3503622b8cbad83a1047a06cc06081ab166a06c457189cd08562fa40158527117a21640f3804d09e2025c0418135024d0136026809503fd00ae11e81ab166a27340d88ae3036603042158be917ba05040158c090ac25d6c5c14141847a06c457181b326060302093c1710001048e6938028823f03b40a041018b36025a07dc1631e7903ae33d80e19ea6083c83b40ab8212094a052c14f136d01f62c7858917d9015e03e823a809f113c0c6400580320012000c001001205a4052804f012e02ac0318057049e1d6c122813880af000403180a50012006c35b80570a3a0544070801917f6000400486b7009e00ac59a81ab047903862ef811880af0004004805700361ae4055804f0a560e5c07a80d101c5023637193bf01a61aba027c057022e015c294801b000200e40468791009d023600080090d72015c292808d01c22f52071c1551651038600081010071023600080090d721adc02b85290a4a029401c8597011a59ac5ee40a5800200240148057014a02ac2948465003603ec37180f4814b000401c91d523a2176c0a7877300ae054495d803b003f00ac07140018002011c05580eb285a03ac04b800101c2063400f844f014903ae00080ab00ae14a402386470a4a2144070818d02ae006a070c0ab0002011c02b875701c202f43078cea81c302ac3ab86928157045c02b40a5817e08d4055401f827208d4093400180ae1a94052801f01c2000408886450e0e02d40659797028a1f5c08f80eb030208fc3b9411f826e0732075c1af0de60604022830881c3007c0528057035e00140d684af095a14940a88097032a191c45987f301d60384355812306f60a8c0f140e182da051c22780e081d703ac08f844f02b1065602b801f035a029412084af032906b602b801f000a029435e950b100206560d688d70301007e0528057003e09d42948195012e00cc8ea810684eb04443718762803f029402b8759000204440a78707003d02f631d87570a4a5e5a052c0f500ae045c05a863b0dc609543ab81e30009015e0608105017a02fc0b482c3058e0294004821100ae065625687570eb206520eec523012d06562918207012d03ee39c874101f505a612780be803f044400f86451b2e1d2c35280b50d76034c3eb87fb100202840b491d5030105a6088801f0d4a06bc0ca816903261f7c3bb81dd06f605ec2e54165864605920e1c2a7038509ce01c8643033d09c63ac8018821b15bc2bf96d481eb043407a426f91ae0a3407ac0f5018109260ad81fa831f2df458f81ab0485042633d802c817b042408280bc820f09240c740fd81fa041c22780fa800311e4000809684d314a404b41fba6c219920edc25709ee08b20d6c04702f602e4355419f80725aa4023413b886a025a06bc14f0d7d03060fd826914b603041348a5b035629140d6826901ae006cbad82b91495035e134802d04de06b40fd826914c609c45258a5b12de4a3452c85cf035629140ed818514ae067c0ad962526a6035c09d8a1d04a6025c15697c484e309a452d81ab01ee2912137c237246a05020edc1fb04d2298c3d48a5b0b1e1f5c2b0982f14aa259c86181da83f707ec0a041ed89ce13fc0f6411d80560f9400d811d137a09ba08ec01b04e2006c08e826e84e306c4915898104df331c179426d830e00b200dc05717ee09b4598801b24563252136c1ab17ed040e518810330463fb2135c10900e5007e3af86e30051005e00b801e80fb005c03e41a5802e06920aac01702a906e600b81b884d3005c5284267802e0ed2132c01705e1098600b84bc84bf005c984425d802e20ca11dc0170475096600b958a80eb005c03a423f802e306a11bc01706b508b600b8bb88457005c5ce421d802e0d8a0f1c017108d078600b8b2482c744f4226913e801f005cb65800f03c20c3c0b1962d06c106064988252829f005c0c0814f0db61b64115414f802e06040a785c90a2e) (ReplayFast.packedGroup 6 0xb34129400580061f5c3ee84ad0252077400d800500320c8c129802b005a19dcb5040038b6a011432681330006029419192bb0445000e041864d03461f5c3ee8253003619e4187801904a6124417b8f53221201ac034806d1fa6000c4358879025e5b2c8154083861e19340228133016e020c10f8176816f16d405b80a583aa029205bc1172e064aea041c0b701060f840bb40838c9a0114099803b2ee25b2c9594073810a020c03940d98036015410a40bb830e0782058c0d9089e04b2056c699036d028605094b50051002e005814701be47ec01c409f843e072201bc21f008d004e005814702d2046400997030071004e060800b84a600dc0a68779013e084c8fd817b0bbe051cb4280ad090a171c05d800d001617d4325801309ce077c0f181d901620434073823702be378204fc1dd03aa146401684f5013d039e00d802d0cea164c2ef81470f7e25144a688e911c608d42198453081612ec240815326cd02c607a81b901c9027e5f181b304ad021e08085990265004e0ab8013010e0404111810c810f051c01c8013029a177c0a38087097604548d24087810e0534325801303ba1dc42ef81df094a121c244819301b6078c8d2809f29a2155c1998318810f177c0a385bf026e12ea009c01306f600de0a3802880271f5c0a381550026129401b890f1be2021c0ea80290bde17c40b683750162039c1328dec806f053432493f4802700dc0aa8125029a1dc427385df03be048429c87930aae243c12c83191be2004c2d68481046104860a691a5042500de09281550ea605340a38037234a00e201bc7710bbe051c00b81df0f26155c0f281210632050c01b817304021162092c14d0ee2139c2ef81df0ad215ac0ab87f104521e842cc822f024a14440da92d90902064c118822303a908c601687790036078c33a87bf128a23a411a8721046108d65f18ad90362095a118c01b0866131c14386fb048606c45be422f829a1dc411487a10a96166401681570fe215a43bc84e70bbe549411792d9044607540ca801b03c619d4b8887bf0dea25144a688e9126a46c4133422f829a1dc411487a10a96177c0a392c2845305343258213828e00e2040c0810425085e067811282b30564015421380f6008a107c0a9041904662d985c50231032e1368b2e818b4ccc06580f5018a008a0cac1470329083608680c08417191c0a2825a841312b403741c5838a006a102c3050ebe006a052c52d014a1afa0ffd0d5005904ee242813a83f7075406041f583ce006a0f9c0d103f507c606181fa8197032c07a41ed820202a40bf41e98152028a0a9c0b301e904ee09d84de81db03b4313413981da04e2072c0ed01c9045e076815281cf03b407340c1822e0302089c1130181043608680c080ff01fc06041e784d2030203cc079018102a605480c083ab149c06041cd8a3603020e2c5210181042e08580c081a7034c06040cf819e0302064c0c90181032e06580c081a3034406040c38186030203bc0770181031606280c0838717bc0e14065802e019201bc037279106ee0e28358836b186c18a41ad8c0200020d0c01703a9065600b8798828b005c0a2418d8ba20eba0bdc017042d037e00b80de82eb005c0f84171802e07a20b6c017106105a60a3891282c7005c34a4127802e049a013c141004d053600b814c82b3005c3a14157802e1d720aac1470415054600b86bc8297005c3854147802e1a2a0a0c01703e504e62218530826b110c2134133888610b204bc477012d04a62328096823b119c04b4115882a025a088c419012d0436292809680ff01fc04b410588be025a081c45b012d03fe343809681f711b404b40f188c6025a077c46b012d01e603c809680f701ec04b40818102025a074c597012d036e21b809681ab0e440004013802e1f5c0778012817b1ccc02a40af808a4ea4326950702ca47ea051c1110181027e2f787b50b09023608280ff1de9021e12c8df080fb1d540194017802e01f2008c04506120042041cf1f0896114478e4073a1ba435c2268f2080a3014412583ba80a304e412380f0803f02340004017803e01cc00b822f0341007e0398083010e0144292851b003e191c43f80f52ba602ba028c087010601cc323801700a214a405197972a161f5435182130b9606143238115015d0146043808300e602f4028809f0eb2006c157818e817b01cc32385f1013e1d6429580d110fe03d204fc01701d21aac0e5408780e6191c4624083a65a01cc04181cb00761fec42d83390db208241144051802e15ac2be85bb047e05d41068050810701cc04981170dc2191c07a86e304aa1f5c00b822f02964b140f14073802e02e40bd8039008e1aac07b8033008e00e405c801702f61aac01d807326060b9436d8759012e0694b1e806080e7011c01c803b017205ec00b86ab003601cc0418033005a078c39080868107011c01c86a5010602f41378180810f00e404b96f90cea05e2039c01b022e0184b44808311b101460bf803a804b09740f14021810e18d40b740178bbe0084028801701b616cc01484e7004a044c039801a802f01442ee85df01aa4ea401086eb002e025c0008041089a0236126809e8083021c08e401781aa1bac32080db00a217742ef93a90042139c12980af00c600a408880410ffa02340fa82bd002d036e028802109ce09ac06040518bba)))) (q (q (ReplayFast.packedGroup 6 0x48d402c4023802e0354015401f959a1584572401381f204ac05680988003007c009803700da008c0008003136e012201bc023006e004e03a801280db0004001825b096d01ae39980d880cb1ccc07640638e6656ba02ec73304e5006e083801a80b71ccc0f74027804e006a02bc73302ed01560ba801a80a71ccc0a840518282006a027c7332ea1012eb7e801a808b1cccb4e40418e665a5a01fc7332bb900f641b801a80731d6c00d40338ea2006a014c74f0035002e38a801a8003000400586b1013e008e009801584a60acc1648242801f5a84045400b84a6005400581dd02ed002e00a800b0a3205da005c01300d6002c015801509ce00b433d805503660acc5be400b802a000401f8013035e051c00585df02f614745488ec5278e4b6401181e303ba1d6c0d0802904a6042408f808d001e0172011c00b000200fc0b8878f035e051c548823f1d8a06d40c9851d25b2177c9e380130322076409c80db04462234080804a80434a3c5a4805b01c9007e08f8012803b1dfc016400180020056009800d81ee047a000c0150002003400982c70035003600e800d03ba053c00f804100c6113c3ad8020803b0034009820b016a1d640794001801a000401484ad035a08640328757009e0772006c015007a07040064015802e011c01c80b9095e1a940e18271006500360328519001a004c08f85f1002a018c0e584af094e0ddc0dd4015802e1d64014818b001e2d22006c53f002600540118071043602d400640158b86005402988cb023d004e00e8045002e004c0a3803f02e20c8c01c4045803a04340ea801b04a619e4022802b039a139c02b805500ce03d4067805080af00740ea801b0596094a02ac257045a060ca8c4051803600b40c382cb03c1011600e81d502ed00be10388290162052200ec06d00ae0074022814f005e12dcaf580510126028c05a8054805f00cc0e58063005e02d4051402f8dd600ba022c6bf0089015e02b80450d7e01b600e817680d3034402cc26d03c1015e00e8057029e12dc02c8047016a044a02cc057029e12dc36586d7003a1fb40e595eb00b207f202bc01d00360b14157824280ab00041198072803b0074089819500d2011435f821f00aa011c02b8003011e0a744db80dc80d3044c030802d00ca0654015801d00d2071c05482530cf6048c049817880d3035405d4061819e4caa017c0950ec90076030802f0d7e342c0d18661003a01a410b803a80d304040548096805f01840a58147005618ec359867100d20704375812701aa00bc0b183e301ae031c116802d0ba6163c690877904be5ee40e3402f80c2051c01580690dd603540a586cb0d4a006c0368055005d01b611685090442076a034c63b00fa0514023406180c2011602284b680c312dc36c803880a30184028844b02f1016603f81110109015e10a87630035012e173811e807f00fc129401d843e007201fc01902520474001803f1261010e0ad8222807f000c00c811d008603c40818129007e012c023828d01e5012e02587590089012e02182cd003500fe6c8886d007d010e0218019023a04a40018180808700640f3811d000605dc1378046807f1eb4b5e4019803200b4001804b007e07dc01c875901d6094a012c057047608b45f18b7d21162ff200cc003004a006401c40258006075c00180392b5e17b401f801d0086000c3228135033e03d429c87d70bba134426b81d32fa2172c01287970ff606a408740258bba073c930856f004900760018046801b007400680150446092408f40438086012e00c8045800600e200cc6450411004612186f9018d003e04d805301c900163a0808a800747ec00280032eb6003a001c00f00064ea4002864d008a01bc05781c1005a00ac130818703c206cc05480c4801f003c129802d030e063c15881e0801f0c8c00193a9000a4aec2db800502b6000c9d4813f0c9a011403780e902fe30c403d862f01220c3c1018164800b088c00193a90c9a011403780e9047e04dc0b2809d0b6e003c0e0803b02ce06640028197068e26fc0114005802a07c2001c0052c4a04dc11f80030022062411286f3005100463268045010e0704011815d075a020400c8132800b088c0018045026e0704008800511760754014821f044e0894025805900d2014c0fc810501f603bc6b5875f00760f940b081f305b60b9a034c01103f6001202cc011000a0754107804b808a1934099804b010e0062025c0c100a6012a008c003047e011432681370226043425584a50266172c0c2801100750066bb896cb24c5004619192ba800b00140018011018258943268045010e070408684ab0266184c09f817e8023000c11f8137002212ac252819b0b9500460608005800608fc022813703820014008805306121bcc01481f905d658940df803a802308fc0018113008a04dc0e084ab094a042c9778018800b000c11f8045026e070400885db25de0014252810b0033172c02e830900ee00ea002c0450382001418480530225001611f81bd038204dc02280030022176c00c86f3000900660e687c7090a01641844011800608fc022864d026e07040999023021a01e40548011000a04ec068803a800b00a4102821f0e59000e00280a50006006c10680a904a60ad40e382cb0485001632681c1034e000c3eb87dd008a001400c88bb01fe062c3b240198036) (q (ReplayFast.packedGroup 5 0x11201bc00100820022019c009000200fa018c009000255aa017c677001100a61658008804f1ad4004402380023c04004402180022b5a00fc5030011006677e8008802f02f4004401380020842005c00117ad0026000800b002e031c10880090026095c00c822b019a090c13680f703c1006e3e581588027002411180170012004c11c8242802738f40094019801248d408f4017802e0adc0044017802e00645be4017801a0022005c0170016004a00cc1b30011002e0048a150016029c1f287dd03a2008200bc009023e00240c2804307da0662009c11f0013000401b80170012004c00c803d005a00ac1308d7d0ba62ca401d858f00ce02a42a284fd04a6242433d88e124fa320a00cc0010026002400b8037003200ac01d81a501520634129802d056219ec1308d7d163e13f40258c9f164500660048017004e5c0c02a4013802e48d4915809c801300240fa80c08013002401b8023003200a4009812b0072030200cc0370012008c016802502fa004e00c80c0801300dc01180170816007c0098029005e006c07e80090d3206dc0b7844f017d00a61fc8036804b19ec1294013806e0fe4012840b006e008c044801b0066004c0044025802e00a401686710002061cb888a1516462ca459787ab0ba2376200fc3f7006d005e00b80cb002e007c01b80cf16fa0ac4129401f802e2ff400b802526562df4000803717ae00b43d480312116007c5f1403183ea044a012c0cb002f000400b81a50002005c11d97bb0002005c0128bd317be26b401b80b30062030c06780c916ee0ef437f81ff12d225ac476890d0476056c024813d03da13c49a4404980025b04a8d806e8063000400b80e2804b000400b801f01a2069200fc1c50225005e01b85d1002e007c0d5803b166e013427e82532f8a00b200fc017006e207401b8017003e034c0f581c50076063c0368545120a49240ff86f51212240c01680370b1e1ea41eb802b00a23224102401f802e007c01b81ab1655005e03092350002007c01280d117d600dc5bc83bd018602845d1801703ea03040548030802f1ebc4d889b30be2174427e858d0a8a30aca1c85e7120e24242d487c90f9a061401588e7120637c400b8be1005a103497b8f4b093d0096000801f022607140fa8beb25922e8c9a987af02b6009200fc037009206c401d80f7003d012602f80b3009201be0fa806d81520302034c5e50b1e00b202fc04d0a8a2424470858d09d603d403380ab08ad01360fa81e8806f0004129803704560844116805f03ea1514026890880bf000402f822d04ae084401b80c1022602cc02480a90139017e0e280690225012602f8d02806f) (ReplayFast.packedGroup 4 0x3601e8252800f014c00197bb0041001691a8052800706c400540018fc6000c3388001005600140168017001a004c11680270bb2007c6d68c9f22ea320c485822b0efe1ea449a810f018e010c1a986f52fb200ea001c001000a00b40158253005e005c0074001801a001c015825f0046007402786a30096000c323803f000e00ac002800106420062000c0310ab615b42b780e9005a005c019800100b600948b7801101a61392011c01d0c8e00c401f805c803b012c023821f0099006600e810e801b00a4129400784a600fc002802d002e00bc8b84005800a18f400c93c906460152002c007002e0012003c02d04a600bc00682370646005c070400584a600b4017802b000e0d4c01c810f000a45aa003c253043a027417b832506460c4c197802d005e005c8159077221200d408d804122d6012c321803700461504352813121ca001c43b40418056009c020400dae060152002c005071e009c0094009802606cc0068e3b001101760358008802300440044005800a0022000c00100ca002202dc0090002018a02bc00117410156004800100b9014e00081a480a300240008416809f0024000805a809b015c004404b8002014c00440499a3e0022022d2210011010e63a80088083000411d403f80120004027403dae7e002201cc0090002))) (q (ReplayFast.packedGroup 2 0x14bad8058800b0014128400380b20004116801f0ba2090c001896b121a01a2002c00502d600ea002c001045a007c2c894e1120a492400182430036433c02482568007011491a822a8003004c00480010056000c0108005000e4a3411b400780a6001c0688051000a015c00582632bb62424481802d0b0e) (q (ReplayFast.packedGroup 1 0x1437a80b328e2001c12b4009800208b400f85d1045600b42c78dad1212240c006400792ee00540684005800208b400f85d111d2241403440038006) (ReplayFast.packedGroup 0 0x94c0148059000208b40048003018e0facbec8167033a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39676 : (runProg 6 (evenMask 217) (s39676,get4 s39676 0) p39676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [18] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h64 h70 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3198,(R Z7201 u64 64),(R u1 Z3 1)⟩,⟨Z988,Z4464,Z988,Z988⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5188 u14 14) u78 78),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2502 49),Z6180,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z182,Z3439,Z7490,Z182⟩,⟨(R u24 Z1158 24),Z4799,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1890,(R Z5350 u84 84),Z1890,Z1890⟩,⟨Z2651,Z6510,Z2651,Z2651⟩⟩,⟨⟨(R u16 Z368 16),Z3733,(R Z7722 u64 64),(R u16 Z368 16)⟩,⟨Z1316,Z5013,Z1316,Z1316⟩,⟨Z2062,Z5611,Z2062,Z2062⟩,⟨Z2809,Z6758,Z2809,Z2809⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4050 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1514 93),(R (R (R Z5112 u14 14) u78 78) u124 124),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u107 Z2239 107),Z5898,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2961,(R Z6944 u70 70),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3235 u64 64),Z7274,(R u65 Z32 65)⟩,⟨Z1071,Z4644,Z1071,Z1071⟩,⟨Z1775,Z5223,Z1775,Z1775⟩,⟨(R u113 Z2520 113),Z6300,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3521,(R Z7545 u64 64),(R u65 Z239 65)⟩,⟨(R Z1196 u88 88),(R Z4865 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1965,(R Z5391 u84 84),Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z6590,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3799,Z7778,(R u65 Z440 65)⟩,⟨(R u92 Z1347 92),(R (R Z5060 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2085,Z5671,Z2085,Z2085⟩,⟨Z2831,Z6813,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4149 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1547 93),(R (R Z5130 u14 14) u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2299 45),Z6002,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u124 124),(R Z6983 u70 70),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3312 u124 124),Z7412,(R u65 Z69 65)⟩,⟨Z1104,Z4741,Z1104,Z1104⟩,⟨Z1833,(R Z5274 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z6348 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z324,Z3575,Z7598,Z324⟩,⟨(R u24 Z1214 24),Z4899,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2002,(R Z5451 u124 124),Z2002,Z2002⟩,⟨Z2757,(R Z6650 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z505,Z3849,Z7810,Z505⟩,⟨(R u92 Z1389 92),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2155,(R Z5771 u124 124),Z2155,Z2155⟩,⟨(R u24 Z2853 24),Z6864,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,(R (R Z5156 u14 14) u78 78),Z1589,Z1589⟩,⟨(R u109 Z2323 109),(R Z6066 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7018 u70 70),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,Z7457,(R u65 Z128 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z4766 u14 14) u78 78),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1870,(R Z5319 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z6398 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z3654,Z7623,Z347⟩,⟨(R Z1276 u29 29),(R (R (R Z4918 u14 14) u78 78) u124 124),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2046,Z5522,Z2046,Z2046⟩,⟨Z2777,Z6702,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z551 107),Z3880,(R Z7839 u64 64),(R u107 Z551 107)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R Z5095 u14 14) u78 78),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u43 Z2213 43),(R Z5828 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u88 88),(R Z6904 u70 70),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z933 u84 84),Z4248,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1612 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6116,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7141,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3202,Z7223,(R u1 Z18 1)⟩,⟨(R u24 Z995 24),Z4506,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5192 u14 14) u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6202,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3489,Z7499,(R Z190 u84 84)⟩,⟨Z1167,Z4809,Z1167,Z1167⟩,⟨(R u109 Z1925 109),(R Z5359 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,Z6522,Z2666,Z2666⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3760,(R Z7726 u64 64),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1326,Z5032,Z1326,Z1326⟩,⟨Z2066,(R Z5622 u124 124),Z2066,Z2066⟩,⟨Z2815,Z6784,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4124 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1518 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u43 Z2245 43),Z5958,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2971,(R Z6954 u70 70),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3246,Z7283,(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z4690,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1779,(R Z5232 u124 124),Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z6318,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3545,Z7552,(R Z269 u14 14)⟩,⟨(R u24 Z1202 24),Z4872,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1975,(R Z5399 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z6599 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3816,Z7783,Z459⟩,⟨Z1351,(R (R Z5065 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2094,Z5707,Z2094,Z2094⟩,⟨Z2835,Z6835,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4154 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1554 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2309 45),Z6014,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),(R Z6989 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3316 u112 112) u124 124),Z7418,Z88⟩,⟨(R u24 Z1108 24),(R (R Z4753 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1844,Z5281,Z1844,Z1844⟩,⟨(R u113 Z2556 113),Z6366,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3601,Z7602,Z331⟩,⟨(R u24 Z1218 24),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2018,Z5482,Z2018,Z2018⟩,⟨Z2762,Z6666,Z2762,Z2762⟩⟩,⟨⟨Z509,Z3860,(R Z7822 u64 64),Z509⟩,⟨(R u92 Z1394 92),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2178,(R Z5779 u112 112),Z2178,Z2178⟩,⟨Z2867,Z6870,Z2867,Z2867⟩⟩,⟨⟨Z883,(R (R (R Z4180 u14 14) u78 78) u124 124),Z883,Z883⟩,⟨(R u93 Z1599 93),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2327 109),(R Z6074 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,(R Z7023 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z157,Z3373,(R Z7467 u64 64),Z157⟩,⟨(R Z1146 u70 70),Z4776,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1877,(R Z5330 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z351,Z3680,(R Z7629 u64 64),Z351⟩,⟨Z1283,Z4923,Z1283,Z1283⟩,⟨Z2050,(R Z5548 u124 124),Z2050,Z2050⟩,⟨Z2781,(R Z6712 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z558 107),Z3884,Z7844,(R u107 Z558 107)⟩,⟨(R u93 Z1495 93),(R (R (R Z5099 u14 14) u78 78) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2226 107),(R Z5843 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),(R Z6913 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z957,(R (R Z4296 u84 84) u112 112),Z957,Z957⟩,⟨Z1616,(R (R Z5176 u14 14) u78 78),Z1616,Z1616⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6136,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3180 u64 64),(R Z7151 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3207,Z7244,(R u65 Z22 65)⟩,⟨(R u24 Z1002 24),Z4574,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1755,(R Z5199 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6218,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3496,Z7519,Z194⟩,⟨Z1188,Z4824,Z1188,Z1188⟩,⟨Z1943,(R (R Z5377 u84 84) u112 112),Z1943,Z1943⟩,⟨(R (R Z2678 u84 84) u124 124),Z6570,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3765,(R Z7732 u64 64),(R (R Z402 u70 70) u88 88)⟩,⟨(R u92 Z1336 92),(R Z5044 u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2072,Z5639,Z2072,Z2072⟩,⟨Z2819,(R Z6792 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4130 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1534,(R (R Z5121 u14 14) u78 78),Z1534,Z1534⟩,⟨(R u43 Z2249 43),Z5972,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2982,(R Z6962 u70 70),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3261,(R Z7291 u64 64),(R u1 Z41 1)⟩,⟨(R u24 Z1096 24),Z4713,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1784,Z5245,Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z6330,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3551,Z7562,(R Z273 u14 14)⟩,⟨(R u24 Z1206 24),(R Z4884 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1986,(R (R (R Z5409 u84 84) u112 112) u124 124),Z1986,Z1986⟩,⟨Z2731,Z6610,Z2731,Z2731⟩⟩,⟨⟨(R Z484 u14 14),Z3823,(R Z7790 u64 64),(R Z484 u14 14)⟩,⟨Z1371,(R (R Z5069 u14 14) u78 78),Z1371,Z1371⟩,⟨(R Z2100 u112 112),(R Z5756 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2839,Z6850,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4161 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1571 u78 78),(R (R Z5148 u14 14) u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2314 109),(R Z6028 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),(R Z7004 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3322,Z7435,(R u1 Z104 1)⟩,⟨Z1112,(R (R Z4758 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1856,(R Z5293 u112 112),Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6378,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z335,Z3613,Z7608,Z335⟩,⟨(R u24 Z1222 24),(R (R Z4909 u14 14) u78 78),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2026,(R Z5499 u112 112),Z2026,Z2026⟩,⟨Z2769,Z6678,Z2769,Z2769⟩⟩,⟨⟨(R u43 Z519 43),Z3864,(R Z7829 u64 64),(R u43 Z519 43)⟩,⟨(R u92 Z1440 92),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2200,Z5789,Z2200,Z2200⟩,⟨Z2872,Z6876,Z2872,Z2872⟩⟩,⟨⟨Z907,(R (R Z4184 u14 14) u78 78),Z907,Z907⟩,⟨Z1604,(R (R Z5164 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u45 Z2331 45),(R Z6090 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3134 109),(R Z7029 u70 70),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z164,Z3380,Z7477,Z164⟩,⟨(R u24 Z1150 24),(R Z4781 u124 124),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1882,(R Z5336 u84 84),Z1882,Z1882⟩,⟨Z2628,Z6430,Z2628,Z2628⟩⟩,⟨⟨(R u24 Z356 24),Z3694,Z7699,(R u24 Z356 24)⟩,⟨(R u93 Z1293 93),(R Z4938 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2054,(R Z5574 u124 124),Z2054,Z2054⟩,⟨Z2785,(R Z6722 u70 70),Z2785,Z2785⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z3979 u14 14) u78 78),(R Z7848 u64 64),(R Z589 u28 28)⟩,⟨(R u93 Z1500 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2230 107),(R Z5857 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R Z6935 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z979,Z4340,Z979,Z979⟩,⟨Z1625,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6150,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3185,Z7170,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,Z7261,(R u65 Z27 65)⟩,⟨(R Z1064 u29 29),Z4620,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1770,(R Z5204 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z6232 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3505,(R Z7538 u64 64),(R u1 Z206 1)⟩,⟨Z1192,Z4860,Z1192,Z1192⟩,⟨Z1958,(R Z5384 u84 84),Z1958,Z1958⟩,⟨(R u49 Z2682 49),Z6582,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z3774,Z7774,Z406⟩,⟨Z1343,(R Z5055 u124 124),Z1343,Z1343⟩,⟨Z2078,Z5648,Z2078,Z2078⟩,⟨Z2823,(R Z6805 u64 64),Z2823,Z2823⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4138 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1543 u14 14) u29 29),(R (R Z5125 u14 14) u78 78),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u107 Z2272 107),Z5986,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2992,(R Z6967 u70 70),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3294,Z7405,(R u1 Z45 1)⟩,⟨Z1100,(R Z4724 u124 124),Z1100,Z1100⟩,⟨(R u107 Z1819 107),Z5270,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6338,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z310,Z3559,Z7582,Z310⟩,⟨(R u24 Z1210 24),Z4888,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1993 u70 70),Z5434,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2750,Z6634,Z2750,Z2750⟩⟩,⟨⟨Z495,Z3842,(R Z7795 u64 64),Z495⟩,⟨(R Z1384 u28 28),(R (R (R Z5073 u14 14) u78 78) u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5764,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2844 24),(R Z6855 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4168 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1579,Z1579⟩,⟨(R u109 Z2319 109),(R Z6046 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3045 107),(R (R Z7008 u64 64) u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,(R Z7443 u64 64),(R u65 Z118 65)⟩,⟨Z1126,(R (R Z4762 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1863,(R Z5303 u112 112),Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6390,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3635,Z7614,Z343⟩,⟨(R u24 Z1226 24),(R (R Z4914 u14 14) u78 78),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2034,Z5505,Z2034,Z2034⟩,⟨Z2773,(R Z6688 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z542 107),Z3874,Z7834,(R u107 Z542 107)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R Z5090 u14 14) u78 78),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨Z2204,Z5798,Z2204,Z2204⟩,⟨Z2880,(R Z6890 u70 70),Z2880,Z2880⟩⟩,⟨⟨Z928,Z4224,Z928,Z928⟩,⟨Z1608,(R (R Z5168 u14 14) u78 78),Z1608,Z1608⟩,⟨(R u45 Z2337 45),Z6102,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3143 109),(R (R Z7035 u64 64) u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z174,Z3415,Z7484,Z174⟩,⟨(R u24 Z1154 24),(R (R Z4794 u84 84) u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1886,(R Z5343 u84 84),Z1886,Z1886⟩,⟨Z2647,(R Z6446 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u24 Z363 24),Z3716,(R Z7711 u64 64),(R u24 Z363 24)⟩,⟨Z1312,(R Z4976 u124 124),Z1312,Z1312⟩,⟨Z2058,(R Z5579 u112 112),Z2058,Z2058⟩,⟨Z2796,(R Z6728 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z606,Z4012,Z606,Z606⟩,⟨(R u93 Z1507 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2235 107),(R Z5865 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,(R Z6940 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z983 u84 84),Z4415,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u49 Z2492 49),Z6160,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3193,Z7195,Z3193,Z3193⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3199,Z7211,(R u1 Z4 1)⟩,⟨(R u24 Z990 24),Z4480,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5189 u14 14) u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z6182,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3460,Z7492,Z185⟩,⟨Z1159,Z4805,Z1159,Z1159⟩,⟨(R u45 Z1892 45),(R Z5355 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2653,Z6514,Z2653,Z2653⟩⟩,⟨⟨(R u24 Z369 24),Z3756,Z7723,(R u24 Z369 24)⟩,⟨Z1317,Z5014,Z1317,Z1317⟩,⟨Z2063,(R Z5614 u124 124),Z2063,Z2063⟩,⟨Z2810,Z6760,Z2810,Z2810⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4052 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1515 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u107 Z2240 107),Z5903,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2962,(R (R Z6945 u64 64) u70 70),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3236 u64 64),Z7278,(R u65 Z34 65)⟩,⟨Z1072,Z4648,Z1072,Z1072⟩,⟨Z1776,Z5225,Z1776,Z1776⟩,⟨(R u113 Z2521 113),Z6306,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3522,Z7547,(R Z244 u70 70)⟩,⟨(R Z1197 u88 88),Z4867,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,(R (R Z5392 u84 84) u112 112),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3800,Z7779,(R u65 Z446 65)⟩,⟨(R u92 Z1348 92),(R (R Z5061 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2087,Z5672,Z2087,Z2087⟩,⟨Z2832,Z6814,Z2832,Z2832⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4150 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1549 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2300 45),Z6006,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2997,(R Z6986 u70 70),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3313 u112 112) u124 124),Z7414,(R u65 Z70 65)⟩,⟨Z1105,Z4747,Z1105,Z1105⟩,⟨Z1837,Z5276,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,Z3578,Z7599,Z328⟩,⟨(R u24 Z1215 24),Z4900,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2006,Z5473,Z2006,Z2006⟩,⟨Z2758,(R Z6652 u64 64),Z2758,Z2758⟩⟩,⟨⟨(R Z506 u78 78),Z3854,(R Z7811 u64 64),(R Z506 u78 78)⟩,⟨(R u92 Z1390 92),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2175,(R Z5774 u112 112),Z2175,Z2175⟩,⟨(R u24 Z2856 24),Z6865,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4174 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,(R (R Z5157 u14 14) u78 78),Z1590,Z1590⟩,⟨(R u109 Z2324 109),(R Z6068 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3076 u28 28),(R Z7020 u70 70),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,Z7458,(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),(R (R Z4767 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1874,(R (R Z5324 u84 84) u124 124),Z1874,Z1874⟩,⟨(R u113 Z2605 113),(R Z6400 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z348,Z3656,Z7625,Z348⟩,⟨Z1278,(R (R Z4919 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2047,(R Z5527 u112 112),Z2047,Z2047⟩,⟨Z2778,(R Z6706 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z554 107),Z3881,(R Z7841 u64 64),(R u107 Z554 107)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R Z5096 u14 14) u78 78),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u43 Z2222 43),(R (R Z5829 u112 112) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2891 u88 88),(R Z6908 u70 70),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z934,(R Z4260 u84 84),Z934,Z934⟩,⟨(R u93 Z1613 93),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2382,Z6118,Z2382,Z2382⟩,⟨Z3158,(R Z7144 u64 64),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3204,(R Z7226 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z996 24),Z4512,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1731,(R Z5194 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6206,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3491,(R Z7500 u64 64),(R Z191 u84 84)⟩,⟨Z1185,(R Z4821 u112 112),Z1185,Z1185⟩,⟨(R u109 Z1930 109),(R Z5362 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u124 124),Z6526,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z386,Z3761,Z7728,Z386⟩,⟨Z1327,(R Z5033 u124 124),Z1327,Z1327⟩,⟨Z2067,Z5623,Z2067,Z2067⟩,⟨Z2816,Z6787,Z2816,Z2816⟩⟩,⟨⟨Z724,(R (R (R Z4126 u14 14) u78 78) u84 84),Z724,Z724⟩,⟨Z1519,(R (R Z5118 u14 14) u78 78),Z1519,Z1519⟩,⟨(R u43 Z2246 43),Z5960,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2972,(R Z6955 u70 70),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3255,(R Z7286 u64 64),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z4692,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1780,Z5233,Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z6320,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,Z3546,(R Z7556 u64 64),Z270⟩,⟨(R u24 Z1203 24),Z4876,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1980,(R Z5402 u84 84),Z1980,Z1980⟩,⟨(R u113 Z2720 113),(R Z6600 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z474,Z3817,(R Z7786 u64 64),Z474⟩,⟨Z1353,(R (R Z5066 u14 14) u78 78),Z1353,Z1353⟩,⟨(R Z2096 u112 112),Z5753,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2836,(R Z6838 u64 64),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4156 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1558,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1558,Z1558⟩,⟨(R u45 Z2311 45),Z6018,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3009 43),(R (R Z6991 u64 64) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,Z7419,(R u1 Z89 1)⟩,⟨(R u24 Z1109 24),(R (R Z4754 u14 14) u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1849,(R Z5282 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6368,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,Z3602,Z7603,Z332⟩,⟨(R u24 Z1219 24),(R (R Z4906 u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2020,(R Z5483 u112 112),Z2020,Z2020⟩,⟨Z2763,(R Z6670 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R Z510 u78 78),Z3861,Z7823,(R Z510 u78 78)⟩,⟨(R u92 Z1395 92),(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2195,(R (R Z5780 u112 112) u124 124),Z2195,Z2195⟩,⟨Z2868,Z6871,Z2868,Z2868⟩⟩,⟨⟨Z894,(R (R Z4181 u14 14) u78 78),Z894,Z894⟩,⟨(R u93 Z1600 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2328 109),(R Z6078 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R (R Z7026 u64 64) u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z160,Z3375,(R Z7473 u64 64),Z160⟩,⟨(R (R Z1147 u70 70) u88 88),Z4777,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1878,(R Z5332 u84 84),Z1878,Z1878⟩,⟨(R u113 Z2616 113),Z6418,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z352,Z3683,(R Z7631 u64 64),Z352⟩,⟨(R u93 Z1286 93),Z4930,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2051,Z5550,Z2051,Z2051⟩,⟨Z2782,(R Z6713 u70 70),Z2782,Z2782⟩⟩,⟨⟨Z565,Z3885,(R Z7845 u64 64),Z565⟩,⟨(R u93 Z1497 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2227 107),(R Z5846 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2908 49),(R (R Z6916 u64 64) u70 70),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z958,(R Z4300 u84 84),Z958,Z958⟩,⟨Z1617,(R (R Z5177 u14 14) u78 78),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6138,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3181 u64 64),(R Z7157 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3208,Z7246,(R u65 Z23 65)⟩,⟨(R u24 Z1008 24),Z4584,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1756,(R Z5200 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6222,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R Z7521 u64 64),(R u1 Z195 1)⟩,⟨Z1189,Z4828,Z1189,Z1189⟩,⟨Z1947,(R Z5378 u84 84),Z1947,Z1947⟩,⟨(R (R Z2679 u84 84) u124 124),Z6574,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3767,Z7769,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u92 Z1337 92),(R Z5047 u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2074,(R (R Z5644 u112 112) u124 124),Z2074,Z2074⟩,⟨Z2820,Z6800,Z2820,Z2820⟩⟩,⟨⟨Z750,(R (R Z4132 u14 14) u78 78),Z750,Z750⟩,⟨Z1537,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1537,Z1537⟩,⟨(R u43 Z2250 43),Z5974,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2989,(R Z6963 u70 70),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3262,(R Z7292 u64 64),(R u1 Z42 1)⟩,⟨(R u24 Z1097 24),Z4715,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u43 Z1789 43),Z5248,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6332,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3553,(R Z7563 u64 64),Z300⟩,⟨(R u24 Z1207 24),Z4885,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1990,(R (R Z5412 u84 84) u124 124),Z1990,Z1990⟩,⟨Z2734,Z6620,Z2734,Z2734⟩⟩,⟨⟨(R Z485 u14 14),Z3825,Z7791,(R Z485 u14 14)⟩,⟨(R Z1381 u28 28),(R (R (R Z5070 u14 14) u78 78) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2101 u112 112),Z5757,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2840,Z6851,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4163 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1572,(R (R Z5149 u14 14) u78 78),Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R Z6034 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R Z7005 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3323,Z7438,(R u65 Z115 65)⟩,⟨Z1113,(R (R Z4759 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1858,Z5294,Z1858,Z1858⟩,⟨(R u49 Z2577 49),Z6382,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z336,Z3620,(R Z7611 u64 64),Z336⟩,⟨(R u24 Z1223 24),(R (R Z4911 u14 14) u78 78),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2028,(R (R Z5500 u112 112) u124 124),Z2028,Z2028⟩,⟨Z2770,Z6682,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z521 43),Z3866,(R Z7831 u64 64),(R u43 Z521 43)⟩,⟨(R u92 Z1442 92),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2201,(R Z5791 u112 112),Z2201,Z2201⟩,⟨Z2874,(R Z6877 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z908,(R (R Z4186 u14 14) u78 78),Z908,Z908⟩,⟨Z1605,(R (R Z5165 u14 14) u78 78),Z1605,Z1605⟩,⟨(R u45 Z2332 45),(R Z6094 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),(R (R Z7030 u64 64) u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z166,Z3382,(R Z7478 u64 64),Z166⟩,⟨(R u24 Z1151 24),Z4783,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1883,(R (R Z5337 u84 84) u124 124),Z1883,Z1883⟩,⟨Z2637,Z6434,Z2637,Z2637⟩⟩,⟨⟨(R u24 Z359 24),Z3707,Z7701,(R u24 Z359 24)⟩,⟨(R u93 Z1299 93),(R (R Z4947 u84 84) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2055,Z5575,Z2055,Z2055⟩,⟨Z2786,(R Z6725 u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z3980 u14 14) u78 78),(R Z7850 u64 64),(R u92 Z594 92)⟩,⟨(R u93 Z1501 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2232 107),Z5858,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R Z6937 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z980,Z4366,Z980,Z980⟩,⟨(R u24 Z1627 24),(R (R Z5181 u14 14) u78 78),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R Z2456 u64 64),Z6152,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3186,(R Z7172 u64 64),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3229,Z7263,(R u65 Z28 65)⟩,⟨Z1065,Z4624,Z1065,Z1065⟩,⟨Z1771,(R (R Z5205 u84 84) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2517 113),Z6294,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,Z7542,(R u65 Z232 65)⟩,⟨Z1193,Z4861,Z1193,Z1193⟩,⟨Z1959,(R (R Z5385 u84 84) u112 112),Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z6584,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R Z7775 u64 64),(R u1 Z414 1)⟩,⟨(R u92 Z1344 92),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2079,(R Z5650 u124 124),Z2079,Z2079⟩,⟨Z2827,Z6809,Z2827,Z2827⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4140 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1544 u14 14) u29 29),(R (R Z5126 u14 14) u78 78),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u107 Z2277 107),Z5994,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2993 u124 124),(R Z6968 u70 70),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3299,Z7406,(R u65 Z63 65)⟩,⟨Z1101,Z4732,Z1101,Z1101⟩,⟨(R u107 Z1827 107),Z5271,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6340,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z320,Z3560,Z7583,Z320⟩,⟨(R u24 Z1211 24),(R Z4894 u112 112),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z1994 u70 70),Z5435,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2752,Z6638,Z2752,Z2752⟩⟩,⟨⟨Z499,Z3845,(R Z7796 u64 64),Z499⟩,⟨(R Z1385 u28 28),(R (R (R Z5074 u14 14) u78 78) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5768,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,Z6857,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,(R (R Z5153 u14 14) u78 78),Z1580,Z1580⟩,⟨(R u109 Z2320 109),(R Z6050 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3047 u124 124),(R Z7012 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,Z7454,(R u65 Z125 65)⟩,⟨Z1128,(R (R (R Z4763 u14 14) u78 78) u112 112),Z1128,Z1128⟩,⟨Z1864,(R (R Z5304 u112 112) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6392,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z344,Z3637,(R Z7617 u64 64),Z344⟩,⟨(R u24 Z1227 24),(R (R Z4915 u14 14) u78 78),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2038,(R Z5507 u124 124),Z2038,Z2038⟩,⟨Z2774,Z6694,Z2774,Z2774⟩⟩,⟨⟨(R u107 Z545 107),Z3875,Z7835,(R u107 Z545 107)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R Z5092 u14 14) u78 78),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨Z2205,(R Z5807 u112 112),Z2205,Z2205⟩,⟨Z2883,(R Z6899 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R Z930 u84 84),(R Z4236 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1609 93),(R (R (R Z5169 u14 14) u78 78) u124 124),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 Z2360 109),Z6110,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),(R (R Z7036 u64 64) u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z176,Z3417,(R Z7485 u64 64),Z176⟩,⟨(R u24 Z1155 24),(R Z4795 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1887,(R Z5346 u84 84),Z1887,Z1887⟩,⟨Z2648,Z6498,Z2648,Z2648⟩⟩,⟨⟨(R u24 Z365 24),Z3718,Z7714,(R u24 Z365 24)⟩,⟨Z1313,(R Z4999 u124 124),Z1313,Z1313⟩,⟨Z2059,(R Z5580 u112 112),Z2059,Z2059⟩,⟨Z2797,(R (R Z6730 u64 64) u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u92 Z607 92),Z4020,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u93 Z1509 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2236 107),(R (R Z5866 u112 112) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2949,(R Z6941 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R Z984 u84 84),Z4420,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u92 Z1652 92),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2495 49),Z6162,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3195,Z7196,Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3200,Z7218,(R u1 Z8 1)⟩,⟨Z992,Z4492,Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5190 u14 14) u78 78) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6190,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3473,Z7493,(R Z188 u84 84)⟩,⟨Z1160,Z4806,Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z5356 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2654,Z6516,Z2654,Z2654⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3758,Z7724,(R u24 (R u16 Z370 16) 24)⟩,⟨Z1324,Z5017,Z1324,Z1324⟩,⟨Z2064,Z5615,Z2064,Z2064⟩,⟨Z2811,(R Z6763 u64 64),Z2811,Z2811⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4060 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1516 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u107 Z2241 107),(R Z5954 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2965,(R Z6946 u70 70),Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z35,Z3239,Z7281,Z35⟩,⟨(R u93 Z1076 93),(R Z4684 u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1777,(R Z5230 u112 112),Z1777,Z1777⟩,⟨Z2522,Z6314,Z2522,Z2522⟩⟩,⟨⟨Z263,Z3524,Z7548,Z263⟩,⟨(R Z1198 u88 88),Z4868,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1970,(R Z5397 u84 84),Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R Z6597 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3810,(R Z7781 u64 64),(R u65 Z449 65)⟩,⟨(R u92 Z1349 92),(R (R Z5063 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2088,Z5680,Z2088,Z2088⟩,⟨Z2833,Z6815,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4151 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1550 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2306 45),Z6010,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2998 u124 124),(R Z6987 u70 70),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3314 u112 112),Z7415,(R u65 Z71 65)⟩,⟨(R u24 Z1106 24),(R (R Z4751 u14 14) u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1838,Z5278,Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z329,Z3579,Z7600,Z329⟩,⟨(R u24 Z1216 24),Z4903,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2015,Z5477,Z2015,Z2015⟩,⟨Z2759,Z6654,Z2759,Z2759⟩⟩,⟨⟨(R Z507 u78 78),Z3858,(R Z7814 u64 64),(R Z507 u78 78)⟩,⟨(R u92 Z1391 92),(R (R (R Z5080 u14 14) u78 78) u84 84),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2176,(R Z5776 u124 124),Z2176,Z2176⟩,⟨(R u24 Z2859 24),(R Z6868 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4176 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,(R (R Z5158 u14 14) u78 78),Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R Z6070 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7021 u64 64) u70 70),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3359,Z7459,Z139⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4768 u84 84),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1875,(R Z5327 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2612 113),Z6406,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z349,Z3671,(R Z7626 u64 64),Z349⟩,⟨(R Z1279 u29 29),(R (R Z4920 u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2048,Z5544,Z2048,Z2048⟩,⟨Z2779,(R Z6708 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z556 107),Z3882,(R Z7842 u64 64),(R u107 Z556 107)⟩,⟨(R u93 Z1493 93),(R (R (R Z5097 u14 14) u78 78) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2224 43),(R Z5830 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2892 u88 88),(R Z6910 u70 70),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z936,(R Z4274 u84 84),Z936,Z936⟩,⟨(R u93 Z1614 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6126,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3176,Z7147,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3205,Z7239,(R u65 Z20 65)⟩,⟨Z999,Z4562,Z999,Z999⟩,⟨Z1742,(R Z5196 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z6210,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3493,Z7517,(R Z192 u84 84)⟩,⟨Z1186,Z4822,Z1186,Z1186⟩,⟨(R u109 Z1931 109),(R Z5373 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6530 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3762,(R Z7729 u64 64),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u92 Z1334 92),Z5034,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2068,Z5626,Z2068,Z2068⟩,⟨Z2817,Z6788,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4127 u14 14) u78 78) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1530,(R (R Z5119 u14 14) u78 78),Z1530,Z1530⟩,⟨(R u43 Z2247 43),Z5962,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,(R Z6957 u70 70),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3258,Z7288,(R u1 Z39 1)⟩,⟨Z1091,(R Z4708 u112 112),Z1091,Z1091⟩,⟨Z1781,Z5241,Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6322,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3547,Z7559,(R Z271 u14 14)⟩,⟨(R u24 Z1204 24),(R Z4878 u112 112),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1981,(R Z5404 u84 84),Z1981,Z1981⟩,⟨(R u113 Z2725 113),Z6602,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z475,Z3818,Z7787,Z475⟩,⟨Z1358,(R (R Z5067 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2097 u112 112),Z5754,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2837,Z6848,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4158 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1560,(R (R Z5136 u14 14) u78 78),Z1560,Z1560⟩,⟨(R u45 Z2312 45),Z6022,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3011 43),(R Z7002 u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z7421,(R u1 Z91 1)⟩,⟨(R u24 Z1110 24),(R (R Z4755 u14 14) u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1850,Z5288,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6372,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z3603,(R Z7604 u64 64),Z333⟩,⟨(R u24 Z1220 24),(R (R Z4907 u14 14) u78 78),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2021,Z5484,Z2021,Z2021⟩,⟨Z2764,(R Z6672 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z511 u78 78),Z3862,(R Z7826 u64 64),(R Z511 u78 78)⟩,⟨Z1403,(R (R (R Z5084 u14 14) u78 78) u84 84),Z1403,Z1403⟩,⟨Z2197,Z5785,Z2197,Z2197⟩,⟨Z2869,Z6872,Z2869,Z2869⟩⟩,⟨⟨Z904,(R (R Z4182 u14 14) u78 78),Z904,Z904⟩,⟨(R u93 Z1601 93),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2329,(R Z6082 u70 70),Z2329,Z2329⟩,⟨(R u45 Z3117 45),(R Z7027 u70 70),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z161,Z3376,Z7474,Z161⟩,⟨Z1148,(R Z4779 u112 112),Z1148,Z1148⟩,⟨Z1879,(R Z5333 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6422,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z3684,(R Z7632 u64 64),Z353⟩,⟨(R u93 Z1287 93),Z4933,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2052,(R Z5567 u112 112),Z2052,Z2052⟩,⟨Z2783,(R Z6717 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z566 16),Z3886,Z7846,(R u16 Z566 16)⟩,⟨(R u93 Z1498 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2228 107),(R (R Z5854 u112 112) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),(R Z6932 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z959,(R Z4307 u84 84),Z959,Z959⟩,⟨Z1618,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1618,Z1618⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6140,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3182 u64 64),(R Z7162 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3209,(R Z7247 u64 64),(R u65 Z24 65)⟩,⟨Z1042,Z4592,Z1042,Z1042⟩,⟨Z1768,(R Z5201 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2514 113),Z6226,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3500,Z7531,(R u1 Z199 1)⟩,⟨Z1190,Z4834,Z1190,Z1190⟩,⟨Z1955,(R (R Z5379 u84 84) u124 124),Z1955,Z1955⟩,⟨(R (R Z2680 u84 84) u124 124),Z6576,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3769,Z7771,(R (R Z404 u80 80) u88 88)⟩,⟨Z1338,(R (R Z5048 u112 112) u124 124),Z1338,Z1338⟩,⟨Z2075,(R Z5645 u112 112),Z2075,Z2075⟩,⟨Z2821,Z6801,Z2821,Z2821⟩⟩,⟨⟨Z761,(R (R Z4134 u14 14) u78 78),Z761,Z761⟩,⟨(R (R Z1540 u14 14) u29 29),(R (R Z5123 u14 14) u78 78),(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u43 Z2252 43),Z5976,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2990,(R Z6964 u70 70),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3263,Z7398,(R u1 Z43 1)⟩,⟨(R u24 Z1098 24),Z4716,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u107 Z1815 107),Z5268,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6334,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z308,Z3555,Z7564,Z308⟩,⟨(R u24 Z1208 24),(R Z4886 u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z1991 u70 70),(R Z5414 u84 84),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2748,Z6622,Z2748,Z2748⟩⟩,⟨⟨Z488,Z3829,Z7792,Z488⟩,⟨(R Z1382 u28 28),(R (R Z5071 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2102,Z5761,Z2102,Z2102⟩,⟨Z2841,Z6852,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4164 u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1577,(R (R Z5150 u14 14) u78 78),Z1577,Z1577⟩,⟨(R u109 Z2316 109),(R Z6042 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),(R Z7006 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3324,Z7440,(R u65 Z116 65)⟩,⟨Z1114,(R (R Z4760 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1861,(R Z5300 u124 124),Z1861,Z1861⟩,⟨(R u49 Z2578 49),Z6384,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3632,Z7612,Z340⟩,⟨(R u24 Z1224 24),(R (R Z4912 u14 14) u78 78),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2029,(R Z5503 u124 124),Z2029,Z2029⟩,⟨Z2771,Z6684,Z2771,Z2771⟩⟩,⟨⟨(R u43 Z522 43),Z3868,(R Z7832 u64 64),(R u43 Z522 43)⟩,⟨(R u92 Z1445 92),(R (R Z5088 u14 14) u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2202,Z5792,Z2202,Z2202⟩,⟨Z2877,Z6879,Z2877,Z2877⟩⟩,⟨⟨Z926,(R (R Z4188 u14 14) u78 78),Z926,Z926⟩,⟨Z1606,(R (R Z5166 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u45 Z2334 45),(R (R Z6098 u64 64) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3139 109),(R Z7032 u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z167,Z3388,Z7479,Z167⟩,⟨(R u24 Z1152 24),(R Z4785 u84 84),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1884,(R Z5339 u84 84),Z1884,Z1884⟩,⟨Z2645,Z6438,Z2645,Z2645⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3708,Z7703,(R u24 (R u16 Z361 16) 24)⟩,⟨Z1304,(R (R Z4949 u84 84) u124 124),Z1304,Z1304⟩,⟨Z2056,(R Z5577 u112 112),Z2056,Z2056⟩,⟨Z2787,(R Z6726 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u92 Z599 92),Z3984,(R Z7851 u64 64),(R u92 Z599 92)⟩,⟨(R u93 Z1503 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2233 107),(R (R Z5863 u112 112) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R Z6938 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z981,Z4388,Z981,Z981⟩,⟨(R u16 Z1628 16),(R (R Z5182 u14 14) u78 78),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2490 49),Z6154,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3188,Z7191,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3232 u64 64),(R Z7264 u64 64),(R u65 Z29 65)⟩,⟨(R Z1067 u29 29),Z4628,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1772,(R Z5207 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6296,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,Z7543,(R u65 Z233 65)⟩,⟨Z1194,(R Z4863 u112 112),Z1194,Z1194⟩,⟨Z1962,(R Z5386 u84 84),Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6586,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z7776,(R u65 Z434 65)⟩,⟨(R u92 Z1345 92),(R (R Z5058 u14 14) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2081,(R Z5667 u112 112),Z2081,Z2081⟩,⟨Z2828,Z6811,Z2828,Z2828⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4142 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1545 u14 14),(R (R Z5128 u14 14) u78 78),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5996,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R Z2994 u124 124),(R Z6969 u70 70),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3305,Z7407,(R u65 Z64 65)⟩,⟨Z1102,(R (R Z4733 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u107 Z1828 107),(R Z5272 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6342,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z321,Z3561,Z7584,Z321⟩,⟨(R u24 Z1212 24),(R (R Z4895 u112 112) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1995 u70 70),(R Z5438 u112 112),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2754,Z6642,Z2754,Z2754⟩⟩,⟨⟨Z500,Z3847,(R Z7802 u64 64),Z500⟩,⟨(R u92 Z1387 92),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5769 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2847 24),(R Z6862 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1581,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1581,Z1581⟩,⟨(R u109 Z2321 109),(R Z6052 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),(R (R Z7015 u64 64) u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,Z7455,(R u65 Z126 65)⟩,⟨Z1130,(R (R Z4764 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1866,(R Z5307 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6394,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z345,Z3639,Z7618,Z345⟩,⟨Z1254,(R (R (R Z4916 u14 14) u78 78) u112 112),Z1254,Z1254⟩,⟨Z2043,Z5515,Z2043,Z2043⟩,⟨Z2775,(R Z6698 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u107 Z547 107),Z3876,(R Z7836 u64 64),(R u107 Z547 107)⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z5093 u14 14) u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2206,(R Z5818 u112 112),Z2206,Z2206⟩,⟨(R Z2888 u88 88),(R (R Z6900 u64 64) u70 70),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4244 u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1610 93),(R (R Z5170 u14 14) u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2361 109),Z6112,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7102,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z178,Z3418,(R Z7487 u64 64),Z178⟩,⟨(R u24 Z1156 24),(R (R Z4796 u84 84) u124 124),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1888,(R Z5348 u84 84),Z1888,Z1888⟩,⟨Z2649,Z6502,Z2649,Z2649⟩⟩,⟨⟨Z366,Z3719,Z7718,Z366⟩,⟨Z1314,Z5001,Z1314,Z1314⟩,⟨Z2060,(R Z5584 u124 124),Z2060,Z2060⟩,⟨Z2801,Z6742,Z2801,Z2801⟩⟩,⟨⟨(R u92 Z611 92),(R Z4040 u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u93 Z1510 93),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2237 107),(R Z5869 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2958,(R Z6942 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R Z985 u84 84),Z4448,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u92 Z1658 92),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2497 49),Z6174,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3196,Z7198,Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3201,Z7221,(R u1 Z12 1)⟩,⟨Z993,(R Z4502 u124 124),Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6198,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3488,Z7497,Z189⟩,⟨Z1161,(R Z4808 u112 112),Z1161,Z1161⟩,⟨(R u109 Z1924 109),(R (R Z5358 u84 84) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2660,Z6518,Z2660,Z2660⟩⟩,⟨⟨(R u24 Z372 24),Z3759,Z7725,(R u24 Z372 24)⟩,⟨Z1325,(R Z5018 u124 124),Z1325,Z1325⟩,⟨Z2065,Z5621,Z2065,Z2065⟩,⟨Z2812,Z6779,Z2812,Z2812⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4122 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1517 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u43 Z2243 43),(R Z5956 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2970,(R Z6948 u70 70),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3242,(R Z7282 u64 64),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z4688,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1778,Z5231,Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z6316,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3525,(R Z7551 u64 64),(R Z268 u14 14)⟩,⟨(R Z1199 u88 88),Z4869,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,(R (R Z5398 u84 84) u112 112),Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z6598 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z3813,Z7782,Z455⟩,⟨Z1350,(R (R Z5064 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2091,(R Z5701 u112 112),Z2091,Z2091⟩,⟨Z2834,Z6833,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4152 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1552 93),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2307 45),Z6012,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R Z6988 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z3315 u112 112) u124 124),Z7417,(R Z87 u70 70)⟩,⟨(R u24 Z1107 24),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1843,(R Z5280 u112 112),Z1843,Z1843⟩,⟨(R u113 Z2555 113),Z6358,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z330,Z3598,Z7601,Z330⟩,⟨(R u24 Z1217 24),(R (R Z4904 u14 14) u78 78),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2017,(R Z5478 u124 124),Z2017,Z2017⟩,⟨Z2760,Z6658,Z2760,Z2760⟩⟩,⟨⟨(R Z508 u78 78),Z3859,(R Z7817 u64 64),(R Z508 u78 78)⟩,⟨(R u92 Z1393 92),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2177,Z5777,Z2177,Z2177⟩,⟨(R Z2861 u64 64),Z6869,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1592,(R (R Z5159 u14 14) u78 78),Z1592,Z1592⟩,⟨(R u109 Z2326 109),(R Z6072 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7022 u70 70),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3372,(R Z7460 u64 64),Z141⟩,⟨(R (R Z1145 u70 70) u88 88),Z4775,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1876,(R Z5328 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2613 113),Z6414,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z350,Z3672,Z7628,Z350⟩,⟨(R u93 Z1281 93),(R Z4921 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,(R Z5546 u112 112),Z2049,Z2049⟩,⟨Z2780,(R Z6710 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z557 107),Z3883,Z7843,(R u107 Z557 107)⟩,⟨(R u93 Z1494 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u43 Z2225 43),(R Z5838 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,(R Z6911 u70 70),Z2893,Z2893⟩⟩,⟨⟨Z941,(R Z4276 u84 84),Z941,Z941⟩,⟨Z1615,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1615,Z1615⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6134,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3179 u64 64),Z7149,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3206,Z7242,(R u65 Z21 65)⟩,⟨(R u24 Z1001 24),(R Z4572 u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1754,(R Z5198 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3495,Z7518,(R Z193 u84 84)⟩,⟨Z1187,(R Z4823 u124 124),Z1187,Z1187⟩,⟨Z1939,(R Z5376 u84 84),Z1939,Z1939⟩,⟨(R Z2677 u84 84),(R Z6532 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3763,(R Z7731 u64 64),(R (R Z401 u70 70) u80 80)⟩,⟨(R u92 Z1335 92),(R Z5042 u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2069,(R Z5638 u112 112),Z2069,Z2069⟩,⟨Z2818,Z6789,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z730 16),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1532,(R (R Z5120 u14 14) u78 78),Z1532,Z1532⟩,⟨(R u43 Z2248 43),Z5970,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2979,(R Z6960 u70 70),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3260,(R Z7289 u64 64),(R u1 Z40 1)⟩,⟨Z1095,(R Z4712 u124 124),Z1095,Z1095⟩,⟨Z1782,(R Z5244 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6326,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3550,(R Z7560 u64 64),(R Z272 u14 14)⟩,⟨(R u24 Z1205 24),Z4879,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1983,(R (R Z5408 u84 84) u112 112),Z1983,Z1983⟩,⟨(R u113 Z2726 113),Z6606,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3820,Z7788,(R Z480 u14 14)⟩,⟨Z1360,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1360,Z1360⟩,⟨(R Z2099 u112 112),Z5755,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2838,Z6849,Z2838,Z2838⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4160 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1563,(R (R Z5137 u14 14) u78 78),Z1563,Z1563⟩,⟨(R u109 Z2313 109),(R Z6026 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3018 43),(R Z7003 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,(R Z7422 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z1111 24),(R (R Z4756 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1853,(R Z5289 u124 124),Z1853,Z1853⟩,⟨Z2575,Z6374,Z2575,Z2575⟩⟩,⟨⟨Z334,Z3604,Z7607,Z334⟩,⟨(R u24 Z1221 24),(R (R Z4908 u14 14) u78 78),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2022,(R Z5485 u124 124),Z2022,Z2022⟩,⟨Z2768,Z6674,Z2768,Z2768⟩⟩,⟨⟨Z512,Z3863,Z7828,Z512⟩,⟨Z1412,(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),Z1412,Z1412⟩,⟨Z2198,(R Z5786 u124 124),Z2198,Z2198⟩,⟨Z2871,(R Z6873 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z906,(R (R Z4183 u14 14) u78 78),Z906,Z906⟩,⟨(R u93 Z1602 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2330 45),(R Z6086 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),(R Z7028 u70 70),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z162,Z3378,Z7475,Z162⟩,⟨(R u24 Z1149 24),Z4780,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1880,(R (R Z5335 u84 84) u112 112),Z1880,Z1880⟩,⟨Z2626,Z6426,Z2626,Z2626⟩⟩,⟨⟨Z354,Z3690,Z7698,Z354⟩,⟨(R u93 Z1292 93),Z4935,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2053,Z5568,Z2053,Z2053⟩,⟨Z2784,(R Z6718 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z3978 u14 14) u78 78),(R Z7847 u64 64),(R u16 Z576 16)⟩,⟨(R u93 Z1499 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2229 107),(R Z5855 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),(R Z6933 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z960,Z4314,Z960,Z960⟩,⟨Z1623,(R (R Z5179 u14 14) u78 78),Z1623,Z1623⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6142,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3184 u64 64),(R Z7169 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3210,Z7259,(R u65 Z25 65)⟩,⟨(R Z1063 u29 29),Z4596,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1769,(R (R Z5203 u84 84) u112 112),Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6230 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3501,Z7535,(R u1 Z200 1)⟩,⟨Z1191,Z4859,Z1191,Z1191⟩,⟨Z1956,(R Z5382 u84 84),Z1956,Z1956⟩,⟨Z2681,Z6578,Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3773,Z7772,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1342,Z5052,Z1342,Z1342⟩,⟨Z2076,(R Z5647 u124 124),Z2076,Z2076⟩,⟨Z2822,Z6802,Z2822,Z2822⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4136 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1541 u29 29),(R (R (R Z5124 u14 14) u78 78) u124 124),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u107 Z2270 107),Z5978,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2991,(R Z6966 u70 70),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3292,Z7402,(R u1 Z44 1)⟩,⟨(R u24 Z1099 24),Z4720,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u107 Z1818 107),Z5269,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6336,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,Z3557,(R Z7566 u64 64),Z309⟩,⟨(R u24 Z1209 24),Z4887,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1992 u70 70),Z5431,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2749,Z6630,Z2749,Z2749⟩⟩,⟨⟨Z489,Z3830,(R Z7793 u64 64),Z489⟩,⟨(R Z1383 u28 28),(R (R Z5072 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5763 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,Z6853,Z2843,Z2843⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (R Z4166 u14 14) u78 78),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1578,(R (R Z5151 u14 14) u78 78),Z1578,Z1578⟩,⟨(R u109 Z2317 109),(R Z6044 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),(R Z7007 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,Z7442,(R u65 Z117 65)⟩,⟨Z1115,(R (R Z4761 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1862,Z5301,Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z341,Z3633,Z7613,Z341⟩,⟨(R u24 Z1225 24),(R (R Z4913 u14 14) u78 78),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2032,Z5504,Z2032,Z2032⟩,⟨Z2772,(R Z6686 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z531 43),Z3873,Z7833,(R u43 Z531 43)⟩,⟨(R u92 Z1451 92),(R (R Z5089 u14 14) u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2203,(R Z5797 u112 112),Z2203,Z2203⟩,⟨Z2878,(R Z6883 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z927,Z4216,Z927,Z927⟩,⟨Z1607,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1607,Z1607⟩,⟨(R u45 Z2335 45),(R (R Z6100 u64 64) u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7033 u64 64) u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z172,Z3412,(R Z7482 u64 64),Z172⟩,⟨(R u24 Z1153 24),(R Z4789 u84 84),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1885,(R Z5342 u84 84),Z1885,Z1885⟩,⟨Z2646,Z6442,Z2646,Z2646⟩⟩,⟨⟨(R u16 Z362 16),Z3712,(R Z7704 u64 64),(R u16 Z362 16)⟩,⟨Z1307,Z4969,Z1307,Z1307⟩,⟨Z2057,(R (R Z5578 u112 112) u124 124),Z2057,Z2057⟩,⟨Z2795,(R Z6727 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u92 Z605 92),(R Z3988 u84 84),(R Z7852 u64 64),(R u92 Z605 92)⟩,⟨(R u93 Z1506 93),(R (R Z5107 u14 14) u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2234 107),(R Z5864 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R Z6939 u70 70),Z2942,Z2942⟩⟩,⟨⟨Z982,Z4408,Z982,Z982⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (R (R Z5183 u14 14) u78 78) u112 112),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u49 Z2491 49),Z6158,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3189,Z7193,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3234 u64 64),(R Z7271 u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R Z4640 u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1774,(R Z5219 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6298,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3519,Z7544,(R u65 Z237 65)⟩,⟨(R Z1195 u88 88),Z4864,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1964,(R Z5390 u84 84),Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3795,Z7777,(R u65 Z437 65)⟩,⟨(R u92 Z1346 92),(R (R Z5059 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2082,(R Z5669 u124 124),Z2082,Z2082⟩,⟨Z2830,Z6812,Z2830,Z2830⟩⟩,⟨⟨Z776,(R (R Z4144 u14 14) u78 78),Z776,Z776⟩,⟨(R u93 Z1546 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2298 45),Z5998,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2995 u124 124),(R (R Z6970 u64 64) u70 70),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3311 u112 112) u124 124),(R Z7410 u64 64),(R u65 Z65 65)⟩,⟨Z1103,(R Z4735 u84 84),Z1103,Z1103⟩,⟨(R u107 Z1830 107),Z5273,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),(R Z6346 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z323,Z3572,(R Z7587 u64 64),Z323⟩,⟨(R u24 Z1213 24),(R Z4898 u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1996,(R Z5440 u124 124),Z1996,Z1996⟩,⟨Z2756,Z6646,Z2756,Z2756⟩⟩,⟨⟨Z501,Z3848,(R Z7807 u64 64),Z501⟩,⟨(R u92 Z1388 92),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5770,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2850 24),Z6863,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,(R (R Z5155 u14 14) u78 78),Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z6058 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7017 u70 70),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,Z7456,(R u65 Z127 65)⟩,⟨Z1139,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1139,Z1139⟩,⟨Z1867,(R Z5310 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6396,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z346,Z3641,(R Z7622 u64 64),Z346⟩,⟨(R Z1275 u29 29),(R (R Z4917 u14 14) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2044,Z5519,Z2044,Z2044⟩,⟨Z2776,(R Z6700 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z548 107),Z3878,Z7837,(R u107 Z548 107)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R Z5094 u14 14) u78 78),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u43 Z2212 43),Z5819,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2889 u88 88),(R Z6902 u70 70),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z932 u84 84),Z4246,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1611 93),(R (R Z5171 u14 14) u78 78),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2363 109),Z6114,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7125,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z180,Z3432,(R Z7488 u64 64),Z180⟩,⟨(R u24 Z1157 24),(R Z4798 u84 84),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1889,(R (R Z5349 u84 84) u124 124),Z1889,Z1889⟩,⟨Z2650,Z6506,Z2650,Z2650⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3722,Z7721,(R u24 (R u16 Z367 16) 24)⟩,⟨Z1315,Z5012,Z1315,Z1315⟩,⟨Z2061,Z5608,Z2061,Z2061⟩,⟨Z2807,(R Z6747 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R Z613 u80 80),Z4044,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1513 93),(R (R Z5111 u14 14) u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2238 107),(R Z5872 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2959,(R Z6943 u70 70),Z2959,Z2959⟩⟩,⟨⟨(R Z986 u84 84),(R Z4460 u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u92 Z1664 92),(R (R (R Z5187 u14 14) u78 78) u124 124),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u49 Z2499 49),Z6178,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3197,Z7200,Z3197,Z3197⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39676 ok39676)
