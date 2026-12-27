import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s28503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 9372080991117006307372) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644899552838074382) (lf 13153894412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9298240007368015970476)) (node (node (lf 5167489029) (lf 11543273516) (lf 5167489029) (lf 5167489029)) (node (lf 1581241) (lf 9371810780636921724982) (lf 1581241) (lf 1581241)) (node (lf 974937) (lf 12617777212) (lf 974937) (lf 974937)) (lf 16980549875)) (node (node (lf 12416360585) (lf 918841539252813888) (lf 12416360585) (lf 12416360585)) (node (lf 12819325111) (lf 8855392031758801862734) (lf 12819325111) (lf 12819325111)) (node (lf 778271) (lf 114360618450986) (lf 778271) (lf 778271)) (lf 139105067180221)) (node (node (lf 10773348923200854310916) (lf 8855274911780210950174) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 1098994320306765886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 7674728344649111994430) (lf 15503777959) (lf 15503777959)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040386703) (lf 123157785346106) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 10738581518) (lf 53331750412361) (lf 53331750412361)) (lf 17114734831)) (node (node (lf 927828394254614662) (lf 12482797626) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916399583387) (lf 7822284280641524072506) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023575) (lf 1044939577892864062) (lf 2023575) (lf 2023575)) (lf 17114783987)) (node (node (lf 12550627475) (lf 1135017068199903304) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028284) (lf 140752454746120) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 114361155321906) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544365527102)) (node (node (lf 12282290311) (lf 102265856147496) (lf 12282290311) (lf 12282290311)) (node (lf 110514274869385) (lf 93467615510536) (lf 110514274869385) (lf 110514274869385)) (lf 15638241481) (lf 3178809))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 17181032462) (lf 114912858317001) (lf 114912858317001)) (lf 13577312605488510992464)) (node (node (lf 151734014066692) (lf 16107724912) (lf 151734014066692) (lf 151734014066692)) (node (lf 1423205656064114732) (lf 7822320312737077985344) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056413) (lf 7010528450110397169700) (lf 2056413) (lf 2056413)) (lf 140753999134904)) (node (node (lf 10551960965571011592206) (lf 1080987068958376032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 1728672) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 114361960628286) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304359002353)) (node (node (lf 128104447402149) (lf 100067101294636) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 7674692286165279014920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726059) (lf 3260741))) (node (node (node (lf 4899282953) (lf 878307491057238046) (lf 4899282953) (lf 4899282953)) (node (lf 135802505322663) (lf 138552693194836) (lf 135802505322663) (lf 135802505322663)) (node (lf 696403) (lf 107762072190996) (lf 696403) (lf 696403)) (lf 1153054011731837136)) (node (node (lf 1302679) (lf 1080963977066709046) (lf 1302679) (lf 1302679)) (node (lf 69823350956087) (lf 9371900858127027437632) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 7674728330355460833316) (lf 6241820749) (lf 6241820749)) (lf 17114816755)) (node (node (lf 12953329823) (lf 100066161770526) (lf 12953329823) (lf 12953329823)) (node (lf 125907571875973) (lf 14161510460) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 130857722298476) (lf 16443547845) (lf 16443547845)) (lf 3293443)) (node (node (lf 15772000427) (lf 9371783753541599313964) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323595) (lf 129753110380556) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639757) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 103365704237220) (lf 112162400469046) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912858267791) (lf 15972810764) (lf 114912858267791) (lf 114912858267791)) (lf 69826572574823)) (node (node (lf 2080497675) (lf 878304193461829676) (lf 2080497675) (lf 2080497675)) (node (lf 34638710399019) (lf 9298077847537477845046) (lf 34638710399019) (lf 34638710399019)) (node (lf 778263) (lf 15570567272) (lf 778263) (lf 778263)) (lf 16980549845)) (node (node (lf 101165137297544) (lf 954870336271843392) (lf 101165137297544) (lf 101165137297544)) (node (lf 17114325179) (lf 9298167932724164952142) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 134151828045866) (lf 1826975) (lf 1826975)) (lf 141304224653501)) (node (node (lf 1026915284316102818) (lf 8265006123018195828766) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535120437257) (lf 9126903816) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 1153035866567475262) (lf 62129453998121) (lf 62129453998121)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 130853293572238) (lf 109964048269376) (lf 130853293572238) (lf 130853293572238)) (node (lf 6510223439) (lf 936836692953399310) (lf 6510223439) (lf 6510223439)) (lf 16040943823)) (node (node (lf 5435924489) (lf 13423108168) (lf 5435924489) (lf 5435924489)) (node (lf 138001528610987) (lf 7600959380553625829434) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 1062957274937262148) (lf 6510288969) (lf 6510288969)) (lf 16577781943)) (node (node (lf 12684845205) (lf 1080976073842098252) (lf 12684845205) (lf 12684845205)) (node (lf 141300197744829) (lf 87970460360718) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876163) (lf 104465953177656) (lf 1876163) (lf 1876163)) (lf 141304358985967)) (node (node (lf 8486322021408760414342) (lf 113260972589096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 97865662087176) (lf 128107132035269) (lf 128107132035269)) (lf 132506789159081) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 34638441930791) (lf 116561923440716) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595529) (lf 1153029266276384782) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107241)) (node (node (lf 1220755) (lf 17046986878) (lf 1220755) (lf 1220755)) (node (lf 139100906021037) (lf 9371846814931498893376) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826971) (lf 103365099356196) (lf 1826971) (lf 1826971)) (lf 2056315)) (node (node (lf 86441664369572064459407374) (lf 1144052854756982908) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 122608164274236) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 114362363281476) (lf 7047258149) (lf 7047258149)) (lf 17249067233)) (node (node (lf 128104447385737) (lf 112161729380396) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 7674701293364533772296) (lf 15772278987) (lf 15772278987)) (lf 16846250155) (lf 3408201))) (node (node (node (lf 13490004101) (lf 1008913529518686238) (lf 13490004101) (lf 13490004101)) (node (lf 9076626847213796245654) (lf 139653010145376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 765702107344224292) (lf 1728659) (lf 1728659)) (lf 16846332147)) (node (node (lf 12282159251) (lf 1144021519950659638) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705567) (lf 9372026958916594040896) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 104464745218086) (lf 15101305037) (lf 15101305037)) (lf 16846250171)) (node (node (lf 15101075617) (lf 112160789856286) (lf 15101075617) (lf 15101075617)) (node (lf 7822338331541218279556) (lf 13959323728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1153024870645727282) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 15772115115) (lf 8855337969871575646252) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629957) (lf 846766893925957644) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823949) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 12819194023) (lf 131953610063926) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297806) (lf 1062952873400696844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13503521126143666995278)) (node (node (lf 43432789794823) (lf 1144008874291871788) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638576115755) (lf 9371873831031705026614) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 2097312) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023543)) (node (node (lf 2080595987) (lf 1135012670153392192) (lf 2080595987) (lf 2080595987)) (node (lf 140200551833759) (lf 9371954912317672259668) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 8707709972986590625834) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445872513900345131196)) (node (node (lf 1368103) (lf 7822320294045380313118) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 78074452492296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960214593576) (lf 1153035866970128452) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 102816619585683) (lf 123158187999296) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436448841) (lf 90169483231246) (lf 5436448841) (lf 5436448841)) (lf 17114718415)) (node (node (lf 149538950184968) (lf 13826023502) (lf 149538950184968) (lf 149538950184968)) (node (lf 9224227824150619963546) (lf 7822347331036307374138) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 680011) (lf 1098992669026058320) (lf 680011) (lf 680011)) (lf 17249001705)) (node (node (lf 14832607381) (lf 954876383787122766) (lf 14832607381) (lf 14832607381)) (node (lf 141300197695649) (lf 140751649488910) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892547) (lf 17181376568) (lf 1892547) (lf 1892547)) (lf 140204578824383)) (node (node (lf 57727112241189) (lf 139649252048936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747652) (lf 107761266884616) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449976939) (lf 3408193))) (node (node (node (lf 10134610055) (lf 878296495940796446) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 139651667968076) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353741) (lf 1153051256509267982) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363537)) (node (node (lf 1745045) (lf 864791194952532022) (lf 1745045) (lf 1745045)) (node (lf 16980123837) (lf 7822347334334842257472) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 129753378816036) (lf 2056395) (lf 2056395)) (lf 8523833451)) (node (node (lf 8191075032088930599054) (lf 9371702681051725103134) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 14161313828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 129756331606096) (lf 6778560549) (lf 6778560549)) (lf 17249050817)) (node (node (lf 1044936279962468488) (lf 131952938975276) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 1153051256106614792) (lf 42336231399437) (lf 42336231399437)) (lf 68727060930637) (lf 3457357))) (node (node (node (lf 5033517067) (lf 1144021518340046878) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 7084387493895012302902) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762089264516544363790356) (lf 11141382182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 10805764245) (lf 918841538850160698) (lf 10805764245) (lf 10805764245)) (node (lf 106115691405471) (lf 9371873840927309676616) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353237) (lf 6936804525309719674918) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675347548)) (node (node (lf 1351843) (lf 131951999451166) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 15571083368) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 7674701321951836094524) (lf 16040927463) (lf 16040927463)) (lf 3522833)) (node (node (lf 24741897609229) (lf 8855355984270085161004) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298815690) (lf 11408850956) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 132507057627309) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 16040583339) (lf 109963645616186) (lf 16040583339) (lf 16040583339)) (node (lf 44535523156041) (lf 1062963868517138444) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735783)) (node (node (lf 10671480967) (lf 12214362166) (lf 10671480967) (lf 10671480967)) (node (lf 105016045559979) (lf 9298239977124063477814) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023647) (lf 1071957877122252856) (lf 2023647) (lf 2023647)) (lf 2023667)) (node (node (lf 1269907) (lf 1144019866924638272) (lf 1269907) (lf 1269907)) (node (lf 35738356260921) (lf 9372081019704308629600) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564942032) (lf 7674728333653995716650) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872510601273245884)) (node (node (lf 12282306727) (lf 9298167906335885885470) (lf 12282306727) (lf 12282306727)) (node (lf 99135754527527676485877768) (lf 140748226887688) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257833) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 1089973376620322978) (lf 112163608428616) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192777) (lf 107761669537806) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946257)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026797) (lf 9298113878533520130106) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 91270471270436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17248985273)) (node (node (lf 120958896832666) (lf 1135023665269669972) (lf 120958896832666) (lf 120958896832666)) (node (lf 1153027620231151776) (lf 950363984912433172) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 129754989428796) (lf 1925283) (lf 1925283)) (lf 9445881521099197104318)) (node (node (lf 31338833158153) (lf 9298023796645367906344) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 134149546344456) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7181262891) (lf 3522881))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 138552290541646) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080978823360118984) (lf 91269397528596) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419314385)) (node (node (lf 2080563219) (lf 927841589735833654) (lf 2080563219) (lf 2080563219)) (node (lf 35738356244535) (lf 9371873836529263165504) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 8560136017098110894116) (lf 1810525) (lf 1810525)) (lf 17114833147)) (node (node (lf 8191210140077751713934) (lf 7379472335485979164702) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 140752454991910) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 129757942218856) (lf 15638241445) (lf 15638241445)) (lf 17248821441)) (node (node (lf 10994736873683535806474) (lf 7600878308063751618604) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344237589254090412032012) (lf 738671705165299724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68726792233005) (lf 3440975))) (node (node (node (lf 11476885643) (lf 864783498371137576) (lf 11476885643) (lf 11476885643)) (node (lf 12416639145) (lf 7600923349557583544374) (lf 12416639145) (lf 12416639145)) (node (lf 990909030104334484) (lf 846770199171924010) (lf 990909030104334484) (lf 990909030104334484)) (lf 1675407238955417700)) (node (node (lf 12416458903) (lf 1080971125435793466) (lf 12416458903) (lf 12416458903)) (node (lf 140200686117047) (lf 8265069198701746569292) (lf 140200686117047) (lf 140200686117047)) (node (lf 2072797) (lf 101166478721066) (lf 2072797) (lf 2072797)) (lf 14020088509751603462204)) (node (node (lf 1351717) (lf 7084369466302363254814) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 950363986925699122) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 8781532987974186729532) (lf 16577847527) (lf 16577847527)) (lf 3359007)) (node (node (lf 59926403964941) (lf 9298086849239174463532) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 11945787404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127393965) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 102266795671606) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858300615) (lf 13959299084) (lf 114912858300615) (lf 114912858300615)) (lf 9298226494919463764140)) (node (node (lf 5167751181) (lf 13087637548) (lf 5167751181) (lf 5167751181)) (node (lf 1515689) (lf 7822320307239519846454) (lf 1515689) (lf 1515689)) (node (lf 729111) (lf 12751994942) (lf 729111) (lf 729111)) (lf 16443662549)) (node (node (lf 12416458889) (lf 927848738507571264) (lf 12416458889) (lf 12416458889)) (node (lf 105015911309471) (lf 9298113889528636407886) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 127554758180906) (lf 1843423) (lf 1843423)) (lf 141304224719085)) (node (node (lf 95119098552453) (lf 9371783745845017919518) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 1004417079266902084) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8560172060188781084734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 16040583311) (lf 131953878499386) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 801728704132038670) (lf 62127843434569) (lf 62127843434569)) (lf 16175194319)) (node (node (lf 1006739465) (lf 13087752250) (lf 1006739465) (lf 1006739465)) (node (lf 138001394393259) (lf 8855301948771138011194) (lf 138001394393259) (lf 138001394393259)) (node (lf 1108007568218308758) (lf 1062953976402378814) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16577880247)) (node (node (lf 12550627467) (lf 1135017070347386952) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 1728524) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 127555295051826) (lf 1892581) (lf 1892581)) (lf 14093884494345342271550)) (node (node (lf 15503646887) (lf 105564391079976) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035271) (lf 7231889363602151653384) (lf 128107132035271) (lf 128107132035271)) (lf 15638241449) (lf 3277113))) (node (node (node (lf 882795696851320965) (lf 3408255) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 34638441930803) (lf 138551887888456) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573325) (lf 7010591488410552565774) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792662171728)) (node (node (lf 1243039678052057092) (lf 16912769148) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115557187757) (lf 8265042170506912530496) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810587) (lf 8707628904894762926116) (lf 1810587) (lf 1810587)) (lf 135256306679992)) (node (node (lf 10551960982613777399830) (lf 1144037463741677664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 1826976) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 127556100358206) (lf 7315726437) (lf 7315726437)) (lf 141304359002337)) (node (node (lf 128104447402121) (lf 102266124582956) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214411) (lf 8560136001704948105224) (lf 13893214411) (lf 13893214411)) (lf 16846282987) (lf 3293509))) (node (node (node (lf 11342520455) (lf 900827138461597726) (lf 11342520455) (lf 11342520455)) (node (lf 7010591510958326464662) (lf 139652204838996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745107) (lf 114359142055956) (lf 1745107) (lf 1745107)) (lf 1153054011731804368)) (node (node (lf 1237127) (lf 1080971125167358006) (lf 1237127) (lf 1237127)) (node (lf 69823350956063) (lf 8855446067257749012544) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 8560226089090658467876) (lf 8389369941) (lf 8389369941)) (lf 17114816747)) (node (node (lf 15100813471) (lf 102265185058846) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 14966816828) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 17181802604) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 102815948431499) (lf 7527172396562072010796) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886871749) (lf 17181179916) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639725) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 129754989961386) (lf 113261912113206) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405666967695) (lf 16375513100) (lf 131405666967695) (lf 131405666967695)) (lf 69826572574799)) (node (node (lf 2080497671) (lf 900827139401121836) (lf 2080497671) (lf 2080497671)) (node (lf 33539064487979) (lf 7822347328837284118582) (lf 33539064487979) (lf 33539064487979)) (node (lf 974919) (lf 15839002732) (lf 974919) (lf 974919)) (lf 16443547861)) (node (node (lf 101165808402568) (lf 1008913531800387648) (lf 101165808402568) (lf 101165808402568)) (node (lf 140200551866527) (lf 9371954909019137376334) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 17181261866) (lf 1843297) (lf 1843297)) (lf 139104664527037)) (node (node (lf 8412490009117514285188) (lf 8855301933377975222302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166948361) (lf 855758700151930888) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040680) (lf 1153049060707205182) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 130854635782286) (lf 112163071557696) (lf 130854635782286) (lf 130854635782286)) (node (lf 7583965263) (lf 1044923084010487822) (lf 7583965263) (lf 7583965263)) (lf 140203773452495)) (node (node (lf 1225023080049508360) (lf 13691543628) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7010609527555859234970) (lf 7822320309438543102010) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 140750643003460) (lf 761931) (lf 761931)) (lf 17249001717)) (node (node (lf 12684894357) (lf 1135019269370642508) (lf 12684894357) (lf 12684894357)) (node (lf 106115557171361) (lf 122606285078542) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876131) (lf 114361557975096) (lf 1876131) (lf 1876131)) (lf 141304358985919)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 101164197019656) (lf 114912455598217) (lf 114912455598217)) (lf 15638012073) (lf 3244349))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 123158993305676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353743) (lf 8707800029585975410702) (lf 132506252353743) (lf 132506252353743)) (lf 141303419363565)) (node (node (lf 14295408787) (lf 17046683715) (lf 14295408787) (lf 14295408787)) (node (lf 16980091067) (lf 8265060184905422045248) (lf 16980091067) (lf 16980091067)) (node (lf 1728715) (lf 104464611000356) (lf 1728715) (lf 1728715)) (lf 8523849851)) (node (node (lf 88521357615247) (lf 1144052856904466556) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 116011228725310) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 127556503011396) (lf 7315693637) (lf 7315693637)) (lf 17249067201)) (node (node (lf 828755251310133384) (lf 113261241024556) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893197963) (lf 8560145008904202862600) (lf 13893197963) (lf 13893197963)) (lf 15772246187) (lf 3424585))) (node (node (node (lf 13490266249) (lf 1080971123556745246) (lf 13490266249) (lf 13490266249)) (node (lf 9076653869361651826838) (lf 138554572243056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 11007164452) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 10671546503) (lf 864793393975787578) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 9372081002112122585152) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980386013) (lf 114360350015526) (lf 16980386013) (lf 16980386013)) (lf 9372081034555501134010)) (node (node (lf 303139) (lf 113260301500446) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 14161674320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1153025970157371442) (lf 7449944167) (lf 7449944167)) (lf 3375377)) (node (node (lf 8633913990596238000266) (lf 9298059827641410191404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 855774093314916364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057823917) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 11476983951) (lf 138550679928886) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125265038) (lf 936853181466918924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203907735787)) (node (node (lf 10671480971) (lf 1144021519279570988) (lf 10671480971) (lf 10671480971)) (node (lf 94905178124558541550665754) (lf 8855392018564662329398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728711) (lf 846774597218435122) (lf 1728711) (lf 1728711)) (lf 8523800691)) (node (node (lf 2080595979) (lf 1135014321366990912) (lf 2080595979) (lf 2080595979)) (node (lf 17114325151) (lf 9298239993616737894484) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 1153024870108856362) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445872513900345000124)) (node (node (lf 10846928731713944436742) (lf 9298059819944828796958) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 7010402333927667777544) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145191) (lf 1153049061915164752) (lf 16175145191) (lf 16175145191)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 133603213631667) (lf 131954281152576) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192781) (lf 7010510423617259749390) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762366017742)) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 9371873833230728282170) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 140751448309840) (lf 1007691) (lf 1007691)) (lf 17249001657)) (node (node (lf 103364831690900) (lf 1135020366734786638) (lf 103364831690900) (lf 103364831690900)) (node (lf 869299194305118368) (lf 140752454795278) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 107764756545596) (lf 1892515) (lf 1892515)) (lf 140204310388927)) (node (node (lf 31338833174537) (lf 7084369471799921393704) (lf 31338833174537) (lf 31338833174537)) (node (lf 936859236700815496) (lf 114358336749576) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315742795) (lf 3440961))) (node (node (node (lf 11208351879) (lf 10603487262) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957911) (lf 116562057658446) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353737) (lf 10738630676) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347177)) (node (node (lf 14295408773) (lf 878307492667850806) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 8265069192104676802624) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 17181212708) (lf 1663131) (lf 1663131)) (lf 8523833403)) (node (node (lf 8191210140627843104918) (lf 94568603549726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 14966620196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 130855843250256) (lf 15906709733) (lf 15906709733)) (lf 141304224686273)) (node (node (lf 1044936279962452104) (lf 138550008840236) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132458639373) (lf 9529573388) (lf 51132458639373) (lf 51132458639373)) (lf 68727060930605) (lf 3539277))) (node (node (node (lf 10403045515) (lf 11275624488) (lf 10403045515) (lf 10403045515)) (node (lf 171527639580712) (lf 7822257256844736544822) (lf 171527639580712) (lf 171527639580712)) (node (lf 102762974726248130400632852) (lf 1071947981517602854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 10134659209) (lf 954865386523361338) (lf 10134659209) (lf 10134659209)) (node (lf 140200686117051) (lf 8855392028460266979400) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 8560136018197622521894) (lf 1810645) (lf 1810645)) (lf 14020088513050675347516)) (node (node (lf 1368227) (lf 138549069316126) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 15839420524) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1153025970828460092) (lf 16577798375) (lf 16577798375)) (lf 3178773)) (node (node (lf 59926403964965) (lf 9371864818334892130348) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464516) (lf 846770192460890124) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104127590605) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 16040419471) (lf 112162668904506) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412365) (lf 140753326931980) (lf 53331750412365) (lf 53331750412365)) (lf 132507192058063)) (node (node (lf 113810124955783) (lf 13087719478) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528627387) (lf 9372080996614564446262) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826967) (lf 855787294031331388) (lf 1826967) (lf 1826967)) (lf 2089207)) (node (node (lf 1269899) (lf 1144021520621748288) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 14161084424) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714698912) (lf 8560172049193664806954) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2089087)) (node (node (lf 11342766215) (lf 9372026940224896368670) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485861384) (lf 90169080578056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 128108608430249) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 1089971177395601554) (lf 113263120072776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223433) (lf 114358739402766) (lf 6510223433) (lf 6510223433)) (lf 62129856913489)) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 9371900854828492554298) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827037) (lf 6936723459416915230756) (lf 1827037) (lf 1827037)) (lf 16443580601)) (node (node (lf 120958896783508) (lf 1135023667417153620) (lf 120958896783508) (lf 120958896783508)) (node (lf 1153027620231119008) (lf 122606553661476) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 130854501072956) (lf 1990851) (lf 1990851)) (lf 9445881518900173848766)) (node (node (lf 57728185999397) (lf 9371810772940340330536) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 17180983304) (lf 1663051) (lf 1663051)) (lf 16040960235) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 819744752982736926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505322675) (lf 139651802185806) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080987069898670284) (lf 93468420816916) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 9445818464107210014928)) (node (node (lf 2080563207) (lf 954863187500105782) (lf 2080563207) (lf 2080563207)) (node (lf 35738356244511) (lf 8265096213702441074752) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 8707709969688055742500) (lf 6510321749) (lf 6510321749)) (lf 16980599027)) (node (node (lf 1319071) (lf 7527046288075924013086) (lf 1319071) (lf 1319071)) (node (lf 112713432342661) (lf 14161362986) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 130857453863016) (lf 16443613413) (lf 16443613413)) (lf 9482770506746634698944)) (node (node (lf 90068884532266470469812234) (lf 9371765739143089799212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827885064449117683724) (lf 9932275724) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104396091627) (lf 3457359))) (node (node (node (lf 13624500363) (lf 1135014319756378152) (lf 13624500363) (lf 13624500363)) (node (lf 12416639145) (lf 7822284278442500816950) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364884) (lf 855777398426681386) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1675403390463279188)) (node (node (lf 12416376969) (lf 1135009371618508858) (lf 12416376969) (lf 12416376969)) (node (lf 12953575583) (lf 8855365009061525962828) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 103365502009386) (lf 794719) (lf 794719)) (lf 141304224768245)) (node (node (lf 10773096719422698307588) (lf 9297978755151535980574) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503843527) (lf 140752455090226) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1153029269363392572) (lf 16040911047) (lf 16040911047)) (lf 3408159)) (node (node (lf 33538124849165) (lf 9371873825534146887724) (lf 33538124849165) (lf 33538124849165)) (node (lf 100948774286038799349235726) (lf 12348489740) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298240007368016167116) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 130304812884139) (lf 105565330604086) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858300559) (lf 15570108428) (lf 114912858300559) (lf 114912858300559)) (lf 9298240007367613317292)) (node (node (lf 9887797121270128132100) (lf 819749701120606252) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1531963) (lf 9298059833138968330294) (lf 1531963) (lf 1531963)) (node (lf 680007) (lf 13154648132) (lf 680007) (lf 680007)) (lf 139104664576213)) (node (node (lf 87970997764232) (lf 954868679756480547) (lf 87970997764232) (lf 87970997764232)) (node (lf 140200551866551) (lf 9371900865823608832078) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 129753781469226) (lf 1827023) (lf 1827023)) (lf 141304224719037)) (node (node (lf 125905692598437) (lf 7600923336363444011038) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 140752455237700) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8560226103384309628990) (lf 1908841) (lf 1908841)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3228021) (lf 1409359877) (lf 1409359877)) (node (lf 104465014505614) (lf 138550948364346) (lf 104465014505614) (lf 104465014505614)) (node (lf 5436465225) (lf 828750301896310798) (lf 5436465225) (lf 5436465225)) (lf 140203773485263)) (node (node (lf 5435940877) (lf 12886237248) (lf 5435940877) (lf 5435940877)) (node (lf 105015911276699) (lf 9298023806540972556346) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 1071961175657136190) (lf 6510288981) (lf 6510288981)) (lf 17114783975)) (node (node (lf 10805797013) (lf 1144024269602144328) (lf 10805797013) (lf 10805797013)) (node (lf 175926223011896) (lf 1826828) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 129754318340146) (lf 1925349) (lf 1925349)) (lf 115457101795695841518534718)) (node (node (lf 15503515783) (lf 109962437656616) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 7674611221371986198536) (lf 114912455614601) (lf 114912455614601)) (lf 16175145161) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 31339772796967) (lf 139651399532616) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595533) (lf 7674701296663068655630) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792662138960)) (node (node (lf 1243039678052057092) (lf 16913031292) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953559227) (lf 8855337980866691924032) (lf 12953559227) (lf 12953559227)) (node (lf 1827019) (lf 97867541135396) (lf 1827019) (lf 1827019)) (lf 140753999036600)) (node (node (lf 10551960982613777399822) (lf 1135039058432458864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 122607895838776) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 129755123646526) (lf 7852597349) (lf 7852597349)) (lf 141304359002305)) (node (node (lf 101716168319113) (lf 105564659515436) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 1153024867827154952) (lf 15772262603) (lf 15772262603)) (lf 16040943819) (lf 3342661))) (node (node (node (lf 13490004103) (lf 918841536971112478) (lf 13490004103) (lf 13490004103)) (node (lf 9076653869361651925158) (lf 131956428636256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 127553281785876) (lf 1728707) (lf 1728707)) (lf 1153054011597586640)) (node (node (lf 1499287) (lf 1135007172595253302) (lf 1499287) (lf 1499287)) (node (lf 34638576148511) (lf 9298167925027583557696) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 101166210285606) (lf 8389369933) (lf 8389369933)) (lf 17114816699)) (node (node (lf 1581217) (lf 105563719991326) (lf 1581217) (lf 1581217)) (node (lf 117111747289221) (lf 14161526846) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 17181818990) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 129205167038635) (lf 7600959372857044434988) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 765702099425329164) (lf 130306155323589) (lf 130306155323589)) (lf 130307900154029) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674276) (lf 116560447045686) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297862) (lf 2097164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826438324303)) (node (node (lf 5301854223) (lf 918841537910636588) (lf 5301854223) (lf 5301854223)) (node (lf 67624059232307) (lf 8855364996966898057270) (lf 67624059232307) (lf 67624059232307)) (node (lf 581655) (lf 15973220462) (lf 581655) (lf 581655)) (lf 139104664461525)) (node (node (lf 101165808386184) (lf 1080969474624847936) (lf 101165808386184) (lf 101165808386184)) (node (lf 12819292319) (lf 9298239990318203011150) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1153019372550635562) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104127525053)) (node (node (lf 1026913085091496068) (lf 9298023791147809767454) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 140746615259144) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 1153052359242137662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 130854635749518) (lf 113262583201856) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750395977) (lf 1071944681774759950) (lf 53331750395977) (lf 53331750395977)) (lf 17114718439)) (node (node (lf 149538950201356) (lf 13691805772) (lf 149538950201356) (lf 149538950201356)) (node (lf 9224227824150620029098) (lf 9298059835337991585850) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007709) (lf 1062963872007028816) (lf 1007709) (lf 1007709)) (lf 16577896681)) (node (node (lf 14832378005) (lf 1144026468625399884) (lf 14832378005) (lf 14832378005)) (node (lf 141300197728441) (lf 14161133582) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 127555697705016) (lf 1925351) (lf 1925351)) (lf 141304358953199)) (node (node (lf 31338833174565) (lf 123156577386536) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 103363220307976) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048) (lf 3350935))) (node (node (node (lf 11208302727) (lf 138551552344099) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730988573316399126) (lf 131955086458956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085556937) (lf 8781587005880947834894) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107217)) (node (node (lf 14295408787) (lf 17047249022) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 8855355995265201438784) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 114360215797796) (lf 2056403) (lf 2056403)) (lf 8389615675)) (node (node (lf 105014166282391) (lf 92369580261406) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412161093) (lf 122609506451536) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 17181474884) (lf 7852564549) (lf 7852564549)) (lf 17249050865)) (node (node (lf 1044936279962468516) (lf 116559775957036) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8634004080183119200394) (lf 1153029265873731592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9224444023324234301610) (lf 3342667))) (node (node (node (lf 900812293645844612) (lf 1134996726899245086) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653868811560468630) (lf 139654083887216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 846766900637040676) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 12282224791) (lf 878307492936286266) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 7822347338732888768584) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 127554489745446) (lf 1843421) (lf 1843421)) (lf 2072701)) (node (node (lf 319523) (lf 116558836432926) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 14966980688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 8560136028093227171896) (lf 7047274535) (lf 7047274535)) (lf 3440913)) (node (node (lf 1417261) (lf 9371846803936382615596) (lf 1417261) (lf 1417261)) (node (lf 990906280989769924) (lf 882795691481792524) (lf 990906280989769924) (lf 990906280989769924)) (lf 139104396091597) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 16040419495) (lf 139650191573046) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092016033906830) (lf 1062953972912341004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192090831)) (node (node (lf 113810124955787) (lf 12214255651) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178124558541550600218) (lf 9298113876334496874550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023635) (lf 855781796473192498) (lf 2023635) (lf 2023635)) (lf 8523800679)) (node (node (lf 3959676955) (lf 1144019866924613667) (lf 3959676955) (lf 3959676955)) (node (lf 9371810785588751548574) (lf 9372026969911710318676) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457315920) (lf 8707718980185845383210) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9445872513899808129212)) (node (node (lf 10847144912192706764834) (lf 8265096195010743402526) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754491495030974873608) (lf 81372987424776) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789404841) (lf 1153051260938453072) (lf 132506789404841) (lf 132506789404841)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 133603213598867) (lf 138551351017536) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223437) (lf 103363622961166) (lf 6510223437) (lf 6510223437)) (lf 1974385)) (node (node (lf 3422724115) (lf 14228676692) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 8265096210403906191418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 140753058922600) (lf 614427) (lf 614427)) (lf 16577798329)) (node (node (lf 120957017735316) (lf 1135020368882270286) (lf 120957017735316) (lf 120957017735316)) (node (lf 1153027620231151800) (lf 14161182740) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 114361826410556) (lf 1990891) (lf 1990891)) (lf 9445881521099734106334)) (node (node (lf 57728185999399) (lf 7084387486198430908456) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044945627757707400) (lf 127552476479496) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315742763) (lf 3473729))) (node (node (node (lf 13355835527) (lf 10940039198) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669491) (lf 123159127523406) (lf 135802102669491) (lf 135802102669491)) (node (lf 8855446076609906966728) (lf 90169885884436) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507057856721)) (node (node (lf 14295408773) (lf 900827140072210486) (lf 14295408773) (lf 14295408773)) (node (lf 1135012671898730668) (lf 8855365002464456196160) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2056347) (lf 6936804524210208047140) (lf 2056347) (lf 2056347)) (lf 8255332411)) (node (node (lf 8191210140627843104910) (lf 6715389548831227346974) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 140752454975524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 134154378182736) (lf 16443580645) (lf 16443580645)) (lf 17248952545)) (node (node (lf 10994520700901422022666) (lf 139649520484396) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928551661581) (lf 855761998686830604) (lf 59928551661581) (lf 59928551661581)) (lf 62129722466349) (lf 3359055))) (node (node (node (lf 11476787339) (lf 878301994170105896) (lf 11476787339) (lf 11476787339)) (node (lf 12953526455) (lf 9297996782744185028662) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 11409817642) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415253)) (node (node (lf 12416376981) (lf 954870335869190202) (lf 12416376981) (lf 12416376981)) (node (lf 12953575607) (lf 9298113886230101524552) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 8560226090190170095654) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675216444)) (node (node (lf 1400995) (lf 139648580960286) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 2097363) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 7674728343549600366652) (lf 15638257863) (lf 15638257863)) (lf 3277077)) (node (node (lf 33538124898317) (lf 7822347323339725979692) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472298815684) (lf 855777391849848844) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 139104127590573) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 12819161231) (lf 113262180548666) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 81373390077966) (lf 62127843434573) (lf 62127843434573)) (lf 16175194343)) (node (node (lf 13892706439) (lf 12482723875) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 7379562422871689527354) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023623) (lf 936852087324147772) (lf 2023623) (lf 2023623)) (lf 2023655)) (node (node (lf 1532059) (lf 918844288233209928) (lf 1532059) (lf 1532059)) (node (lf 1441187619047702584) (lf 14966390792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564941984) (lf 8560226092389193351210) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 14093884496544902529118)) (node (node (lf 15503532199) (lf 94569274638376) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614661) (lf 6789140484234552836104) (lf 114912455614661) (lf 114912455614661)) (lf 16175145189) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 1089973376418857106) (lf 116561655005256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7583965257) (lf 129751902421006) (lf 7583965257) (lf 7583965257)) (lf 62129722695761)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 9372026955618059157562) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810643) (lf 93469494558756) (lf 1810643) (lf 1810643)) (lf 17248886969)) (node (node (lf 120958896832660) (lf 1144030864524427348) (lf 120958896832660) (lf 120958896832660)) (node (lf 1153027620096901280) (lf 122606687879206) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1990819) (lf 134153036005436) (lf 1990819) (lf 1990819)) (lf 9408965512754617893054)) (node (node (lf 57727112224777) (lf 8265069178910537269288) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 8560117987306438590472) (lf 5302231115) (lf 5302231115)) (lf 16846266603) (lf 3178821))) (node (node (node (lf 1122313) (lf 878301993499017246) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 123159530176596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898670280) (lf 103364025614356) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1153054011731837160)) (node (node (lf 3691241495) (lf 954870335600754742) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956091) (lf 8855392024062220468288) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 1153024869706203172) (lf 6510321741) (lf 6510321741)) (lf 16980599019)) (node (node (lf 12953329823) (lf 9297933719155262193694) (lf 12953329823) (lf 12953329823)) (node (lf 125908377215173) (lf 14966669354) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 134155988795496) (lf 15906676933) (lf 15906676933)) (lf 3162371)) (node (node (lf 12550774955) (lf 7600896322462261133356) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 882786895388639244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057873101) (lf 3490127))) (node (node (node (lf 909820593553129611) (lf 11543085091) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1515703) (lf 8855301946572114755638) (lf 1515703) (lf 1515703)) (node (lf 729171) (lf 11946688562) (lf 729171) (lf 729171)) (lf 13724936101522781798484)) (node (node (lf 10805747849) (lf 1135014320964337722) (lf 10805747849) (lf 10805747849)) (node (lf 17114341567) (lf 8855446073854818779212) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 104465013653546) (lf 778319) (lf 778319)) (lf 141304224768237)) (node (node (lf 88255274378863047984037892) (lf 9371765731446508404766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 140752455139384) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 8560226102284798001212) (lf 16040911015) (lf 16040911015)) (lf 3440927)) (node (node (lf 59927477723173) (lf 9371900847131911159852) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465358) (lf 12616957964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298240007368016167084) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 109963377180726) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967751) (lf 15838576652) (lf 131405666967751) (lf 131405666967751)) (lf 1957999)) (node (node (lf 1171471) (lf 878301994438541356) (lf 1171471) (lf 1171471)) (node (lf 34638710399027) (lf 8265060179407863906358) (lf 34638710399027) (lf 34638710399027)) (node (lf 679959) (lf 13959954512) (lf 679959) (lf 679959)) (lf 16980549861)) (node (node (lf 101165808402580) (lf 954868685058244672) (lf 101165808402580) (lf 101165808402580)) (node (lf 12819325087) (lf 8855446074954330406990) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 130853293113386) (lf 2089183) (lf 2089183)) (lf 141304224653533)) (node (node (lf 774711505958748292) (lf 7822284265248361283614) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874309) (lf 140752455336016) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227497) (lf 8781587032269226901566) (lf 62129454227497) (lf 62129454227497)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 130854635782310) (lf 139650460008506) (lf 130854635782310) (lf 130854635782310)) (node (lf 62128917192783) (lf 882793497424855054) (lf 62128917192783) (lf 62128917192783)) (lf 17114718443)) (node (node (lf 5435940873) (lf 13087801408) (lf 5435940873) (lf 5435940873)) (node (lf 105015911211163) (lf 9371810782835944980538) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 140750240350270) (lf 5973385289) (lf 5973385289)) (lf 17114783927)) (node (node (lf 12684894363) (lf 927853686511222860) (lf 12684894363) (lf 12684894363)) (node (lf 106115691421857) (lf 17181597708) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990885) (lf 103366441533496) (lf 1990885) (lf 1990885)) (lf 141304358985975)) (node (node (lf 127005875298439) (lf 112161460944936) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 8560054936911655288840) (lf 128106595147913) (lf 128106595147913)) (lf 16175145129) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796951) (lf 113263388508236) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085573321) (lf 7674728318260832927758) (lf 123709085573321) (lf 123709085573321)) (lf 1657386792527921232)) (node (node (lf 151738241949700) (lf 17046683683) (lf 151738241949700) (lf 151738241949700)) (node (lf 12685107373) (lf 9298059838636526469184) (lf 12685107373) (lf 12685107373)) (node (lf 2056415) (lf 101166076067876) (lf 2056415) (lf 2056415)) (lf 140753864818872)) (node (node (lf 10551960982613777367054) (lf 1135039060579942512) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 116011094507580) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 17181425726) (lf 7047258181) (lf 7047258181)) (lf 17249067249)) (node (node (lf 128105521160357) (lf 109962706092076) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 7231979435594699227144) (lf 13758980235) (lf 13758980235)) (lf 16040943787) (lf 3375433))) (node (node (node (lf 11342520453) (lf 954870333990141982) (lf 11342520453) (lf 11342520453)) (node (lf 9076653869361651925142) (lf 138553498501216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 17181081620) (lf 1990867) (lf 1990867)) (lf 7852679219)) (node (node (lf 10671546515) (lf 1135014320695902262) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705591) (lf 9298239982621621616704) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 103365233573926) (lf 15101305045) (lf 15101305045)) (lf 16846315707)) (node (node (lf 1843361) (lf 109961766567966) (lf 1843361) (lf 1843361)) (node (lf 8412670172896167502018) (lf 14966833214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 17181868148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)) (node (node (lf 12550758539) (lf 7822320301741961707564) (lf 12550758539) (lf 12550758539)) (node (lf 130306960662733) (lf 11006148620) (lf 130306960662733) (lf 130306960662733)) (lf 139104396091621) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 129754989961380) (lf 123157516910646) (lf 129754989961380) (lf 129754989961380)) (node (lf 8191291231262545068174) (lf 855787287454646284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826438291535)) (node (node (lf 43432789794827) (lf 1080971124496269356) (lf 43432789794827) (lf 43432789794827)) (node (lf 67624059232299) (lf 9298086854736732602422) (lf 67624059232299) (lf 67624059232299)) (node (lf 974871) (lf 16375873652) (lf 974871) (lf 974871)) (lf 1135041812513980628)) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 9372081009808703979598) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 7010609518202224869418) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445872513900345131228)) (node (node (lf 1026915284114751620) (lf 9371810767442782191646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 720654014831771656) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960348811304) (lf 8707800059272789360708) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 140748226936846) (lf 62127843418185) (lf 62127843418185)) (lf 16040911055)) (node (node (lf 149538950201352) (lf 13825761358) (lf 149538950201352) (lf 149538950201352)) (node (lf 9224227824150620029082) (lf 9371846811632964010042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761883) (lf 1071971071261786192) (lf 761883) (lf 761883)) (lf 16577896633)) (node (node (lf 14832607393) (lf 954876381639639118) (lf 14832607393) (lf 14832607393)) (node (lf 141300197728417) (lf 1004417075643023374) (lf 141300197728417) (lf 141300197728417)) (node (lf 1990887) (lf 129754720993336) (lf 1990887) (lf 1990887)) (lf 141304358887615)) (node (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 104462731952136) (lf 128107132035209) (lf 128107132035209)) (lf 1925227) (lf 3375425))) (node (node (node (lf 13355786375) (lf 878294296917508126) (lf 13355786375) (lf 13355786375)) (node (lf 105015777091763) (lf 138552156323916) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579145) (lf 1153035863346249742) (lf 132505178579145) (lf 132505178579145)) (lf 132507192074449)) (node (node (lf 1220741) (lf 878304194132918326) (lf 1220741) (lf 1220741)) (node (lf 139101174472877) (lf 9298077853035035983936) (lf 139101174472877) (lf 139101174472877)) (node (lf 1728667) (lf 127554355527716) (lf 1728667) (lf 1728667)) (lf 8523833459)) (node (node (lf 105014166282383) (lf 7084306415907579953182) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412128261) (lf 127558315409512) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 127557308317776) (lf 7852564517) (lf 7852564517)) (lf 17249050849)) (node (node (lf 1044928033423917192) (lf 123156845821996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 1153035862943596552) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 3391821))) (node (node (node (lf 2885787659) (lf 1135014319085289502) (lf 2885787659) (lf 2885787659)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 140748495519780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699)) (node (node (lf 12282159239) (lf 900827140340645946) (lf 12282159239) (lf 12282159239)) (node (lf 12953575611) (lf 9298086864632337252424) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 17181229094) (lf 14832804045) (lf 14832804045)) (lf 68727329366077)) (node (node (lf 352291) (lf 123155906297886) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 15570985064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 8560226100085774745656) (lf 7449927719) (lf 7449927719)) (lf 3457297)) (node (node (lf 33538124898341) (lf 7600977387255553949740) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027697860) (lf 1062939679260966924) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 139104396091565) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 12819193999) (lf 105565599039546) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 936856480001851404) (lf 1712209) (lf 1712209)) (lf 16175194347)) (node (node (lf 13892706443) (lf 12215148598) (lf 13892706443) (lf 13892706443)) (node (lf 105016045559987) (lf 9371900852629469298742) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728663) (lf 846777895753318456) (lf 1728663) (lf 1728663)) (lf 8523800631)) (node (node (lf 1302683) (lf 1144019869408149568) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 9372081013107238862932) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 1153025969620500522) (lf 141302345375905) (lf 141302345375905)) (lf 9335178535360133824700)) (node (node (lf 10847144904496058220550) (lf 9298113863140357341214) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527523827993837576) (lf 10738532360) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257865) (lf 1153052360450097232) (lf 15638257865) (lf 15638257865)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 837769598262853778) (lf 139650862661696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965261) (lf 104463134605326) (lf 7583965261) (lf 7583965261)) (lf 62129856946281)) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 8855392020763685584954) (lf 1548349) (lf 1548349)) (node (lf 1007643) (lf 140753327358060) (lf 1007643) (lf 1007643)) (lf 17248985321)) (node (node (lf 990895282853200020) (lf 1080980471888609364) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9445602264933595545760) (lf 14966489108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925315) (lf 127555966140476) (lf 1925315) (lf 1925315)) (lf 9445881521099733975230)) (node (node (lf 57727112241161) (lf 9371783751342576058408) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747592) (lf 129751499767816) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7449960491) (lf 3506497))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 131955220676686) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322191048) (lf 7231862348601457147924) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419347153)) (node (node (lf 1237015) (lf 918841538581725238) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9298086860234290741312) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 7010609514903689986084) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8255266875)) (node (node (lf 8191210140627843072142) (lf 6862963501421172195358) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 14966636582) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 17181573200) (lf 15638241477) (lf 15638241477)) (lf 17248952513)) (node (node (lf 10994736881380184383522) (lf 7527091331768779194412) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114947140) (lf 1062927584632881164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68726792429645) (lf 3408207))) (node (node (node (lf 13624270987) (lf 878304193193394216) (lf 13624270987) (lf 13624270987)) (node (lf 12953526455) (lf 9371783759039157452854) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364932) (lf 801734202898137130) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727329300565)) (node (node (lf 10805764233) (lf 1008913531397734458) (lf 10805764233) (lf 10805764233)) (node (lf 106115691372703) (lf 9298239987019668127816) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 97867943788586) (lf 1810637) (lf 1810637)) (lf 14020088513050138345532)) (node (node (lf 1466531) (lf 6863008537417445982238) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 2097375) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 8560172059089269456956) (lf 15638257831) (lf 15638257831)) (lf 3293461)) (node (node (lf 59927477723179) (lf 8855364991469339918380) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 1062942977795899404) (lf 1695823) (lf 1695823)) (lf 130307497500845) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 16040583335) (lf 116560715481146) (lf 16040583335) (lf 16040583335)) (node (lf 5436465229) (lf 747685508603494414) (lf 5436465229) (lf 5436465229)) (lf 140203907735759)) (node (node (lf 13892837519) (lf 12483584058) (lf 13892837519) (lf 13892837519)) (node (lf 138001394393267) (lf 7600923351756606799930) (lf 138001394393267) (lf 138001394393267)) (node (lf 1630359) (lf 140750106132540) (lf 1630359) (lf 1630359)) (lf 2023607)) (node (node (lf 12550660251) (lf 927851487487967304) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047702584) (lf 140751649439752) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 103366038880306) (lf 843877) (lf 843877)) (lf 14093884496544902398014)) (node (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 91268592222216) (lf 128106595147973) (lf 128106595147973)) (lf 132506789388457) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 123158724870216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7584096337) (lf 134149948997646) (lf 7584096337) (lf 7584096337)) (lf 13577312605488510992464)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 68723839311917) (lf 7600959383852160712768) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810635) (lf 6936741473815424745508) (lf 1810635) (lf 1810635)) (lf 140753999134952)) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 122606956314666) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 17181409340) (lf 1597603) (lf 1597603)) (lf 17249067261)) (node (node (lf 57728185999369) (lf 9371954888128416448552) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302214667) (lf 7231970428395444469768) (lf 5302214667) (lf 5302214667)) (lf 15906726091) (lf 3195205))) (node (node (node (lf 2751537157) (lf 878304192522305566) (lf 2751537157) (lf 2751537157)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080987069898653896) (lf 104463537258516) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1085498367919587536)) (node (node (lf 1237139) (lf 1008913531129298998) (lf 1237139) (lf 1237139)) (node (lf 35738356211743) (lf 9298113881832055013440) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 8707718976887310499876) (lf 8389402717) (lf 8389402717)) (lf 16980598971)) (node (node (lf 15100813471) (lf 9371720695450234617886) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 14966784056) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 17181769832) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 11611234443) (lf 8855274919476792344620) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 1310732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873069) (lf 3539279))) (node (node (node (lf 5167489035) (lf 11544059948) (lf 5167489035) (lf 5167489035)) (node (lf 12953526441) (lf 9298023804341949300790) (lf 12953526441) (lf 12953526441)) (node (lf 729159) (lf 12349341752) (lf 729159) (lf 729159)) (lf 1675407238955302996)) (node (node (lf 12416458901) (lf 1144021520219095098) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117023) (lf 9371954907919625748556) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 107763548586026) (lf 1040479) (lf 1040479)) (lf 141304224768189)) (node (node (lf 10773348921001831055364) (lf 7084387480700872769566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503777927) (lf 950367286265937982) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 1153049060572987452) (lf 16577781927) (lf 16577781927)) (lf 3473695)) (node (node (lf 59926403915789) (lf 9298239971626505338924) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 12751192076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8855504637150434525356) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p28503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c26b4eaf874a128a132c4fb09be1b2c757426384c612841324db39b66050a75fc0d11c4d3ac628387451d610c0e28483029d7b0aec18f4ca38ba2328a0cac305032938660a18e1906453aee41583209d73372c09a47a7906e1e9a3cdc8410f353ade3138eb48fd321043f484909d6b1a8435285408ef30b7c3bc8e86849708bc1254de988c637a2725c4b71ca11de63bc82bb1c951ee63dd87b89d67211c3edc81d0fb53ac636c87369ceb14041758e749d5f1c7c72d85109d5337447544ead85da0b1419942f7822e0bda286c4a908721432755c46709ad3aa618082af056208cc3f14ea78db61c4a752c69f0d813a8e3658e5088a313a422885189d3316742a085db0dba1c3a178c50905e139d63658e991b3d36ae254843b0a1d0bc61788daa88f713c423d47fd8f5e1edc42087ff0ef21ff473a81428f071eec3c14ea18d3e3a7e18082668f3b20b43ce4e9d8d3a1a642a04e8d89da3a3274dc31f0da604543d78e31908238c274cc2ad1ca13a5e27c86df05961c4a70dce1b028520d641b88350ded39363d787b710821ffc3bc87fd028612bc2884e019c9a3952415ce01107d209641588249b4f142407083071b4d3a56284878d860e1e32749c61f08190bfe28382ff1b4139ae73587789d231b8c37085409cc3119c37086708f031e0473083208617141c372830b0e793a3e23184ef08f53a36231847a9d1713dc09d4e8986ae11da743c0dd1c713a163d783209d07154c2fe4e8188c611da73fc7ff0ff939f605d82369cf7141c18986210e7539e637286d905a939de27587129c5316747144e7589061442739c30f0f4539c6341868b1cdf189c31685409cdb188439a46138e8e1a6c28386810d0e1b6430946198d9a0aec37a46138e6a184c30c85409cd313fc7344e6b90821fd2718c4ff1c610bde28482f701da054a734c5110fea2104718c779107e38c2723c4ff1c8d399e0b384ed026d399618f8e638ffa39863ff87b69c3b140c0b38e1c9cbf169436241698a0605a272ec6cb1b46394472dc7f51cb3210441f4e5789ea17b438a4e5589fe1a5c170871e9ca71fd46d14e5189fe1a5c175871e8fc707a42a04303860603b46d5416982d21f8a727c4af0de9393641f8e4b90821ebc18f4e4985c61404723c4df0f4238d441a8481106e1fdc2884e458d2e0b8471a4e43819e03240104e418a06387271fc375076d38f66e386f49c7720dc41a4e398a020b6c08a81428fc713b43ac851c8f930e6c3f188370f9138de23084a508e637246d14e3589fe1b2c3d0871f1c6720d441b88429c63050c247871e9c5f0c2439b4e2d8dca1a6c283874b05e61cda715c0e1020d371e6e388349c531a6c28385930a821b8c30987349c4f03940834e25811a02ba711c4630d1617142a04e218d021a1c2a04e1f8ffe1e0270ec4eb0e9e147270dc31f1c331de4700c8410f5d1e8e07286a704cd1e8636586f48f1b03846d546058a0618120bec03502f9160627984788aff13bc1ab84788a3f16042bf84a2832b1b943538736832705cc2c08e0080f301e426b417f8d361b0a000c16b0f421e8c41788130f1a1e240ca81930a3e00040bf480982ee202270bc051094538563ba88130f11384e2d586c29c2313cc09c47c382ee19bc11d47ab8fe61f0a3c3c7650f0906060b5818085831e1c41587ab0581383e2b6858c9c1b15cc2a04e0b868211b41a94e0982ee004411d4e0785b60b644b04e058aaa16b26ebcdd70b59380e0b585490301380602c81a89b9f00fc6e74dff8b7617f2090c123024200826cec64b0bf91d763ae80029053157c2fe47638682153423683548e3305c46ce43e987d20f8c26b467d89a20fc2062c67d018a1d8c414418d82e215640c647118e22130438c4dfd8abe37ee0b8818c9bf30154251436f868a0dba6fbc059094537d63e088279026209a3afc7c10ebe209c33d4df38ac606260b881888ed305c43b448098176379a3b2c82f0f1916d60b880410aca06320ebc1d70b6a1e6429087651011075e2da81d69be317ec6f7c5bd0b7e135a3cac13109ad069e2a08021034e150401086a901de09aa3c7c78f10621e520c7c171031d1dde1a280410aca0db23b1c7630eed37b60b8855903111e4e417879287eb17042ff43ef87ea12fc1f74deb9b9604ea6f4c4f308f5379e335823c830f05c40c34de582e201042b2818a9bc7172c03d81ea8ed3158c335823d0012063a042c76901091816273851a8c03180429286049bc321043bc4ddf82ee046408e823c9bbb118c2514ddb8a061d5428e4dd9822e05426dfc5051b7d375e1cf84a29bab17143194dd38566374637486e70a81373e1a284750ac20dba6e6c1710aca063a2e2c5c50b86135a6e5c119023600826e4c7f70b2320dc3f1458f8b22147c2c74dc7906e1fda3eec50709461c9c26b47678ece1f72244c48f09121c7a6e2c50506ea0f0c220840e9b8707741154dc18dbe077416482b09b7f0dd42094dbd8dca1ce26ddc6df0e2d36e61e183ea9b6f1b94337823c9b6b09f40854db38e3e0ab63c087ff10910a86150807903d50aae15684d5055536c62b585b70c2136be2f085f30a8136b62f185f50a8136ae08f81529b5301ac1da4da782b636826d2c2df1b3d368e27d84a509b614426d0c11702a5367e06e814287b3137421a83d89b3b00f40c74d9b817608ea6ccc16b02f9) (ReplayFast.packedGroup 6 0x19c27d0c49f02113e7e34b8f308b47168c2a04d8f8ba20d346c74f9d878610527cdc28302113e662b2836e9f2f12840854f958fb61fea7c9c0e102153e4624683fa9f1f106c7734f8d85ca045478c4f8b81c63c5a7c4c60b1f0f0ffc1fe848d1f0b12d40a04f8386ea116a7a3cf470211189e31686271c413e0624e84148f930d3427087c908e1026e04d8dd89eff13b409c4f5588923d527bec4531e4d3dee08b8f7981da0c340a947d986e602343ec87cb07313dde3e583929e8f127c25083b51e8e1b0a7bac4d107e5067e0cf86a90b053da608e82cb0dbe3da2792c1151e493dce04688069ee30c4c7b7c6e50e6d3db61fe8f6b8fb61dfa7b4c7150e26135c2ad85bf0bfd3d9e01d83ee9ecb0f142a04f6389661c727b0c4b70e3d392e6f08e591b3f392c6cf4f5f879218542064f5d823e05623ecc77d0fb2201a71bce3709ad3d6e1758f431ca13d662e786429eaf0d2c1f74f5586ea103a76aced51dea1c4a7a3c6731e8d3d4e1e383ec9ea30dcc1fd4f4f8b161fac4054f4d80760da27a5c55b0d853d262ad85fc9e8f0d2c2374f45878a135a40ec0ef10393d0e4248e1f028d3d063aa85189e7f1d3c28c4f3d8c4610426e4cdc908dd1c0638084d69e77396c2884f3988e23cde2c887f70a211f963e887e49e6b11c42c887f70a1d1d9e3b3881e9d7313b475c4f3381ce0082798c6cb0e3d3cbe2e8864299530d346544f2d8b0a1b0a795c56106d53ca61e1840c9e4f13b428d4f258da60b946d94f23877a0fea790c4b507f53c7e08e82cb026d000e00187ee9e3b06641164f1b833209aa786c19903a13c0e3ae87729b9b01046e64ee7877a0fe2726c3e109ad38de1e380209c531a7c3614e2386ea0ec26d5c6730de1210601b803b08f120de0778831809e128a417c3631d0120b62738518903b03a401048138dda3c0a407c0e51dcd20363418e22900f13f4786435d88c60d720ebc16f03ad13ee27d8e4c8ffb13ec3fe48058e8e38a23f6c4db1c6d1f9e22487e68a2b13ec6d5417d8aa205f20a2c5010289065e27d851482db05b40cb41d982de07620eac16f03a9076e0b781da86a30d041a8435386820d4a1aac34106a90fee27e83fa88e71184239446f88c211ba289c4fb0a251c7e27f871e829314040a441418a0205020a3c501028d1c8627f87208e3b13fc38e472589fe1c92200c4fd08010ffe27e83fe87f313f41fc43fd89fa0ff20bdc16b02f51fae41887ec8f7f20c43df47d1903a1f423b7c81d0edd1f3641687cc8f9f20dc3f547ad906e1f3a25cc84109711e9642087a487831eb41e048038f5a20323e2c7ad0f891dd640987748a4320bc290475d905e1d723f8c82f101d148640185208fdf201c29047ed900a148225cc7ef09711fae3f884b889231fb424847cd8fd612421e0c7cd07813b1636981151d89143627d850c9e3303740a1c5010285143e27d850e9da3045c0ad80e102a51c8e27f87229b4b14046d24e2784fa389a73ec1771cf9160623185808ec700cc3b14dd98a1237626f3c1771bcd36f62838dbc9b6f05dc6db4367868a0d9a1b6c34506d919c62338670854305d415040bd88d202f20c5c171031506a60b981a88a3b140c28e451b8a06146a28cc5030a3111e62318478879b0d241e64369868a0da21b5c34506d5103e282840e87030d1c1c041eb82ea07aa208c50508211036282840c8827141420944158a0a105239ec5070e791cd628387348e73141c39c423d82ee08f211fc177047d08ee0bb823a846f05dc11b423982ee08e26cdc1771b3536d60728db482af14240ab4da18a1236820a8c50902a1054e284815282ab14240aa47378a0e1cda39dc5070e750bde0ae82f69cc31b6476846a18d4239826f1c1751bc53c5e0108e4301be041278ac03b07d93a6636086c71daa1a6474c4f13817e04d20acc50902b13c461bb84a29e1f13dc09a4d95886617446ca4f0d828212d41fd4f0b87860fc2784c5a50d7d3c1e2ed8eb49e0b14141ba84a29e071c6c365875b0dea169433986c29c5f141c34d8e2e9e030e9c2514eff8a0613a4226851a8f771eec41d44518a06114277ec69b0e8e3be277dc0e502113be62838e2f8dca38ba288c4fb0a21190635f870f0b0a173c3204ef790560c8a77ac6dd0db61502779c4c31de3135438b47b38f661f2e41687ca9ddf179c2ed85409ddb1d0436c8e6c907f210427f883f0e3d39b62838e6c9dd709bc3604ee98e9a1b64283869b1cd93b9e34f8c8716823abc6da4ee58da613fc17386970e3d39a67348e89890612046d944778d3e09f4362447188c211c21aec4771d120d742ff4ee380c202c270cc5011c311db63e5882d0ed93b6e362857509451fce34d86c08ec30d341c841958a0e1cfc0ca400380061fcc3b04e938dbe0c2476d4d9f8a020bac6cf47ff8a0e06523f3c3751d251eee3ff87e68ee31eec3b847d590821f52770c5710c651e3628181630f193b7e35f8e611c513b6e2838eda88f7118c23d4e8988c63a222bfc4630afd3b7640087b906493b6e3a086210e71206e40e881a9db312843604ed789ea17b43874ed58d3a164c35f4ed3835e2eaa768c5070e7e1a6c39b447b8d1211ea674cbaf19d206bc6654ecf8f5e0c8a766c60b0c89395e3a68e569d9713d438a4ec9889236fa70dc5011c353b1e71d87b09d8b0ba46d9c4ff1b653b0e10a82629d83)) (q (ReplayFast.packedGroup 6 0x13242639044834b07840ef81a521ba06a2879c2250afa18ca5afc3bd0d9642ba58ecb5f16a606e458e41a58a6206940104b7196a62c740de8b70a1e301340248228a1df141c28488ed12360ba443050d5811a2caa4c7d0d5131d43b61748a7096af2d7c5a981ad16ad43ae2bb90e9809a06a2873cb57163a06bc5a950e5806e01b283ec4c7097641f2792c6971e4911561c18454a1c72d8c18c8b5ea1c3137c7fd497785c60b8416e8976a1bf12a484c50dd802a150286dc1df00f9436626d8ffaa1af0ba44dd497f85d60b9c4bf456f808e15ba86ac2e5154d434e0268020936f0b8c4db456f8ade05b2868c635217d433e2f28540a19b1fd4809c4a5202539ae73581468f23200c3c850cb809202823cec02d02f5093606e82eb0f3a0932864c1bd175536660138d98a18f157c1018cbf0ea6180a862c1650265430e1b9842107f543061659094a17f16ec2fd50bd89e21a2474050bb8c360dec20650b989de0f0c22285e906c60faa85bc3ad0aae00ec1b64f7d82ce3df2055c41f01551f9625387e4a16b154c2ad86bea16712a4210850e817302e40398020a16312a40cb50af884e182c856871d0902122c2878f9507f142b642388490fb639fc1fc847f0a1d42ae06884f3026934462548439107d336e5fe8cc903fe34e2661c03b0aae0eb41b54cbf8b82157c10185fe9823034423c4bf790361fea5cfc55d0ac21c420dbc1b7037a06c45cf4bf397e634fa0dbc1b717352fce66981fb1819199630f84570cc917ce27a85f30e292fa65fb8c1117e607cc5f44c1183f232fa5fbcc1119b607c46884bef97de07d40fd8cc297df2fdc0f78beea153004c00a8eb4a14f00c401a802d17b9345e1458d16a06b1dc44004d25894a40d265fc1ff197d06de0db8cb8998b33dc69281f3198942962af8188a1470ff439cc4ab0a1d1a9639c873b0d4a3a4281fc5a9207d428626e850ea13f1374219850ea13b00f40208478a13713cc74050999d62144284bc4df09ba293a836d06d1fd3174c7f4506d949e17544e95053a0a61fda3bec4f320d912c63bf87db0efa140404683730f9a12c41fd5095823a04e2849c4b307f142466d68714a11f130426182b0a11b06742c1508b8796008209ec4f301aa04f2844ceb50e7504ce09984c30279421e36686f49d6f1cdc75b8738a10b149c11c500f823e055279bd00f1e31368634b82648f8b136c79b43518f8a0d42073c0e71b41420e27a85f90e294206205845aa0ff0ef41fe507d8bde1c5283dc1dd055541e636f82aea0ef134439c4f338c161c8a075c0eb1e650ce61778338a0eb0bec0ab50738ba21b3437b5071813e0552837c2fd0e7541b608e82c5026d1f96270834d0fc941ae371873ca0d3176437b505fa0d2417c50a5069a0ce289c1728974a0cf0b9c1758962a0bf417c5015065a0ca419c67d81fb17e1419e0f781f117f941966648be703ea32f2684cd3d181607d46845063807a41862b1818ea0bf0ba44b0505d88ae198a82dc03f06dd4166256851087470e8c25145738aea15cc2515055a0aa103a82bc4db08e51f2621787c8a0ab088c20650538f5a0f72828c697107f20fc287504d952a41344cb504f92e6284c1758a6ea09b0bac58b504b869a11c26cdc7bb0f4119b63368d9aa09319ac6cd5047895e12b46d9504583ba0ac2821c1dd056507960f28540a0830adc09b503f86ea11241db503d887e144a81dc06b04f23f2a7f9c11d1fe540e61af80d50b0140de2f68db8a02f09dc34f9016907f20fc3fa50359cd6404a819c4f50bda0faa818c5a5076140be119868ea05b09dc752502b9c761bd2814c07500411e663cc81d8905317044144661888a19827fbcda31d63392c3fa4dbd888a10423a2cd9b02750bce7fb82d109f21d1436c87150ab6141c08e82f31b7a0ac475885bb02ea125475a90278692135a812c6210e75408e3108dbca0430184057501f86960fb280ec75704ee406280dc8010ee202ba80cc2c52029405e3ab8e5ea02b0bbc19a501389b6143a808c61f0819403e7358da2a01b047409d500b8b0a1912804c4c109aa04ea803c5711d2140162508158a0071cdc39d87f320031b1437186e10ae215542a04fff9d221cd27fecda305ca1e7e08a87f51bc23c623cec79f0f3a387c4228d9e9ff7045417486d31cd13fe60cc81cc9fef1d1436c84f905a21c4a3f9c74b0fe51fbe10a826a8f571fbc3d583509feb001c7f84ff38dca0aba7f8c4f71bd502163ae80849f0b02347c283fc9fdf07a415840ab811a02aa7f6c4f709ad3fae1e284f707d93fa62e889c88f8b1f143c54fe79a9a11b46334fe58b4e1b1a7f1c62b0c4a15027f0c55d06d53f7e1c084a29e4b03747924fdd811a3d423f2c46f0fca0f7a7edc6cd09713f661a583f29f233e440a04fd78e921fca7eac3c707e53f4e73f85109fa31dc441e4fcf8dca1cf27e6c0bf02113f2e072810a9f930dd42064fc780c6038c0824fc589660f727e1ce7f0a253f0603180e31f353c1e2f38f069f7f12840834fbd89a60fc27ddc08d02893ee61b98ee69f6f169c14186c49f6b136c252842d069a3cd279bcf3708e53ece1b6855d07e13a663a68e989f63024c04c80209f5f021c79ec44507863cf27b9c3731ee53eb67ba87169b7311146dc4fab860a1cf27d4c7470d361b127d3c73f0db23e9634d87349e3f13e478f4fa38466) (ReplayFast.packedGroup 6 0x34409d4c41981a2eec0518c409e3b0c0478e503f80d640fa788c6a91e21172e04683bd0b95486623386a30945485e4208108a42b0b1c09d52138d4e0c147e7520f89f2483a908c30122d9483e08e82cb0275483615b831ca0d3139415f9068a4170b2c6dd45cb828e3dac90143cd8b960f32904cdd109ad481e045875c890b02341de84e50a02045416d86cd028a12143bd84870f9d48163038fcea407107c1fd4fdd88620ef47ee425384a6128a811c3092045480615f89d4a31f0afc8c751ff8ed602ba8feceb51df147ee353830f0e794096353830f204947e63b780aea31710dc04185d507b9121628083bd011a107c8c58141090a47de3e7877aa3eb1ca426b51f38d4e0c3c39d51f1857a285a8f7c6cb0d9a2a9a70dc0dd1c35454e1de9152906b1ec425b88349e0f1b643a08f071dd947b6269813aa3d7046c26b51cb903a472a8f4c4cb0829479e28f81a8a377148c8dd51278a7614dc1a4912687970d241e58e42906f046c26780e522ba459c41b8e428ca31054328840ea3cb039413551e1a3c203240cc91e384d6098c351823ca3c303947df8f1a9f3301047cc51df810602b28eec11d225d476e01e91aca3b3149429386eaa3af02ec11e51d586fa128a8e9c11b03d547461d5884106d5473e2ea91cd8106301a8e5c3791bb947266f184d6a38f17040f551c582e205d410443df85a20b3430043db87b612ac1ef51aba35628828a0d1411071470e13f8332a383047437282b0a37f15742df85faa37b17042fd51bb8a5a17ea8dcc19b039d46de04683fa81d3098c13580e9047946d60d0826aa3671a9c39d51b18a4e14d42fd4fdb8a023f6a8d7c41b214146b62af818ea3570ba453451a98ac637ea8d3c37d0829469627984d6a34714141ba8ddca3430774113519f813a00828cec087229311248a445df8bbe1502332c6650cb9466e17e9024a333112432f519785ea0cca783cf070e2945462ec808307b9238e224915091c3238447180209f070ed47c183b8a32b157482d5193809a01b26e4c42d069a3724287519189a21046208841506ea117a835d0bf20d617ea8c7c5d90de529de21a90a093070474163813892fb0b7c16d8a7692ef25dc4be89829d8f3b1c190518d8fd620428c5c3bd011a05047b583faa31346046b15187a2ea31fa8c2cec70649410e169811d0dbe410a8c1c11505b638628c0cc8b0a2e35427e2c4ad1f8945fe06680d5004145f608e83011b8145ee2e886f2a2f3320469f85171a6945de15d82b913a545d669585171a6145ce1ea8d48a2e3257c04689faa2df0c24372916d823a0b1c822516b823604e28b4c1eb0a4a063a8b3c34708ca128a795cc111e56452a8acc1a122b14596605846d17b502f606f80bca2c7038c02d51618982135409a515fa14a06242b1870e80fb046c1e5807ca2bb05dc0b98268a2b71254233823d04d11bfe27c84d50dfe04e269ecd331a7a11b462e515986f2016a8abc2e305ba258a4bec2db12f945562ab836ea2a7118427087cea2a3188c7e4514f8c161c8c759907e9fb704547ed485d861e1a9c07282791e35216e42d885d004121b6436886f0041453607180650209452e0688de8a01f0c1c80751498c4636fa8a3c4470a35412e270904aa28b14cc0b981750a7218cc113497d85b20b744be507389ca41ca3e4c4a70f913d6e06e8f5a92ff0b844bf50c983764322863c5c1218d0f061a183c0a277141c89d44758ac211d28a1c6cb1ca9430627c90c09ea713dc7a947e78a0e1f9a0bec16b02f93cd625284db1e690bc607082f0a1ff059c87f4f3f89d63cfa849c60b21261c8288ec6cb05c639a23d4c2930f521e9c70f88432239422e3c081448827104c208837d211504de08b815b026d450640d864685e30584178513f88420dcc1fc44b99bc214043668e39022a121c25c4e2b82b638aa89ec3bd218544ee232834722731a6c25150af8da642ba89bc2bb20e544d6641831918fd247e235891ea2671d5c19e513189ee04e2897c4f9027144b689685d10bb2223a896c9290ba62232608c4f3182144ae2738e80a2530a0434d874b0d891eee3dd86f2a24f1bac26b47f385021fca892c6d30d9623f2891c34506920fca890c505222920fe26d883ea23f0d141a383b4a23b045488dc2e922331c7c6d4c48f028505e60bc8be903fa2fba153c2a709ad1f9621887e49a5f07cc69745a9868a0d1c2d48da8a22f141c232834722171a9c885511589f20d242328fbb823a1b7c26b492785d23eea48fc345217a22d248ec417206240cc48e841b085a247a48ec92708422472819c345069240ca889c4ab07f944461a2834909ea17b41f941b7836e2ed466781af19d940c61a283472061443e08a8d24a21b11941a3869f2217039425151098502041a692cd250285441e3a38fa4a20b42fc2fd85bd0e693cbe21b8f2e9c471124711510383320c04135447588ea0db2800c6891d2d168e2cc85a28df31d2434d8fd70e76400439b46f38de612b437c51018ba6190a87fc4ed0a39396e72d8ee4936726ec4a782eb1365187630e86170a8143f60cc8268a1f705dc0ba82b2849b1a5c12650e382ea07ac29b802096cf438c5b350f9842e0aca5a9cb2516a607ec5b150eb8ab243aa87bc12b021143ae0e48039031538560e190ea8f3b030470a879ca1eb14b42ff4b3d96762cf40d68b44a1bb))) (q (q (ReplayFast.packedGroup 6 0x42642548a28a69323447c88a78a683137c9a092fb265f29149978a14a68328dc9788a04a66705949999340a6774cec568534785be0c8497587aea68b2b847258a7aa687368c9668512a6834ce427b811d23964cd499b933d267e488c2528a52a67f1b2c99e9223094a4bc4506533d85c6123c240869709f648fc4e04a91952227ec16f923ea677397453c50df94f6437c56053398be20774163820aa66f28544ea8a6301ba0b7c15f84a509f60c8299aca37140a3974517533389ee04748e580d102ca4ccc99a51cb8c46472a99aca2d25f6296a999c4df266610a42895333a29619cc068811d09ee4ab43fb8e3b0fea137c25986f4a66318bc20a49219242248c7c8532f81ba4cb6214808d095214541b987f50e721f54403532b8a2a10a4578532986123f3a993c427220140ae25b902b0f614c966f08e590e421c8c25b8da89dd7392433982e304ca41643488eeb063d4c8e33593218ac61a3a82cc2e30f5e1edc27d8e591cfe4164244531f841637f4104531d8d3a1b1298dc2eb263302342148f5b25d612b498bc7f50a254c562f4868ea62706740e850018ea24002988d06323b61c5a987c55b0d1d4c3636586f6a6171b7c72b5309922e3e4456c462b88d2119c11d46258c4a18ac710419594d606545085307901a3a3a982c27106454c0e391848b21254be697c8a6ea603188488352ff8ce61fb297ece7f24554bee27b813b1d1e0adc3398e489e1b169c78652f98dbe0b2c72b52f78786469a97ac6971b65204e4098e5e9f873f0c4244dab8d86174c6d552f38ac20faa80ac75704ee4052978c08d1eb54bbe374861523954bb62ce86c6a5d71f546f0808d1e43051c0a2848d1e41472e28283c3088a472c7944e63887e398a974c6a7061e49ac91e4e639cc6065a047c08f0c1e000a973c46d1a91021605680af00460212972d16d13894b8e07181089c6f0394353915d0a0e0c3c3d1826b047a06842338e36956f10fc55b52e189ee17dc1f883f306b21172813c465204d4b7e0fa8d0aa5bb137c37b52db81fa074296cc43f032d2bde21f8af6a5af23247c88a5aa5ab372c26b52d395be10ec968cc1106ae2b1a562c43b087e2b12967c43f15cd4b362148ad0a5970fcc1f783c308b94b26072827921f94b1e26f87a0846309e488140bd846202f28f8c4f70b9e17c437b89c5056e40348f84ff1856e3fc2962c19913714b0e2fc8716a42b047490a52c1a45649f454252bf94fa27145388a7f257b0af42e992bb8d9a137c9158dc70ded4ae63ba87c0a56f0f0c8e58414a4971b342e9924aa3fb178438191fca56b10fc2148a8ca567066c8b152b1810e023479e8a8ea55f0afc19252ad856e04ea955c911158e3e442108ad6a173021c6dec3c31b793e4623185050786111485d90b89d83141476044b3885202343ea8de1096e12cc7c852a98786238a2eec5050786111485d8db90bd217747554f89811a3e228cfc097233d4a9627b92a49de313dc2fc8ef11d154a9626983f29fb313dc05f8fd91e69407e27b80bf203e11c27c2c1a30459202e9528f848f7f1efc4054f8588523e12953c08d1f0d3d661e18441253a0fc43038f58a54b12341ff52a389ee17dc107856507e54a8678a813aa53f01841cc529d878611047e4529b89f217b494cc3c3088a0fc239cc77f1bc21f6c3fa873907f54a5e28290bb1d554a2626883f1089e1354268928902754a567ca83fca41310a426e850f0fea37843ea91eca17342e49044f5f888a0f0c85d850506ea3d7c75585e906b236e2755c5411ba23aaa949c4af0a1d47b61de808d1f21428e3bf8de10fb61fd485150118786111480850b3a3da0fb27bbc4211eee42ca948c37b09450ab61568148839706640e5528f8aba0dba946c11d21f53f1e7e3847906ca00827d5c6a71f554a2e86c8a5ea5130fcc943c03f08e94a1615c8320a50707fc64552818f6e39fc858527f8ffa0c8293ec439032d167e0e881cb0b3e063a93dc7f5216149e615c8a26a4ef039418a49b785b626da93ac37321621fd47c7c7d51f1d370e1808dc29fa73f4c3db527385b649c61718a26a4df00f40c34daf9b5e1c5a936c0dd05be051a935c17702e609b24bec2e312f949a65fb8644955f0b6c1718aaea4cf0c6464052659bc238e2931c0871b89498689a8c9aa4bf05dc0ba82aaa4bb00f48d44ed79436371450e47418e821b6476b525b89821cda92cc0530351495e2ae855b1d0149563ef87830281494e2ae85fc98df06f463752518a5a17f278ac4f709a63c546e5524f89a604e2926c5390bf9492e15e86f69c2f015470b4fb39f660fb2924c2df01ba3862923c529004149163729228a4871ee419052418ee60302493c115124d48fe15f83209f7315440c0478186ca210484e804282871e040a1441988323ee291ece6f23f548ee0cc86a7061e09aa91cc3571821472e24984d68aff0d5c2bf8f5323953fce1848ff29d8f0aec3668ec70de948de2749232a46b023484552338886146a918c10b020e09ac0d090e49eef3ddc3fc51cba072472c8bf522f8a8217741e281e90b9948b62f883f0a457137c28852298c4247ea3b3c6450ece0ffa913c4070945489631891faa4470b8c13252218bb2020c7e290689e47106c791521f85b60b7c50145cb86e6172a876c2eb21d9487630383090e79480e1de9202a3170ef48c5521b89e6) (ReplayFast.packedGroup 6 0x290248bc7f7100238ec3dc86f515221b24760489189be24d49a444758a161d6c23a8891122e122449e8a1313cf392c3fa8da314c124f608e84f708c648e449e8ec10d920b8c4f38a9301ba1a5c6d984af0a26145457b4a9395322a1425492c093cf1fd47258a12927b2a3c7588aee922f13dc5738ad7259e1ce43fa87fb1c96206c53f80e50d3e09f423b86c10aaa0c04881826b03463d642d647399b461ce491c8ade9123142c3ad8489122e047449e82e30d9622442528da31cba488c3fa848f1bc239640a38721010e181c50583c325ee10541a3933d112e4cfc0ee807d1c85224636584df1122279c81e851515262bcc9318f5a93cf1fd47258a0c9123137c5808891151524f606892fa922f245c99a492195ba4d1421f9316922f137c91c8ac50a261fd4483ce4b1409236e9218800912310fc409ce4b262d11d6285875b08ea12244908db90fea48e439c82e310251ce696790b1158d11d623a850b0eb6122623b827d0d3e1b042aa80e521be122223ac4df269a0474365933501a248e49a0429f86e61ce205ec475017a059414f90df01ca1a7c13e889108ed11d623a80e5017a1a7c13e847721be2246360859d091340bc74f4475817a059408e84f708ea1224483891711b64ce444848db823a13dc6d18b0507864bbc49e4891823a13dc40087b9152224d49778445078648fc4488893252e16742f488da926b0b7c50a491795b20f0c9778916920f047427b846325ae1b247608a5a91b7188c32d44898912236c99c933691b7137c91c932e8913137c54080dd265a2b2491c933488eb02f40b2811d09ee1b2c23a92d711b64ce417186cb0912368c9158483090212a438f88491096387c3dc8147010e279a244c2e30d961fd47b38de11cb2392c252872109123bac3038147057e021c6de89d891b74cec1e192ef120d11d636592d7261102f60b280bd053e4be413e869f01ca45740b2811d09ee437c46d8a9b05c624d423a81091c6220046d18b031ebe2c5c2ee447589ee047405f80cf1eae11d42d28f5f0d864bfc5814f578bba2c0c3f686731fe111d623a836d0b3a1b0a49ad1670a0a24d2718c7b9023a13dc09d82b706412c5e85b803b06da15843614a9b92263d5c56b48db82ca437c46d8da315be24ee21482e3032e144c2418481208d236e86f827d0d3e1fd446d88010ee21fdc2c887f501ca45740b2891315be129426d808d08521f1416b826b258a0684057805d00c204245638e43089e0f1c80f493985c638c214fc11d09ee0a7c49c8aeb162e2a6c26d8da301ba0b7c3fa93491bc22c3c7d78146927336e480d87f51b4624e449d8b031ebe239457a501b9bc239647258a7f25620b8c7c8c145028e12dc2444db9827e24843fa8da3152a413498c49219c9629fc46dc42905c64baa14fc11d09ee304491c834525f20a7c46d8e4b0fea2bbc472892095df2bbc472c43b2161236e4728f91151d0a7e14f82e30f8a1fd4409d349095a02342148f5b21622a123e2c42925d50a7e53f8ac72556392c93d40bd823a13dc26f88db01ca1a7c13e915d21be204c05e87c5094a368c3fb8591053e02fc23890bb14b50a7e13e80e50d3e047427b830104ce04ec14f91cb14b51f1649f8f57160902f66dc88db1026437c13e869f09be02f405f87c505c61b2c7b3922b09061204254871f1092212c70f87b9028e021c99c89e7a6960f0c4f34f67a672406a05ec27d0d3e039408e80bd02123d9c9a8501b85c61b2c3fa88011bc239643dc84890e424d2c0a38607217136e60b288db1026437c13e869f01ca457426f811d09ee406c6d187f71c7647c46dc8a36a3e3368c3fb8591094a137c0b284f7017e11c451690bb86960f0c22283ec9b731b2c072827d0212047405e869f09ee4d44034803b23e236e4999501b92122b447abc5050786111497790bb1d5616742f492f30d85204e86f827d0d3e137c409934f203602fc53187c5894a368c3e287f70ce6164436184710cb2194c7ab501b84fa039426f810900ba406a9a8c69f060209ac026826722ba3d5422785a520621b0c010902f06b23d4a80dc429011a406c289534f89be4d3617193498852144c97587f49ecf13dc09d82b71c9219cc36186590ca63d9a409c16521be28dc0b284df07ee4d0c3fb8e3b0b2209f434f8a2f094a204c05f87c508e219cc1a58ff18d86196432983ee90271b2c13e869f01ca457426f850b02124d242279031102601940348ff0a6930fdc26f933389ee0c047aa826b000a00ec0d1838123e20fcc26584c50945437e13e869f01ca3044068923906ca04247aac301220609ac0d0806c91b7059408e84f726661b2426886e925ae4d2448b88db127a4cdc2f8933f07e2105c7ec493d823a13dc49e893f21be2c1246dc4df09ee0b8c46d8e5d2132392c7ad84a90f5e1fd40438513082e48b44f3d34b1eaa48fc4f3534ba47e27d246dc2e311b612946d1905924461fd42478de11cb2051c39080870c0e36f499c923f13b1236e08e84f711ba236c86f8a8a922f241c56c891b122e437e222934a920f137c99d934d1cba241c4848f5f21bd4d3622288d111a64d2e94b85e907e14d260b293330d924b5c26884f7266a4c2426f9337265e17c422783f0a67f04741638e8aa6134cd499c933ea5af047427b8c1101a248e41a2934126124bec96b5309823a13dc9a4930909be)) (q (ReplayFast.packedGroup 6 0x49c4553860b154529f63a68e5e92331fd405e816525d62abc4be827d0d3e0b5c072826b03323da2243c165017a121c8098919137729f417482db05ca2b841b28a809233121c8098165017a246453e836515760b8c550491982ca02f44be8a7c922b051c0a284832525121e0468165017a0f3c3fa87f7100237849758e3b0ee20b5c7b986071f0204547c6892705b605045408aeb122a246406b848701b2036c34f827d06ca137c7ed826704d60efc0cc89bb1eda2ba4042d24b01093db67b6902115913e063fa92eb05ae059405e897d01ca1a7c13e826706ca3e047c3c4770d8215545484f81817a05943fa92eb12fa0d9413e869f05ae039413582671ee6181c285875b03323da47b68aae9ee71f546f092a69ed31fd4975808d1ed13db622785a50d8619ac98a865e9ed320043b88f69204226da7b4c8010ee240844da4aaf955e2a721b2c27d0d3e0b5c072826b04ce30448a5923901a20d94341823d021200440cc806c92fb25f48768aa69ecf1dfc8518f5f8fb611fc1ff49178a26065c25589169eb3137c2894f57811a37843ea92eb05ae1cec3038f869dd70b8c758c4291d3f4bac735c7f514f938c626f924a905f1a2c417497792fa25da6efc4a520ad36e63518fa29b670f8c8df4daf894e412a0d2c17303491d166ef874496cf13e47b4480f9686203a58ac4df223912c621284b0962710947b94b0d89ca44da581d25307d92bde34d874b23352bce26f851495df3e0439d4a9b8b2e1afa54bc66307ca197214fc4a90876023414f45cd878a1732549c4df210d2a46335868e9517174c51149358112481a490c7510d1240b2406ca9525362a2a2f9c42908762aa22bec1151cb23784369911a817b02f42be8507222a0b2c08e86df21f613dc39f8e970be647f438a4739861239822bec0bd0afa2a4c2be8935023a02f436f82cb21f613dc72b848915221414760911508ce18bc3148e211b5d15f605e81650afa1ce434f827d0a0a4454406457d926a181c08e80bd0dbe0b2c87d816509ee395c24487390a0a445454b857d15c22ba46d1843f0ff6206c321862f0c52173c71087168afb15f43fa8da3124229ec25784ad1533037497a457d9cb215f49a287210e4610fc25b848f1a492a5e27b811d0dbe3b0416582d70c560aba49ec4290f8a433249ac0bd127a24d4549c69f04fa0b2c180880d16ce445249ac48905961b7c72b811d09ee24d4548ca911b462a4c53e8b0515162c0434b80dd208e40f2549c2df05c62a5a548c7f51522282c7258a5a95231fd43e282df05c6285249ac5051d8224d495b4a7d811a10a49a48197095e12ac23f81451ed646da49ec0bd05961b7c0b2811d09ee1ce42828ec1256e445424a893504fa203249ac62b120743e4157473989120b2c36f8e570e721a7c13e89030fea368c9a18add15c22b4496684af0956182c0cb891789062a4a481c91712062036072811d0dbe0b2c87d83010562203413549178faa3784072811d0dbe0b2c87d84290f8a0b5c158826b122e3e2448d880c922f039416b826b023a0b2c36f82b121f6243c406c1e70342390c90747398e72368c5708ad1263629ea39cc7f50afa1ce456c8e4b14f11ce621f87d51bc23e2451b457d95d2392c53e448981a211ea23ac4af0a2502f623a880d017911d605e848908ea1ce448b86070d3613dc08e85070dca409c49a80e5060a09f4935826b0afa0854158812b260e2a4421f893d207a065c6d184af0956120c5498b0295232c3458984db101524d648b86070d361b9449a843f152240f40cb8da3095e12ac24188911527023492a83fc952310fc303869b127b1fd43ea8a59011a444c405493595322c3406e82df011a10a4405814709563db248bc69b26512246577923916051ce623a8165017a122408e84f70e722b5c31886e51d82118c56f84db0d363eac53f80dd11211ce6967869b0dca023448b860710161ce42559294922f1a6c7e782d70e721f143fa48918dca141c7e782d7112111d605e86e508ea3eac31880bd0dca11d47d584890d360c14072827d04d6181c26f880b023a085415882c714ae137c21f903d0ff6206c88089ca91233b0424992b71e52021c20b893c88eb02f423a880d8d3618b6318932888eb02f437284890d36137c406880b09ee0c2439e860711220b7c23a903d10021ee491f916f139511d616f80dd0dca1a6c26f880b023a141c813916f0c5a27dc23a923f1602129427d489189be4ad454685130ff6206c8b7910113b1203626f80bd02ca122434d86e51016203448b8faa901b059405e84890d36203444884f7023a141c37284df01ba24d4318929d256e2b14043893d9cd6144a448c6e509be202c90e8890926b02f4372816509121a6c26f880b05ae1cf448bc6070c62224626f8ad5087e45bc28989c50ff6206c880480d817a1b940b284890d36137c405811d09ee29e453e88d11d82118c53d932909be10fc28987fb103613dc08e86e51d82119c1e18507204e181c7f19101138a4cfc2fb8fd89017023421493490a260b5c3fa873d1bc21f54303880a89133bf405e4475a29622bc40640bd82ca02f423a8a6f02ca02f423a850b0eb612240b28a371122245c26f89350fea378499b933f01fa285406e82df028e021c62049359b4640f458a491789be047427b84632296034491c8673267e480448b903d0a2a) (ReplayFast.packedGroup 6 0x37ec2ac83b488370ef420d85d120a6144a056c4350106241481a80ac927724ec6354add9bfa082c0c342ff82c2038417f40b98216041c024803701712b2644d88971f612b160b892471bf52b0e17d833a8e031c343804ac19abe18ec6ab4abf81c2058483a4ab98cd608e2559cf131b5d2abe08a80dd05ca0522554c4f7078611149164aa7886a10ec51c497d88523d620fec1fd12f917262e481ea954303748874a9f821a042c06784970936038c96a4a9d8a12045c8134a8d8d3e08c2545c7d51cb2123a53dc16504ea3afa539c69d0d32150471092ec94e313b428c49f588f21a3a4ddc039031900be853802f17b200cc5f6402f805600bc62b4155822e05520fec1fd180e07ec66d41fd83fa07fc5fe497d99a22f9c1008cda927732240dd8c7e9263147c7ef492f89f21b7c1658714922f187432e491585860cca061cf030185241626e84350a2523ee40a881f0faa39fc2898197095611fc1fc48f389e21b6438748eb88c62366233868e91a31a9c39e448f87fe0ff42458f6288eb10a47b987f508ea245a200c147028a123424784b5096e10047598724912310a43e28f6710bb1fd448a480d81c2058c0ab48078dca1cd23d3c009000a08ec29781a88f33080c8d6474184fe0cf2320cac5158610f4571461385021b122f9c2e11d76450a2dcc2d91d7916ce3a4851c89731a6c3a38fb689673b7481e4487890238d21dfc60b18590d0e08a82db02890a56171893a810b01640428165017a23946d183bf090e3fec79284df0686122453d8ac101ca1a7c13e82948687368c9698342890f2b2491c8ae0877f2a7491c8aa086cb1b6439f86311f49021602c83bf0d3602f41b280e504fa0a5488b827d01ca18c442e830f23f6121c3d186e1010a0424036800904790d963fa8de106ca05947c68a04890f027497b43fb81ca0f0634f8612877f1fd41b281650afa28da1b2c0bd02ca285a14acdc5253a0884111826a80e313dc2fc82d30e2d016605e8059085210ec21f836507f6121c1e78da3096601c41df889080e30b6c08a850109be1b3415d922b0ffa120c23e92851c721dec3d387cf052a01c42dc83c089670fec6d180bd00b210a421d843f06ca121c08a84b3112212245828b0115da3c943a685a508ee2032259cda30852137c58a932b24722c12243c4290be648e46d18ab087f70164214843b087e0d941fd82db0fea378471c80d71f1a0f3c25988010f7202f428585b309723ba452b43fb817a01642148a1c86cb059405e8a9f157e2b5491c85a5259a394c6f08f8d14f209f47d489ba80b3121c02c836507f619043a043bf891224c449783bf16011d067ac901305b613dc0cb84831c7237843d7928511221b64244873f13ea17e416987148c830d941fd82db00b2121c05e83cf0fea20043fd8de10f72206c7c68e3901ae12cc89d850b09ee12e47308ee9061e1b6439f8fa50c0e1a6c46c8a8d0c4e1902309c27d22b912e689d869b09ee24cc547830f04fa099c13580850342042419082b71d1640246f58f15245201a422e44b3822a0b6c3fa8de1028a022440087b90fee38ec94284b887f701640b28a2c87d73a4491e43bf8c261d021b2c0bd00b22872042c4f7019e049405d8db71c6d0166042805905b63a7a02cce9f090e02f416b8e6100b2404c28988e509be2ab491c8ab880b3121c16b8e61010a0b7c34d8507017a13dc3fa8f731eae181c39e84cd09a213541b28a7511fa23ec02c436589ee02f424380850d361fd47ab82d71ee6181c39e84b30fee38ec1b283bf094a135426884cd0e8e1644283850b09be0fac90f80e504fa457488b8f1112323a4436192e10ce6270c54586f087d71d1c16b84f708ba407c90f80e511d61f721dfc4d509a2133416f82d70d36141c47a88f314e60166072827d04d61f7428f80591d220e042d083591e960fca1b2c365243d021674f848702ca0b5c73080850687404c28988e509be4b4456f4085890e0b5c730879905ca0454046869b02ca02f427b83cf0fea1fdc4008de10faa3dcc7ab85911c761dc40a086070e8e035c241848d0e7a44ec1fd84cd09a213542558343077e1f744038085120a0ddc468827d22ba099c48c8e910d860d64404855b02120e941f548d189a2142c46892bf25c23a42482c2d705ca0594285845d203e2814475c69b0a0e09f41358109009a147c1c04085822a050406d80d9120a2b7c0428adc900f0d94502479982ca02f43cc90131542122491c8aa515e62a723ccc0bd02ca23ac476808d090e1a6c28584f70fea1fdc6f087d525d612cc7b98f570b2238ec16b86070e8e1cfc39e8aa3154a133426884d509be1e6491c8aa1094a24644be87dd06e20ddc4038e9101ba4b8453889c504fa36aa4bec0f901ee03c47a349198b42165c74847998d362a7458980d701ba1f74538827d04d6068c0d08380890f059405e848712321e64809897d14fa2c142449239161e2bcc5784a7d822a1b4c744819692fb2ac491c88e515511e6624387f512fa16ce2be8a5a897304543d284df0d9a0aec25c86f7052a16cc1e0c3c10f3126ee2be8ad892fb02f42438a1c927739646f08f909233246417482db15b1246654f82e31565121e0b280bd090e122448c901313762aec49d8aa0923305943fa8de125d6246449382db146d24663fa92eb1ee6121c0b280bd12fa1a7c13e891914fa)))) (q (q (q (ReplayFast.packedGroup 6 0x31ac0fa8c8103da157c38c8135023204748b08c5300561bb4384915f0e16063c0d58c8f000a010401c8c85172e11b42a680b50106411c0548c7d0ec6308464382370f7a409c20581990eca32342b78c70a2274ae4063510f97be322c0fc8c749e371a7c78d423181ca08c2885c2e326493cae79583689e43059c793448f8f06212c3bf87db011a182c24747d78fae1dec79050df98e231ac0d78b96a0ef45fc23d50519062439281ac0eb0945381634f84771c0a1b02789c2e30afa0aec7424f11822a0aec0a14dd981a204220a4c0dd0d2e0bac0a4431b82b603846ec83c10636033c06488af117a22e47d84f0f9c661c82457cf13115e0c6c06480cf02b603846ec88cd11923ec25ecc3bd22a12b267889012915f22bc214831b01a20324067815b01c23764787831b0192033c0ad80e11bb23b4480987f51cb20b5c7bd830715922f6477288a297b3136c252871b17b23ec4369889e915f0c6c06480cf200a056c0708dd9116222bc7d84f578506042a787c8b511663ec276fc69b1dbd399681a902097b33dec7d88ac920a223223b7c69b0e8e054c35f431b9d7a0c6a302c4db09be298218dc3c10c0a0c6c7898a68863718140ad80e1020a0174083826f200a37640438ed105ae045c7898a5b146e10a4057876f0f6a1fec18d9013056e3844531460581c2056c083826f1c4e401476882d7060e18145168a0b143a3bdc77246059da20c1c3028bd9142e10a40ad8e27140a181408b8ee51086212471d8e7f202628bc23d914b1c2228d433982b7258d2f660ad86051e1e04cc5ec909702b60384768810704de0b5c15b84291cca144a787c1171e1d2f660ad811709f204d2302c0e102b6041c1378e2707823b445188a0f05ae0c1c5108ee510961ee4906813287fb4a0419143c187823c5404c8f5714dd0f0604c815b1e4e105c87f84ed01c237640438ed105ae1d5472088c3118a29ac1e08a4307fa2964305837307fe1f6c42387210e461b4c34b8a250606284a1fec15b09da03846ec81170136025486f43c19dfe451c5278a59077a182c5ec83fd0d2e1f6c509884706061c843698a248133056c2768ddb1e2a43fc09f809911920f04459914b0d72181204cc15b01c2376404c8e2b0192033c37684ed1e2a3b4408b81391f6222a608b850908ca2a7414d91268133056c87f80e10a121acc8b38098878305a40ad8f2701c237640438ed105ae045c45288bf0782225c7cf88a9109602fc3dc81071cce09bc90648a9882e1a5c7cf8843108e16443ed9077115e2f6430588ab07fe3bfc1b988a8a0ef110c22388ab1b5e22a2802c15b01c2027c6ec460581a2059c2768605020e38ac3c090049ec73d8c89f42c989ea17e4164470f89e2118c23d8689217a1c3c01f83e91fc12bbe83b8aee9ebb021c7ae4f51884a3d427aec3071eb9440e20f91eca1f700e40864f6985fa0a047b446278c4e3e9a87cd14b0d72181204cc4ed022e03842c580930132437e7218134a19b148c2b8868f0d7d42ee7c5810a9f5b13d42fc8fac930713dc4c150b989ee493c1f940b981c202e2858d08f2129346634d925b0b651e460bb817304c5162e0ad8dd882db05b43c8858a974b34641c68ba4a14f154c2fd465b82a6196a851c50509ee4ada850c313013e1cf426884d5082a127c0ac4f878d3e09f47c3507580d6042a838d13b1235026e071809a80f3378c2e0807903d541664b982bb12c5415e233823c87230f5c31b8390a0a70394918504d809a4392258c3c71c8505262588148a0971cbc114504797be028c5cb502f89ca4542816c5891911401642a8859200940ae283910a9063038c418502780e6045c050501ba03631aa65ec1f91979407e2919250a03731d40f88bdea00b059c0718eb8a0071a7c25146158c2a3f22327c64f02a53fc607c84a29fb3182c21586cb1e5e2054773c7d51cb23b9c245871c9fa709dc34f82669f5f03941334fab84ea05947564fa38a4615dc7c8c68f0d853e0697e883a9eef0bec0ae83329edb371c85047a98da6045417487a89ed31d2c801433d8ea20cf2406c11f10193d9e7e983209ec30394964903b00c608f429784670cde128c26b840307013be634d87491df13d167a28540901b0c1c6e040b982c602e44064f578e9e14727a5c7550a3b13b40af851c82a720143709106817302e40a946f9861e1be2739c27d0d1e19ac7394e138506384a7a3c30f1cc13c563a490fe9e270c4c7684f1195161fd2781c7af20b21ff472c84811ec13b7625484390c8e207c73f927c9d7b0bec7684ebb81c60194085482b90563b9253eca7d0afa1fd2759d0050e790b2636f82c90e293a2625483731eed38de2a986c68f570d043d54c97a4c244d49338c969c6b0bbc0f54df58d361cea3afc54d0ebd371648c873c9b5707b42ff475f88da382c6fa867e818b11b43af8e0a816b199c05a80c49b1b095c5f74d8799b6326c143829118f1336e143828b18f532962bb8bef832606a402b84a297d302945ef4be597d22fbc10081f717c931fe6c38ca50a2e363262bc2fb20e118168a58c110ac203442798167021a47443024c2d895e40aa5f6c30d1da11df606881650ef92f6620e914e961f093c11b4b05816a0302580c1af19dd2bce7c1845e95e32f141c68d7a95db0f2420a4ae3800e2b8a48ac2ef12292bae3058a8a95c701d498f4ae18b6a) (ReplayFast.packedGroup 6 0xcdc168868e8843058475e885902c20b5c8948157068a304453e811504823c9449f416182ae29f421088b1068a242c214816110c2038483886d30d2e0b9c6088909094a20fa200c00d002a1ad42d385a500da042a17fcfc31dc90586485842905ca3a7a0abca7d08420a144588465068e006c00a81571216234c072902b221a03b483890ef10c2028436990d508fa0214480415794fa055c17a816085f701ac2d5911e82c30b5c458800d003e006c00a88df085221b20abc157050229f4458800d003e006c00a82fb11be10a40b08757097216a43eb88e911aa216c174829e82c322c453e815705f6237c2148281001a14dc00f801b0a6200545088ed510b60bfc0b080e111d218cc83a860b08ba32ba17dc28101ca3c6a0abc281050a14ec00f81570eae0bec3eb8e690a62005443a81a908011f5e0b08ac2880329f446f88b1001a007c00d80150142216c20082e915ee23a2200c08d0852310c61987c5036647fa17dc1570eae0a0453e88b1001a007c00d801505ae0bd446f842905f612840708e5f10b60a7c46a42fb82ae0bd453e88df05ae22c4006801f0036005489d88e90da610040369031089e235c17d847d89ba0ef421484fd022a02343eb920908fa1f3a200c4290502003400f801b002a042c0b0885b053e23542d2911e82af29f414288b108ca0d1c0ab894111be10ac81580ed1cd6250c43482d70801055e14082851162003400f801b002a2a747358a1108563b5442d82ff02c203847c9815711d20174043860b151647fa76ace9f08ea0ba430388e90e9637d2735c2810a76007c734c0e50d3e3b5254ec2d71162003400f801b002a0bd4508842b10db3a7c17dc2fb10b5219e1a2800d003e006c00a8867217a21b242ec7570502217253ec42102d2229a210ca7d1cd21084281910d1c3a239a53ece6908422a7453e8f151c3a3c944a54e69953a29f445882bb022a0b6c91a4421884222f254ec421153a22f263fc27106392a7648e82850a6e14ec0b18e410dd613b454e4a7d91621084434892310d6005400d800d003e140c886885b05b20c5c14285370a623c8478a841710e218cc18a89378c1631fa491c75521fd1086457885905b622c421088cd2276035c71c8de11cd5108616d88b1115e248c53e8ffb084e108426d893692471b3426f892310b20b6c08a8e691199248e89d80d71e22216248ec0e1227510864588421082e24748188922926f0d1449b90bd128d457e229903088a31d542284f0d84f63c328a8c6d30c161c8249fc943127e3cdc4744f1185b63c428a7c1151e6d39ee34d87471cf544fe34f89baa26f047418a49bb8a06459a0e4c1c9137503b634f850901da459a89ac7030bf5447626684c7094533f65ff81f119f92af616d8abca23713c4740451989d214622efc5eb0bbd445e6f78e82a10b07148d44c7d98fa04d27ecce7f1eb131b65d4828b1741247e48f8c6c9efb48ac2408f309d9f42146fd4e858c163b9a564c4270c162b22729c09f08b12806344871293ff0b842c58ece93f70b7c17189da93f338744e949f7813e3cf24f9c1ad1a5927b6351823304cd27ae170930493d3442c72949e58e8e40924efc57d1d09257621589e48b1739643ea860b08564c0a242c2770675026604c8eff1e2a13b48a3895d02d227144ef89f313f627842c584851c8228024efc09902d227144ae84ed228e3df477f858b1e42105c4ef89f113ca27ba4efcf21082e27a44ef89f7090a39044ff49e993ca27747898e4113f125767be89d112ba278e0b489c492bb278c79084ed228e3bfc20b90c113963a544f2895d1fb2256a4f2c2e30801278e79084171efa3c5487f8eff13e6390430091171401256620e85d10d964c343058ee71065162e1e08952891f03842c544018c16100204ccf1521fe05a479089ed0eaa271420b89e913c6110c4f2860b013225641718401891e023420040999c8202644f549e3a1fe1d544f48f21082e39044f589e30c02445e2e89180a01f027c8074149811a052284ecc7d1e9a04323ecc4250fb13ede84e9060926337dc49846179f6e169c53985db0c2e197281bc4f5206d444e177833a9c17138c705485d85ea0cea14fc08d053e1f1442e50078d3a164c3624f699a5633340d68cea8fc71f8c1154ed5847a099a6d8c5551b61246634d89190d89382e25384729b631a6c6fa90070e6d323e34d81530d89321634d8f6898fb00fc1b44c7986ee483c0808dcf076931b685e868909e22e7c76a4c69938203744a94c53a14a37cc38849b7a2ee270a324c5530c9217f23f8c0331c151efe0f68dcc8ec7173c887456d8072061a0b6c763006611b488940478ada011c0b64787936e2532386c7870add1c2634c823a8b1f163c63481fb18f1163e0fa81f118d90d4e29a868e816b157c38c8de88057443c0f68c7517be07c463580b5005601048d6402b83da07d464081f118d6157c38c8c5300561c34300860306a6323c642846d09e6020c52443538a6a18d46f990610d1e06ac02080390b4e11ac6428b971912151c1c683530f7e163a05acbdf03e231ac0f6855f0e3204d405a86010c0614d42dd8c8d0e121d96830909d0d1d1c265ef81f118d607b48d68c8f17be07c463581ed0abe1c6431a8c53000a010401c8c85172e020c82380a90ec6308464387bd204e19543f883f71b62322205acbdf03e2)) (q (ReplayFast.packedGroup 6 0x10a42858157068a0d1c22d815d0dda08fc046886510be21ac43387390722404c43888630ff6182c1d8881b201508fe0ae850b08b6005400d80a1116210a40ab85370a622cbc11f8c4f0e7e18cc626860b222a23fa11fd11511f105760ae850b08b6005400d80a1116210a40ab85370a5217ec11f82c30d361b9417d8c4b060621ac49484dd10150c0e21483031d3e11d416b9204860721942e8886e85f710a4046886510d621bc994860711f63cba161c5290a6e17ec285845b002a006c05088b108521244161875b1b2a313c046886a82bb142c22d801500360284458842902ae057411f8e2d05f60234432886b10e20efc43742fb885230ea11fc5290a6e17ec47888fd10be23e404685d118950576285845b002a006c05088b10852055c3a8815d0c26217a0aec7510a16116c00a801b014222c42148e2d02ba0234435842110e105762148c4e81db091c07682f1047d03b6123823f02ba14240769115122503b6123823f0a124454123891d047e057445884290a160cfc4a5884d12560ef426e85130fea1fdc4008e590f5a1ee4161863501da239c34b82e11caa1c8c98286cf0da2183c43d83070b4e350c7a785470a860f5a161c94b0eb610844a3423f847e39ec0ab88ff02ba23f411f874d0a12142c45880e1221a459c4678691058623b45bd82e10fea200472c87b90e464c1430388770b4e0bec82e42c385021f5a11fc8b10852142c0ab8345068e116c47c823f07fe23bc3fd83b11036161448e8ecd11fd05760ab88b10802057447888f9077e247447f415d8dda14a429b84010bf6142c22d88b1085205741818cad225a0b0c185875b19650c2e08f88c085870b0c64e86ef122a32cc35c8cb082bb0574185840109be22c4480890f077e106c48d80830dca0c4c972430b8dda14dc200850b08b622c42148531062e25f43fb87fb0f5a38ec40d85a924420c2c319875b10d2365a185c69b061645bc3038f2f111d16a6376892909221a6c185916f0c0e4404446449192521d6c210892c88033af445388b102ae3af420084df0852250428987f50faa03b43fb87ad1cb21fa45ec8941116210a4298801501c23d7489e907f0c0e0c1c2d49143110e124446a47e9925a450c46b45a98a6200544498925092307742d481a9044d10064768b7b0fea396420080ed119d10068a18e7b11fd0ff611687570a6200541629019202a09fc0d443bf89ba2d7a123cac3048e02f4124cabf10b1091e55f88b108522b0c006801f00360054123808d0492216c2488863080212a43f4886b206621bc26f850f0fea396477e8871077e450c1fe88608fd312a496c87f50faa39643f4893f10e11fa634b8b58892322c4123808d157e007c006801500362b0c214824910b614dc2988c3305f621ac42781a9127e21c4319860b11f631cc32281b513fe32641408860880322c4123808d157e10a4561850b10c611742008efd10e11006254801f001a005400d824910b61a5c1df83fd10c20b84132911110dd0ff63ab9112877f09bc140886105c20ff2124c00d0a521a7c886827d01ca36d4546830120a62d145a683af109e2d3c6fd81bb1675091e00a801b157e02844588ac316564434123893f049223a4595910d08523a7c617847505c6182c469875714210926123801500362afc0508b2b221a22c42148c290a1614c41df845d05f606a460f8e9f05d60b7c124891b050230921dfcc2f08521d5c74f82eb05be246a123c01500362afc0508b2b221a0d14613800d0a76007c42d87e92276459c1df8491186610044318c2b071a2e3c0368283184a091c11d8c228fd3005400d8abf01422cac886801f001a216c56180d7127e124600a801b01422ca445884fd10e21a5c1df8c3310c60dcc25484910fd21f6c3fa90c3095614521dfc871116214dc298886b0c660efa5f2c4a91b412afe6d38ac2953b182c34b871c87ff0d1480988f5217a3d6447e423f82ae23e4458823f0fea239211fc37308521f5454e83ff2186182c11f84ab11fe23b46218be4953b39643ea8087011a217c48e80ed157e23fc4678a9d11d9310e5bd87f5011a4cb414a80d7227623fa5bdc429068a25f45bd4c33889e40c25f2c91d10bd2dee80988fd217a23d211fc6070c1608fc47f4b598c163d8a561c15711452a76170909294fb13bc23c48c183ba0c24372853b003e23024a1ce592285250634d87471ee124fe37285070692119408e8fec918308ec15a487581ba3492436c5ef0cb921a6460860b119920fe16c914e8723109c80987f90f961fdc3d684db09520dcc1de834d072249d23cac45d1f65184e0468c4e88fb12946e44421916214dc29886350c1618cc22d8d96866f326c66d8c9485fb0bf419a423f8d361d2c837417982f22f920b0ccfd1995055e0b0853b02ae29f445883450a52304411f82d10d1e0cda11fc161116229f40ab8421047e0cde3f98ebd08f908fe3ca816505020a1400f853b048208fc35b86ad066e0b5c41f8f930c2520fe1208e1501e6459c5be8b7b048a2d623cac165050238ac3ca86b7066e0b5c30947958fe611f623e8613917a3ac442c4421868a30440b082810a7614a421084a10c261b0c3a8868e88fb0b941738870884305840b291090a6e44a41a28c1105020a1429d8529084211f43a886eb0d1e1b0c24c83330d6b0d2423281290f2911f629d85290d8e) (ReplayFast.packedGroup 6 0x138c4fe81671d7d1916186827d01ca1a7c135819902ce191239cc2db1d8d191604c838320a50c3678a815113b6024c33989f90636257c16f80dd24020c84616814282a3059c186899d0c8a0544713464581263c8449181670ce60c6c39c86450e3627e43768a1112aa25744fd89d90886180465189d68c8b19cc4fc82e11f3e212c3dc86450dda26dc190464585c227e47cf88430b22059c04c84ed023a191409a473982ce026438d89f9062e0c543e689c10c8a1ce472587e08f9b04740b384ed0269191605f80d11c162732186c9230356024c186816721fe026435b8645205a2842322c16701320e0c87f86b90d6e389c6da8df321ca0684436430d93f209c41708ef71f3d024e0b38093133a02640308645061a09c44fc86ed062e13b439c886505aa2eb46938101026e254a39cce9512a51916049899d061a09c409f82df01ba3864191810f0f5e1ec46f08e4b0b2249b427681671e2a452c790809922e227f42218ab314a10c364e080930a061a7c0b380991c4e36d45a0838320a102e618680b889ff17448a08b0c870b36a4798409381260e147e0828302ce389c0868885110e019c75c409385063f5c4ea8093070a254c4fc82df1cea392c08787af06420adc733438582ce024c1418fd710ee1ce41208099017e27e40688f2113aa13fc1708f9f0d2e191442188450b2231a44e6846109c6129c23883850f9919164e882e113f23e7c423881b082e191c322860b1fd2110c4e547399382054614180e50d3e06641188269017636d434f82830a061ce42768f611e41024e14180e102c63d5c03180e1020e038408b815110fe027c05580931c8521de3aa8fe490e31c2c7a4486f87563d32436c1cd067226722a7c54f030107660d981d8838f071c0c6486b8ac61b0a434c03b251d219e26784bd0275219615d89c2909f1c2c427486388ce11a414b823c90bf13dc1f8485190a2217c5f881f717f9217e10081f919f521466038d0503ea34e2427c55b11d51e3e23191a48e6701ac71f45b789ee3eca2b7c49d0e6610320ecc5b703b10aa62db806f03b315bc3c781d8854f0aa4153484d8eb61adc38b48378d463832417d165180120a65fd8cc703e233e2403cfe31f4d1fc61718f028ebf00cc3af44a1894236320bec03502f90b0e27282c2884b1d3448f429f884a0a7a3f4c06325651d063ab874088fb137423e461388d2184a307c01b0c1d1f5e10188288c9316ec324409b82b6026a30ac7491a310f261e486148fa315343f843cd8072421203dc07b07991836277882e811f1834047478189de3f1a0d3c791034d1ce626488368e4f10ac7c4472389824a22325c465224d184e24b915a8c1f00647fa45cb895249f22d4c2d31de1151e17190ec8a632fdc80945138d3a15dc362450f9cca1452248c1430642120c7314421822a137c15d927e8837492419184af0f6e100673f903c87ff068c13543fd8dce36e21dfc1c723510d4627b84f306dd05f62a8835102f90d4e2778780867f3f9c6b340c58a9a031219cc33f0672331c0da8cce867f32e467281bb19d90ce60d889f2862714941a943038312061c292800703d50bee24b84d68587107c5ec4249991a322c31b8c88848f0c4c318809f15de42843938eb282af109c47d9326815709240ab88a702d202aa0abc0ab02ae140c88641578156055c458800d003e006c00a8247119e248c47082c312ba23a2161cef90155091e18b80ab157e055c45880dd05be091c78a8315058623f479f841705f611448af88f10b9623ba17dc15711fe22c429b853111f218cc49b42c391fe0b7c28184650dda450c4248e1f09da449c0878f18848f02ac77c80ab048e38744624247919a450c4248e1f05be0374458808d028d02ae05588bc847f020c60c415d858a0ce2076c1bb173502ae12381571162006c00a80ed01420574055823f0586181c17d847510bd0bee30388b108520bec34d87471ede0b5c448886510de41fc7ca897c85f7181c458842908ea219443788710d960bea161c429058621bc47e830b12960cfc1fe891305c63a7a161c2c30606217c438830b8d361d1c40343038616137c2148eb11eb21fdc3d68302867f10a416b8e9e861723c477e892c86070b5c5ec830306160b7c19f88cf13ca23fa19fcefd1126370c474430b91da27148b7891a86072bdc11588ff03ba224a161c4df047e10a436582c31d3e3d647ad82d705c61fd43fb87d50f5a0c0c7ee830b0456077447788cf202e23b2181c30311e10c2e7ee8bd91116221c80b89c4860710a474f82e311ae407448042c38a6e14a4432885f0586214430185d901062f5a11fc429011a219442f886f1dfa137443886cb047e0bec30382c310a22f642ec80830fa2306c41c875720d2218217dc4dd077a42b4773871d0fea1204287423f811a21bc21485370a52180c11f82c383ba003400f801b002a370c115885b05ae3e7c4248e7f12f908fe326864b1aad02ae0ae801500360284285815711620d1400683470a521d3411f84570b4a0ed402e80ab011a217c165911520fa063c5a98850815702ac161885e81571d341a290bd01560b0e3a68b33222902ae21488f111ea404c3fa88011ee61dc430380ab010621b4444423f868a42f42149031047e02346238b2f222a23c447a834d11dd08fe376834510ca217c4338863069a2e0c88a415d9162))) (q (q (ReplayFast.packedGroup 6 0x6d60dd81b5036233520ddccf3197606ec678445786f6115a445c219111506be0d78bac986b30d45fe4d2f81ee128a2bcc52f0af24332696c509206903ae07581589a4b20741344d1980820fca68ac0751a0702846818df89a27160c7ff4d05906201b2681c051014133f61c1845886d70e0c1b54cfb809201b267cc83f142132b65fb909e84b309642514c2583da46b2602c103020204ca225c44b0141100e20184a295e3486c61247318c3e1cc439a4ae995e235fa123c117048d2af608a8cac95474714602499b9e4a28424c5c4e5261926064c08aa3157a2ba24c0c98b13360b744c04aa385c60ba45514b2b8a4e14d42fe484383da0fcc6f1910e89fb1b4c27e8843165533b692b8c4c830f15b40c3803d0219144e2898e0487eb07b41fa43ff8d520ffa567cced0ba617545674ced95ce176456643f583fa419492b83f495330bac54c4cdf9e4a28920f2cdd103c90b9e50282e7142d30d65d680a31869337607f92da99b70db41f94a8b8c162a2a650cd8b1b0a145c65041e583ca0ac2210c2db0841143e21d850e92b313944ac465b8e8e196a592c5f10e45031601980c4882727d4209467182e22c92250c4970941183e34c86708793003c307409188920f22047c091011d33462978fa2991f1d1c647465b93ea196a667c69b1b89332e16891dc8ecb158c3b24cc18a063bfc91b893093ff411c61045cd93c23e142e6461d9ba2187491747b38a3e27fa1cbc3970f660c8265ec409094532e67ec87b6996309c49244caf9d221cf25aec34706922d72445c88b1d6d32b616d814284bf3b0412f4ca3878e436a30bc74d0c2d32667928a2088370b7c20d47e3886a204a2e6c9e10fc513be27785cd183e3eda64acc052651324e3ea920298ff187c8834c779ba23d122e2c5c51baa15ec2514c739d821ba46e88e9d252131a620780aa97b317445ec4c4f82e605d41124c4d9bde17f24efc27d01ca3a823b0c2e313bd10b6216876098970a6414e826697eb2fd45074c4784f63f92621cfb5148930ce34f8fae985f3b5c50c4c2d98d631c400082729857307c1f783f106b23d92118c69f046130a62218f28860f3cb4323411f823e0c1c822482b905631fa613ce5b1b4511ce6cd8472984b1a7c072827d1f0e099a125c6910495308e2c4839a8f6b47e43da4c1f8bee433a60cc27d01561d1c34d85070b4a1aec4028edf08ce08dc00880df1fbd305671e922a980b18c40558e6e97eb09c44d64bf1890649925f5c2df01ba050a5f3c50708ee0fec886830f1b622d7a5ecc4330c852f5e071810a8ca30eec3284bc58d3642d48824b9b8822116a17ec74b05f92e3e36386990d1d0ab608a86d305d20ab25c1c8150c8d2dee2b886c496c718ec69b49958afa265217ac2f51fa512062be87f525b2120c2408ec496bf09f475248db91b640f2423c4c109a20fb22c5c4290d2e0b842c58f330c161fd44238f5f25b127ee4fd833890d715644354b5d882a02aa5accfd910752a2e2138a8a969f17940f0820a8cbb17c432e4b4d8d361cf25a2c43f22012cee69f833119012cce7ad824d010e06441124b2f9a9a0e345dd46178506185a130c20f0412495c8de425f84be09844984b2b85d245420b1c07b09ad04160b180e102092ca629c852b1b392c960ba9065041221fa581cbc519ba06f46bf4aef9c421c420f7cd01199a07bc69a4ac38dbe0aca55fcd3f25be3032559cd03180a07d469b4a739a6630040fa8cfe93ff278411349fb99a627ec70a8d31035a33ba4feccd313f72eec0dc8d3093eb0d1c1a4840d015527ce2e4871489e313c436d86850e25278631180ab0c3913f627e915293b72d8c59281f516b9257e8038e2114e61b0248ec91d198d252e07291e0928f3a7436043db869a0f6a4a0cc6b25062f7a49bc9d513863c944a9492d89e237347db911a8ed337b43634263926e247c1318769125924de34f86c4925b1a7c76c826a91cf24b466941f391ce07cc0ff8cbc83e72f9c0f98bf0925b342c0f88c0c9257358c494c1ff181924962c98e20923f07046f6491d9a5e33e2330c6230cc1246e6b18913865e322a487c11d0561240621f864685ff137417f48ffa4ba072436348fd8a5614f434747c385561f0c15848fb89ea4b0a443c03d23ae149c6fd4337866e361c443828918ed1cde34d873691f3195c89a473189a21cc420a48f189de3a02477c5f909ea4b2a392cd2d0372333a156c40d081e181c04382ad0e4923a636c873f0e290ad637282b491cf334468281f1180d238619087af0f6e235e72c8e7f1ef90a8615091c883f3235c4708cc103f22faa470c1ff03e62fd246bcc1519be07c468a431f822a0b6c3fe831e91ab1a6c3a38f08918313e490545c5892a171474e48b184fe168c3634893865a0cac64848918a4643d2338c6810ce1223e2fc8868911b13d41f8471989ea0fb2103c55f040e1c62445c6e10dc639bc844488999220c9c69f48879b0e324a148cd73052235a2442c17302ea089a148c2911a2521ee2198f6d20e51ce692e8738890b0be424248779b8e1bc239dc49d0e7521b6004806c90cb381c90f8962908b15040d180e88fc339c435c91b28e7316d42b189f48df300f40c6464596061802186c27d0f4505462349056817344840554093812619cc4fc8151061a03941fd827d227e02e437c895f0c8a0c044f0873913f2) (ReplayFast.packedGroup 6 0x58422c806b07060c6c0b384ed0a0604741638601013215b43e6810103e60a6414e8163186625ec5b241618e361d5418d816107f112c63e98a1087f3059c77f875909da041428182d5026a00dc08080f302520344064829b12ee0c541fc8ca301a2040405591451c860134112822d03c218cc291852f0d3a15c47c843f99dfe02ac28190cb0032077c03b83f9162e0fcc2fb8b4b0156140c66085c487f3125434e869909ae307c8ec8cda853703cc080803701561a7c1fd83f905360a8c6518020854701343098830853700dc8658cfb043a01dc87e8613040b135c33791d6826b059c77f80ab09da1d6408285031c4e04d418a84cf023604648659145040a452c42087810d563412102c4ed026a134c77f80ab020a451410283f300760db475c85230a4a0134319822c840b08142f290f3045507c64b98761102d0586790811d058e02ac27681050a06024c3e6816105320a6c15181f103e50a8e01b81710ada25fc03184b083e30f8410384d716b62c8c0f88b5082c31d544bc82c7012604140b38eff12960adc18d8f21023a25ec54287cd09da140c4dd8b6507c2081c26b82a302c126ee2e98d4492ff37348d683f292f70b8c170896092f30b1c08e81671dfe1d5418d8105056e27e41ed894b8d3e0394713827d006e3d521edc97b07b629aa4a2c0e108d2032425186b31c551ed63da832090f318bc8464817928a288a38ec42b1c4913f63659069102d0fe64a5905285cf438c0f9415f822a13f2082c1670e9205a40828755146604140b4871d02be0fe47bd82b705a60b1c51a8a3705ce28ac4ac88331cb23e7c5024817a61a138c52443f9820a05a43aa8a33020a05a40af84ed0eaa140c40b82cb0a3628dc51a8417201e0fe240bc1690e9e0b520afc74910f205a40af8105102d21e63a781690eaa041438e8601138a2b3c645471d82d2057c08287490e3a09bc7c98817858e09bc7e589ba8e3b05a4082875514661d3c0b48755020a1d24276851b082e48dc2818a37146a0fe64e285d305aa047415b83f915d6322a1fcc6cb0ba62a048808815102e1f5472c8e3b0e3a4c3424584ab09c60fe4568464b945a1b2c54488151cb2366c54e808d12f11826304852082bf1d240af81050eaa07fe0b48a3282bf07fc3c6897f03fe045c0af84ed026a1af43a78169020a140c3258ed1091e0a0c06780c91f6208740b881b710f107fe3a781fe9757133c70b45c58b8a089a540c60b145907fe0b3810502d225fc0ff82c704fa26ea4dac94f21ae26d24ddc315131e320a0a4ca2f142e28145148a2d094e04540a441ff820a05a44bf87550d7a1acc0b384ed0a0607fc80f82d5023a04d48ed8db50506411c4d181b724b22cb45f741ff85aa13b408e8135138a140c067828301ea49bc4dd904703e605d40f38f17150230f45e981ff18612a0693789c50426385c0db8cd916e525fe5d5897e931f151c4c78a8097572eac8ba80a917f52bae2318cec92ff13b4575851a8a8f151c4bf4aeb882e461a4bfc97f12f120d62e9923f028612bc41a48a984fa3bea082c31b11521d2415b897515d6289c0b3810495d704545f5893314290416082874911521d54276851b082e0adc1638aeb2466296c6da934714292bae53689d50ba61bb4528860101062f820b1c2a302c52a5608e84ed0a06110c1e18f0b07da19141a285391b2922a618d893311512a26305842b220125662e8898a9267059c6da48a992660b1c08e81050dda1d5427682b712b22a145449147246e180483688a918fa17cc547ca07141232a45064a89858e047427686ed0a060adc28b85f31136270444b8d950c0208fc5044a858be628424acc6cb12b228444b892f114ad24ce18d810502ce36d449982b712b248dc53a896312c22a144b44a759e2629d2542d1431c662c3253ac5f3140525664ac85f312c125664ae85f3141525264b5895912d125164b1895d143924ce3aa81671b6a284418d87d29153452c06886b902191f4e4b88f2514450c7618482b4820b1d3c2768f150eaa1f4c0828ed1091e033c06488a9063a25247d8431d9e2a13b476888a9020a03240678167091e3e4c7908417128a021c16b826f056e0c743d78aeb1f62027c4994945820a0324067848f128a3ec23e9c7551e2a29ac53781671b6a0adc53a811d058e27e44bd83db92e60f6c1908e4b0f5d0f6e1ed92430fa525ee17082e312f50f6e790841702ce2574547844708862a148558a89152a020c2ea83da94eb059c6da897319be1d8453a4d9b88562baa6cbc1ed05a936561e18f0b07da2cac80f86450aba31dc2dd84931e5108fe21b85d5047d36365ff80a9175d2f062728a4888e7138c2394bbf81522f4a12ccbbf1781095e12b82589b17127485a488b8c6202ac0ba888a9afb13e408c84d6928f38844a34bc19afa2f041c68d749b0f00e46fd4d7f89ee42ca6b6c117226d31a61a3834918d11016004823680f7101403d4d6989f23eea6a1d12f2182474a69bc4f7254134c62d385a500d915be206856f06f63ffa689ceb51a25343e2ad8e3699af045c8974c0f99ae343c0f88c0e835f06bc6734cf38706117a678c039235133263568f011a0906be0d78cc899b3174c4dc467d898219f266ac4c11ee932ee2618fbc978700f409941bb89ee3b020dac1bb036a35b40d68cd8977f2f0c6bb838f177d2f0e1c383891785)) (q (ReplayFast.packedGroup 6 0x109c65c8324863f137c15d831e860f19cc3778306950b0e8425146a981a204da14bc6a90a5e09ac134829723ad1f0e5608d648c7b18f46a78d590c72356a31ec7c30c7a18ec6b047c38f863542540c2b9134111b60fa8c5b08da33fa53ac3c507e127ee1008d628b1f163c5f14915853a3b0a069c0d3242d21de42a8859004120ae25f924e8c171074415860b102a18fa422c599262508e655c8ea704711e4634e8b7a846b059411a44ad899a131c2b98ef4867b10f46ab43339dea4242167c4ad153108d611a82cf05020cf217ac69f05ea054478242cd8f22211211ac165046a0b344fd423582d221dc11a8a0f046a0ccc1668281122a2a14508491592c2120448a8a02866708d453a8a14846b08d45338877046a0ccc4b786cb059a326417781dd20f608bc5994333846a29d4534423590ee0ccc11a897286670b341408a8510ee2a0411a81650d961a5c26f82cd05020ccc16b8f9f109239fc42a885912e210fc688901312ce25b44ddc9bb1c212a0611a8a75059a0a047bb8974846b08d448a8a75150108d61668281046a2a160b29132846b245453a84df059a0a040b2833305ae08d45428ffb1cba2adc4094a8594c6453c51349158502059448a4a8199be29ba53ac2cd05f921de16682811eed0abe2e88877213d08d616680d1218907962cc931c82472e3c3624121824637440908021055e08d40f249fd80c62f5a17ec28105f927ee140919693f31b9409082b08bc7178c6d68e9d153526ee0689039229a372a202c4051d9d26e668b8d6a8987134c26183ec931f2eec5808cd283c70f9410741238246005c0f1497fa42a4c7c01e820892b302f44c1486f90de25621f5c3ff07d51d264b189610e9225d2436c01110d925ee5368e4b1421201e4038a5692f349a4288495f938242644ea494ba23a1cf23f4c09d0fd1252692e8cf10219251614187c68fd30df43f4492b80c2308a494c42915a9244635e81b6921b143421c858924d123f64498b3a91af00e456247c38c6e354a0f1c1e30f8521be2198b589083067410a8cae9057107474241f1883e07c240bc2db25091fc68e8886e8db711a46be44a184fa30ca24dc49b0941183e36d860e89df14b427747e18a0a31ca2e6cc4f0b991f4e2c98c1884c709dc13147cd861e1f8216ec2dd10551f1e3a6895e8f6b1a7476d478d8d3a33423c0c09922f11d9e04f80ab1f611ba63748fee8eb341948e381fc8adb0b8c2b6451385c6144a3a4cf3b1dc91cee4fd90e913f9198666989291235192e4958cd28b8b20cc46b883a8adb0c84289c7af0fe2378472c84af095a446227ec673094a12c2102c619040a1162258c4df1829116626f8f81210d0c461888ed087f3019c02143db920a371c48284350fee1eb491043738c420dcc1e184450ade17a433043938ec632da1b9c61f0e76404214dc63123e5052660681491ac507c604692eb0ed6477a0b0cbcd171a0f545e8414987aa353209ac69f01ca09f413441058d3e039413e82310602144c1354099813243fa080c977131d02663a4813521f23c840b38135013213b43ac81050a060adc14d87550e9e058422c81f1020228dc5158a3512ca28cc4ac88331cb205220b0c74f0eaa0a6c0b38f21026a02642768759020a140c15b806900ca451c1d783a501560dcc16a8161146e28ac4c7839323de28cc4ac8a811e1d0e4e5528ae715be2b5c0af898c86e702ac2478ed1128a088c7d8852b0a7224342fd8248853704d404c87590eaa0b2c16389c5159e28ac30091cc82933a8c50241359e2a1d543ac874f07b604fc0a48f2102ce03448558443023a04d416a414987b604fc3a7809909da1d640828f2102ce1134221837305aa0e4c09480c90536052451b429b88861134281829a87271d3c3ac837305aa1d541ed8f21088604fc09a43738eb202643aa874f07b628cc08282c7138a0fe451b8f2108860e4c1b943f99e4211340b3894b02090e4e09f864a86e73c8422180ab089a105c0b384ed00ba244456f8ac715ae129c046860b06e61d9c6cd85890f8e20544dc83930c86019c031834b0b9e3ae47ea8e4287b71d6404c83cb86362592151c4e317810a668ae90d31a49058e165897281331d2404c416181ca0fec713827d1b96058a04cc31b02c2059c790809909da041428182b712ea289c08a82db17d648d450a8a5b088e0402102cbf1106507c6729848e82c31d5416582c71e42105c04c8a6d13aa29bc2e981610c0246220b0c0990eaa1e344ba82cb058e3c8420b8167020a017415b8a951dfe296c04687b505be252c50a40998e9e0262062c1df00f9026618d80c50a0604143ac84ed0e36059c04c914702020c5438d89771905040634f80e507f6389c13e82a3079604a487290fd02a20812062c16709da02648a392370eaa0c6c7908105056e047416390ab0c0221bc062809307b62a142e984fd106639648a18a8e818b0264082816709da451c4a540998eb21d5418d8f21020a140c15b80ab02c2116403283af074a0264062810101e604a416a816303e212c453a894882c71a7c1fd86c30946390c40484cb0c2630cc10e90da818b026479081050eaa058422c83ab18220e941d7806500d20e0c05587590e360c6c0b385031c4e25dc18a80c51f7e1b0c47e81671d71031607d86b30d72128c5c0815116722dfc5bc86670189026679081050eaa) (ReplayFast.packedGroup 6 0xf6c0eb88cd02f345bc00140b98a520d140b38c11012602ac282910d069214dc27b912307da11142fe80b9058e075c45340b9812614dc294816709ee448c0558349068a0fb422285fd017222f44ac88588173059c27b80ab06920d141f6841718221414886817905ae02e20bcc0ab0a0a44340bc810122761a6c31880f120121cf20bcc34502ce30440558505221a02e60eb81788127059c0558505221a0d140068349003e006c294801509f202e41b28093040a040418a8719206e448c22088ef0006063c87182ed181e0ae445142ed815614141a4846505d909d61698002812702ac1b281670a0a443404982f705a6105c27c834518220d2423282fd024a09d217ec0b909f204ec087810105f322f444d88b510ea216213ac27509ad0bde0068529031e005400f80b9003600348718003015614141a4846503e61d64176c1270e01024e055800d0a6e14a463489f50126086c3118003031e17fc0f942d583fa000a157c8510417082c0014277862a1d6c0808ca684eb1b6444d88b510b222f47fb88cc841b0afc2f942059216021443041d7913622d442c88bd107e228a0e5cff711e905e6485886111a6242455088ec82ab003400f853f0ece123a049c345182208d430380ab0c62102c79088bd116a229c46689e910b100ce10681790007000c049803313aa21fc441831b12a605544e08c85138a072c1658489138620fc4e641cb80660c6c4a981551382000c4ea887f110632144e282df056e024c4e982d509be3bf446d89d082ab05544e980031e8e27520aac0330636254c00189d501261bb426f81cb05aa491490989d10c0e075c05e89c902aa2fdc79741d78066000c4ea86ed03960b5413e80e50d4e0c1413589ed1cf2024c28388831c4e3afc05f89cd0fda19cc36192e90c5a16845a08930839705943a5848482bb09ec0e540338636254c0eb815d006608144e18093006605740eb820504ea273426d869b0dca202c31689ca84eb13cc068900d13850816049828504ea273427980892296274c4db867309be081213ac2db0126453c4e041d780660bf44e2415d8066057413e81d7138a1a6c13a873f136e0c1490991c101ca1fba13ac1d7138a141c3ff89b709f23e9c4748d0f0b760fec8868791128d0576019815d138a075e17c82770e960cd20aec03312a6039413e89e50d36024c4e88d3f0e7e274c26f842111b6270c16b92130fde47020aac093120a40f44f8408f823a02f489840898db21cfc50040458c0e11d2019c9d50007011400189cd14f601140198003139a1c6c4e0877d126d01164e280450112000c4e684f30126452c06884890ce6274c58a8e49021e4102044c03312a602244e9800309122732044c08902ca2712044c093000627342798b15021e452c0688673255a3922022c9530067045c00189cd02b642aa001c31b12a6024c26d8ffb1386024c25284db02aa271428887f70b2227a404480030d961b4436789d31e3e02fc3f684710ce60d042a68e970e9a21f433c89d10c12208a001c093094a136c84c89c1000605544e282e30126129426d85110fea396438f86930d2a1a443fb8e3b1ff60224440827d00660adc16589d30cee1bdc0eb830118f60394625403382aa09f44e280890602325a001c155138a0b8c04984a509b614443fa8e590e3e1a4c34a848b1272044408987f90f961fdc71d8591052a27a40448ddf08de02fc0198f1f13a61bc443e85b10a960d042528003011e1fac02288110c2218e431b82af07321eaa044c155138a024c25284db0a221fd40ae808905da09d44f48ffb052a181c0438b5d09f21a7c13e83fb0d863a644e1808716ba024c08e80bd0596230444885531d510bb60ad82ed12a50bbe18083ff1d510bb604984a509b614443fb85910ce6377c05f80891ff6483c4e14089812605544e289d302ba129426d85110fea1c6c285808904ea0b8c4f48ffb052a099430380870d222d744e1827d16be0ff418086c30eb616742e6427582b6254a044c9d302b619cc4a98093094a136c28887f70b2211bc3658e3b0de2152c1a08ddf006605544e287f505c627a414a8b1504ca16c4044808b02221a54349887d000505760ad871b0126129426d895f12a505560b28155138e057413a80e5020e3aec177809309b621fc4418e431ff6270c16282ed03ce42c2157c4a509b60aba177c15d05ee254a0aec9c10126129426d909912a60bc44e0815d01263fdc75e895682bb2704613809282ab024c26d815d0a1a1fd472c89cf02aa270c77289c082ab024c26d815d0a1a1fd472c82c513ba0bbc8e1899d02aa3a8c178895a82ab0b140ae809309b614343fa89cf05de1f5440087712386267408e87f90f96378421c84a502aa2554393890d1256181c1a689d682ab057404989cf05de04740aa8c57010e2b244ec49dd9996274a4e7c9cf04ee3ab24ebc589012610e403090210732021c1b89131105610544f749cf85ee273c4a9495b8126136c28687fb10361fe43e584390c6a0e0c252850b0b1224ac480834b069a173c4ad84f72595273e04984db1ff6270a0aec9d1139e024c26d8ffb0876204c049843b070611ac3ab82811966278c0ae8445213a32ac1a6885d13ad05760ae89dc93c73ac416b833a939f3af44a94093939e024c4f14a8f89da026484a462f8c5e30a2049c093139d2446488898e864b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3472143df801a38821eec00d10090d260068eb4868f00347484345801a37aa194c00d1b950c760068dd0860b00346e942fd801a36b217cc00d0a810086006802085ef04cc8ed8dcd21710bce295924c85e300344fc42e7846a2fcc00141dd83ba000a16ac3830b590a862ad8a90840f08d4173832f040e3a0c2e083290006406c32482d4840f0a8411a8003040e0b9c197901a85db0adc9868e31144d081e1738235065e081a150c2e7046a2cac12185c11e921d2c2e0823509ee0b1437586c3092a126415042e7801a08d45958243000600641738871261e16ec2de85c109de239a173c23505da000c17388e685db08d4121855f0bfa16f42df8b7516ee13dc26b812719210b9e2e08e830d8d0b5648f822685a714d42c0868e858f003419782d106560c9c00c82350e6e37d42e186e10eca22c43b4424387be08d416881cb20da244c11a82d120da358a103c20721f646b2102c243040a107c2148afc848710ac21b843f15f10816583843515f5065604c8e76803b17bc0014019803200744524129823a090a00ec01d040a227c09488c90636215408a8ffb162a136c4618489116504a60ca8205113e04a400e81710a660b1c461831f04de1d1c25c83fb0e7621ca163cee90251081608e820504862322102c01d03fe230c18d885505c6069c33841f982ea05c401941a7856e2382094c129032b0c6c42a4129840a227c0fc82b7032a0afc001801d025214e40ba81710a5625640d341f98396081444f8195003a0c6c42a81f911920b8c43782ad11560ad64ac8002855b137c15641f9823a137c0ba817703f20ad416382d700060ab641a84831ecd090e0ba81770639081618d801d10aa0b6c0ca84df0576055646d8154832b230c094c1290636081400e88c90396120442a412983fe227a044c4f90e7e11ec0448129032908167d3853d0a5608141698aa2840b1cfc0ba817111ce000a0ffc2cb040907e6372928c834f17ec019401d91720264338401983fe0ab4194823505a205d40b980191652089a00cc00d0a7200740ff82ad065a002c00c852b0a7a0ca40d38235000605d40b88177123a33140fc8243112d0ab60b88235000605d447342058dbe4a320ffc235000605d40b89064839707fc0e5897083ff05545328167055a29ac0aa8a6503fe00340aa8a6509da16cc1028317027e026428188bf22d60b5451183150576389c34f8933168e20c472142d582aa2a3c53242ad82aa3904532420582aa299410282ad1c8229aa156c205055a0b8c0aa8a650132326c27682bb212a288a156c15514ca1854536420582aa059c53241d7a2da000a0e5c155078229920cac5070db213e423180890d1223cc3878def05a60d720aac1cb14660c6c4b88155144606542108a6a832b072c519831b12e206545368155144612247308a5f061e33e20e5c00d063625c40ca8a6d117e32120cac15514461b4c08a8195146624e47fd87f509ba136c5268a5f24722394520419582aa288c4cd819502aa288c490928a832b055451190e114d505560aa83170396075c50841559466055452f8195059629ac156820514d90556519848914d6137c156815514d90ab626f850b0a263bac1718a57247e000c4ac8a4d086a241440987f514220a548858301010e181c1564195894a28cc285819514d648ac3fa88010f720814536897b1dd60b8c4f4829514ae48fc303808700060c044ac82ada32245b2102c4db02ab1b9434d8154832b003451988bf0dda08140ca873f05be3a5c49e86810d0e201a102c4f90dbe136c519811d0a1629b47fb8eeb05c6368c4f48a1114ae1fd43fb88010c0e141414a87ad0ee2021c180917d214610440018a4d09960eec041843516ce0f741ec80b10b9e0d2c02e8d41109a2bca0ebcfab1465072e0e58a6b03ae28cc17982f114da25c48008ff714bd075e00688bf063625c416f81d714da122452f893d14ae1cfc7d386251d2d075e18d89711fee122452f41cb89be081451981cb14da0c6c34b82e112e209940eb8ff7095210d452f8a4124722932102c2f112e238b45368e5d0efa297a0ebc1cb102629b20e5c6e5063625c478a8a650d36137c0aac62d1016295a086c00d02ea40a2085c80923ae19bc38b40b9823644ba055c00d01320ab409980cf1b95024e1638002803f32b45ec401b846a000c05c8940802b0e1c5e5400d801a14dc294809302aa08d4001818f002a1d441688d430b1d00562948155046a0034049818f068a304414080ab0a0a14dc29d80150d1e1fcc085801b02463b646988e830396442200dc2350006003429b801f003614a400a87570bfa0b5416282e6821714a429d834518221a3c3f98235001a063c14080ab0a0a14dc086810b1f2e3b6436187571d06072e16a82c50dd61ad20aac1cb015614148868345182205541768f15114e081449f81d685db23341a28c110396024c0aa80ab0a0a4434176809909da0ab484a810f224a226c54c885885db22f4462889b116a397442c42ad81323dfa0e5c155015614148868093218239041a290bd06ca0404466800d003e006c00a81cb11be216c46e90d9119d072e006801f0036005443b82ad039623da156c0dd0d2e02ac1a48347022a0ab420b82f88127056c0b2809281730cbc3304093815614148868167068a304404980b9040b22f4462889b116a22b442c88a71fee) (ReplayFast.packedGroup 6 0x25bc4b984df00320f6c4b484f70a6225b42318c11247218346ec834b12ce189402e8e8912d514c604c896f003e099404481a71b2e25cc15b84a51b4612c43fd86cb103609d44ba41a784ca2594049853112ea455c04c896f0112069c4b945318126007c29889e5039514c604c896f04ca259400f86a712c60394044897309be006415b84b311b610fc81e826f05ae1fdc3fc87a304d638ec3e581510332421c4a68673229625b436184a5205616141b8929f12f2259c303853e84eb49142a0921284cb02244b9801f013225bc1628963046a29ec0b2896d094a4af442e81ca81130b444b282cb04ca25d48ab896304ea02644b792850f6e39fc244808884cb0b2c00f873f0e15058e4b191572509007e00f80190a62058c132914b1822158434d86890d0632546cb426582c614c44b2801f12c202644b7896d1b4620043fd87b9103609944b98d97247e4abc16b8271129a1a6c25c8fcf0a83072c3038b4484cb259400f82cb12c6219494241638a6225944b0809912de25d434b82e10a8225b425284db04ca058c3a4454192c214c44b282e1013225bc15b914b0ce6391c24489728a632584168897302aa25d4298809912de137c15b82c52296258c83386730b8a421a298c09912de0b444b984df12da1294162874882ab00642a0401f92c202644b782b7046a259413a809312e6258c43284df003e25a429889750baa1fdc4008e3b0f72421c339809912de1a6c26f82b70b7209bc360874702a9175604c896f0baa25b491c88e512cd175604c8da312dd14c604c896f09be0adc8a18e45109219cc73f914b0113368c4b6401f846a259413a897312c20f3c044801f0fea250c4ba401f813225bc4b484dd00320adc00f8275012625cc4b180890fee38ec84390730ce6072c34d87470d7e152c360861f0fa5022604c890512dd007e462896910aa02644b781cb0866175400f8fa70112181c4b685310c85007e34d89731b2e007c316896a803f02644b784332652181c00f910108fe3e3c40a485590aa4c02462caf7048505ee36f82cb121d009e013817a918730ec0518c02917f157c27848bd8c4e0fca0c7c5630d721adc0e88039031d22e62af82f6832f191c5fb8196916b17fc6ee48b38b060be2458c117226106ce0d98ce68e4f1a6434e841105fa1c5a385c47704fa03945af82750e161c9c09581090392192a393c27516be1c2c39348099cfa20245af47278d3e09f40728b5f1c4e20243e684a104d208440f941958e9e06520f6c1ed0e4d0bde0f68dfe85e707b417940c583da0bda001c0c500051d660f687588e031c0400141218242000a456d07b000522ae4bf800283c7078c001418783da061a11ac2350005229e0f6901e914b07b46a148a383da2caa44fc1ed1259197632e80029137370c00146278c4e000a44bc1ed1899047e08f80029123420c001488f969e000a131c1ed04c5220e0f6891e9103223c001407983da01e243fc1ed1d0519160f6864490fb07b48e3487583da445a2eec5dd000521ce0f6926e90e307b46f6486f83da314a05ac1ed016919260f6864890c32c94001485b9f5a000a164c2c9000521660f68e3490ab07b473c48519306000a2e4c1ed0b9121065548002907f2b8c0014837a342000a417c1ed262120b60f6906080e301c40014823a67e000a40ed3390005204690a80028b5316a4001459f83da167a406d2a30005201e0f691da900b410c00147ff83da45a23f9c1ed21d506960d280028fdf437400147eb83da41b23f0c1ed21491f360f690628c0707b46f2460183da378a2fecdc100050bf617e80028bcb179400141838306000a0c7c1ed031d080e101800283c3078400141df83be000a0c4c1ed0311062e0f6818a8be317c400145f983da18022fbc1ed0c0507ae0f681ea841f083c00145f58bee000a2f5c5f5000506160c280028bc717ac00142098412000a278c1ed0bf90fd647d800286bb17e40014195905a139c04c847b0d1242f427883f5032a1c4401f86dd07ca3f842f1835c86670ccc00143f581322e7c346912a84c30fd413080028bdf12146f4447989e60c3c23c8de90ac217bc34183ea8f8f484400147ab901a000a3c8c2b915791df618091b48ecf033c06487668edf034409947698bfe1b0a3b2cc5b03ea2f6a181c2351be60c0a39dcbf903ea33da393d1c713e51c7e5c481f5174111b627c871686070b4411a90a508da0c0c157446d846a429446042ef9a1234f4236882e801b0034177470f801a26ea256c00d09590cce00683328e03003461542cd801a0b322f1c00d0bc5048600681208da300348cf43eb801a0faa367c00d12891ad600688408533003414c4373801a0dca352c00d1a2515be006856e8cef003469b4671801a1a92330c00d1a5903ae00680ea8c9f003463b461d801a1872313c00d183d189600687e08c2f00345774615801a2492304c00d0f8d17fe0068e9c8bdf00343e645df801a20da2eec00d0bbd17360068eee8b87003448c45b3801a185a2d1c00d191d163e00690ba8aff003483b454b801a1dba2a0c00d1909054e00681528a7f0034667453d801a193a29dc00d122d14de0068a9e8a6700342bf4529801a1772277c00d1d5512660068f06891700347c54485801a45fa238c00d103911be00685a288cb00343134439801a3f8a20fc00d1e2d10460068ef487f7)) (q (ReplayFast.packedGroup 6 0x484c7308c4b1106069e32481f2820f026400d801f14620c6c4b782b70126041a0c6c0990036007c518831b12de0adc41a8a670596041a000c0990036007c518831b01d225bc15b8001141e2fd416f80dd0b4e072c0d380990036007c518831b12de0adc083cabd1441000600d809901d209bc072869f0002169c2d289ad020e04ac0678fcb20a634c48c9818d009e09a459e88630945041e00085a70b4a164c0aa869f01ca11ac074826f0212072485b80e904de006c04c8109135a28fc59b8b3518aa318462f8831094606b41a6838118b2292c10e821f1b790006072824108d603a41378233020e0424097805d039242dc103824304c606ac0e1827318aa000462c42638b5a2cdc59a8572848703a413780e502120e9c59b8b35200508ce04c801b039611ac074826f003204ac0988fcb00ba42dc103823300ca0ebc1fd8f53149610dc407423381d209bc0958fcb0392090411981ab038630b2119c0e904de04ac7e580e50b5a413414b42078396161400d80990b42154c51f92cb0f92292a074c01b01320c6c4b7801f14620adc0748a2105b604541038e1b141d081e00d8099063625bc0748a21022a007c51882db056e039434f827d040e29a491a8a550c620c3c91d82330e79081e00d809901d2288418d896f003e28c415b82db1d3503a600d809901d2039434f827d1896007c5188093063625bc00c830113da081c1718a6907d621ac414420781d20c0413e8d2881d3026400d801f14620b2c533831b12de283c16f820703963bf407442078036026418d896f141e037400f8a3105be0b2c5338093056e20d20d3c2cb012620d453340e994d21b2c07441558036026418d896f003e28c417182db14d2491451040f98fce134463f40e98036026400f8a31056e38045344089986e028c5ff401f8132006c0aa82d101d2299a00dc08901f2007c1038a3509be006c28a89051b4628a45159239145d006e00d801f01f2024c1038a3509be069c51b82b70fea1fdc7258e3b140a4c3418085d9145602f43b1829d0941081e165801a834f006c77e81cb003e03e434d801b01260b2c51a93290c5a181c0ab8a2c81f30b1400d40e9846a0b4415b81cb0ba623f4103891a8037007c0748089003603e40d38a2f003e28dc24490e11469069e26d801f003603e451b80891ff603a207cc01b011203a400f82b70d3603e43a3873f039628d40d38a2f094a21ec51584f7003e28bc252846109be0adc915845925761fd433985cf1bc23f6c7c683bb140a0fc41f9827d01ca105c1a586c31e6a42dc7e641a789be0adc8a58673210e100441d40f9803603a404481a70d36045400f82b717ce28141728f8d1e6e1dec6f08a2f1c761fd407c81cb1dda452c51a8673152503e634d80190b9628a47588a2d234618c407c85c30e69069e00d8089003e069c730836505ae3ac451641a780360224074801f146a007c5f38a05034e137c34d801f22c21cd4318880b1459069e172801f01a2453c517401b80362bdc00d8757046a0b440748089003e090c193832b034e192c4738d0f0b8202142fb41a7846a098c0d38d468487006c3ab8c90834f0b941748a148037090c16882b7034e006c47e820680371d2c27b801b058e09920d3c2d10112224c10381a7048613dc00f808504cb08d400d839304631efc30083f2834f0b441968207065e090c27b823500361efc42140e9803e285c07481cb02ab1d5c15b81650502222419d40e9803e285c11a82d1011228940748a270d96137c2e982ed106620ec41c8e591cfe206c2868a191ca2280c07282f515122872074c01f02aa285a022c6210b45007e0228265034e007c00c82b701d204542108abd06421d845f580d70ffa29bc50986050287034423c40e984ca03a45128045034e007c15b83210a2629bc34d862d1d622962074c045056e0c843db8e7f034e007c91584a90906368c26f8045056e1084470832102861ec425b8e3b0dea19cc8a58a1f14c628f404988d5055a072a022c1a70462219413e81a7003e08c4939886505ae011431888d10dc21a7c074819904671b84266869f061a03948158db723ae3c144368fa0808b069c1188865003e49cc4f281cb04ca0b6c51284df0d3e0b5c15b8a1d084e3d643fb8e3b0466011446884c10d92134437086e30dea1bdc16686730b9e174450d83f30aae1b0a119c265144a0adc1378324808b08c40d3801f05b6011450e4231834e007c17182df04ca024c1188a1514261a6c77e93290c5a072c3038157141508c604981a7003e0b8c16b8265062e026434f823314de08c413e80e518960ff43fb8e3b04ea19cc36086c310e21d6c32981f287fb368c7ac8a631d7e02f421a8a5084eb09945378093034e007c15b86f3231e1d8c05e8a508467024c77e81cb0d3e4ca4303862d04ca069c00f801904620c3413e80e5122a08cc1f5886b04ea137c0ab89a9121a28ec2d08e290d160a840f9427588ea2962132c2cb034e007c13282d71cc249ca132c4890596069c00f82b706421ebc3db85131bc239fc6d18a1f14c63e3439f870b1419069e09f80898636007e04c896f04ca25942988673229625b4252801f0d3e09f43618b5f0112069c6cb83fd01ca25cc26f8019056e0f6c7b38da312d20b5c3fd826b10361e3413a875b0b3a1872298c01f01ca099404481a71b2e09f44b2811d0132) (ReplayFast.packedGroup 6 0x23408781dd14aa188c1148191033a0934104822f030a0c1213dc0e90b4e09ec71480e90b4e09ec7fc81851e1a00e400c8001003a0bd499089e105da13cc10190f101a20d1217ac1990cd604d2176c0e90b4e09ec7fc81850032000400e8f0d033201144918a6914ce0c6c4b7932113c2197c17687c714420aec3d4822f02690bb627988610fe23042074c045124629a400c8001003a299c18d896f05c626b47898a2103ba0a6c50783010f8e1fbc5b286e701ca03a4105429b85c6392c3d79304803b13e43a6801d0e221c5434386810dba185429d4273826621cc12f4045808a000400c874704e60a6c87f8a6684e7011400c827304de0bb417a85a713ca2fd217ac27304de3ea2176c7470d3613b47a0853d0d8909ce4f2804506363c544b78a0f0ef23bf451041db857e0ae451240459cf6142c0224111896a04440ed8081069e0f620edc9352481054e2e885b10bae463430840f989f21b6439f84650e25011600c8ee903b6054c4f282ed1dfa03e450e831f04de011207cc0191dd2076c4f28efd0e8e1a6c73686e107ba1b8c432861f01f209cc6fa8417088a3d6440087b9247e187c33285e30bba0dec398821d0d490bb677e88651d61054e3a38ee90032000431093011dfa054c26086e120b2327c02284b90a96040c4a6873916050a6e27c849883b725cc0ed8a590c3e00643a380f90616290c51284a904e611145278a770fea0a6c6f08e87142509ce63f84d10e8e187c32d840d1b1609ca0edc1db149e188400c8efd0e8e27940a98a251426197406e879083b702340ed834324da28949228a1285a748ac7be84831e850b46254842c859b00643b442cb8a4a0b4a163c43d12550b1656e82a081df03bc3be40ab82ce02aa04bc0351f71000e04b8002856f13cc35442ad90b208d2150d06504110a7612a866c852f0ca409c428382ee19ac17c42758652135a139c56f0ce109ae3408687041d067e30d819e841f1734208871483fb07f4107426983ba00ca133c2af100e4192132c4e71e81098e024810c831b321c5f48c2082ab050c5d9818d1721050e0aa814284bf2f7c64081fb18d5067e1bd8595033d090e43e820284670d741f742078b024c820f9c84507bd076e6f087f50efe1f6c8d7847f1e45070e14186c2834f0d1c39e418d814a2e220aac0a71185050e5df8c3a82631c940de8cc6825f033c1fd88310b1d04ae3c981da824f141491341138d42189a083c3e71c9903a62f187b30bb9024e06d80930c81036e21b81ca8127036c049929d087e2b32049c0931251036e0e58acb253a024a060c3492651024e21f842b15a500be0418ee2803f1ebc3d88de11cb238ec727838480371a6c7e740018032026400d801f14620c6c4b780e9005e283c5fa82df01ba024c0e580010b66299a000c099003603a41378001003e0c6c4b7802f141e037451882df0126072c7d48a69056e17ca049c18d020d00be000809900360c6c074826f12de0adc072869f08ee38a4339870514ce030401781cb1f5229a406d8e27025e024c3d086f30956138c27285cf14ba292c0699239253228fc7aa8a551442249c0468f6b1ea1024e04c801b01d209bc000801f018200bc0e58fa914d2055423b8e290e0a299c518831b12de20cc41e857d0f72288491f809281b7026400d80e904de0004060802f03963ea4534815508ee38a43828a670ce60adc05f80d114ba138c243847281830394074826f21ee36d2017c00100360264074826f1c52036c095802f207626b44a4893a805f026400d801f01b604c405f80e904de039434f80011c5211dc38286350eb6141c01780c114ba299c33982b7147e044c70585cf0f75036e00d809901d209bc072869f000238a423b8705003e18d43ad8507005e030452e8a671c4e049c09780db0226156c150884f261e12841348df10cd2097a089c099003628fc21e86352596292c22f8d8e81b7026400d801f1c4e04bc074826f01ca1a7c0008e2908ee1c1431a875b0a0e00bc0608a671ce6156c06d84cb07e6292c2e88b7281b7006c04c80e904de039434f80011c5211dc382801f0c6a1d6c283802f0182017418d896f20563c141b883a514aa0fbc046871d1496324c3b540c18ac22c5c4758a84805f000404c8477003e03a41378e290e0a1d6c07280190285000604c801b003e28c418d80e904de25bc15b85850002297460880d1069600bc0e581c301ae120c24680dd0212283c02e83ad034e0e5c51f402f8036026400f8a31000229748a586ad0912299c34180d109e60c6c074826f12de00642d385a507ba2fd453480e51e2604240698f55144100062c280990036007c518831b01d209bc4b7846b000202fc0f981cb0b4e16944d68bf5147e0394713815500c2129c0848127025e072485b802f01821f6452a810701b6292c218834d01060e6c3b68ee281b7006481b85291b2d030604c801b003e28c418d896f117622dc15b80db01b203043b989350eba044c84541f3800202fc23580990036007c518831b01d209bc4b788bb116e0adc0e180d701b6037406c8109141e072485b802f01821dcc49a875d0226422c0d3c69f039203a4137801b01320c6c4b7801f14620b5c17182db04ce29a4510829d242639840d38092838703a4137801b01320c6c4b7801f1462041c0c682d705be0b8c16d8a0f14d22884072869f04d6))) (q (q (ReplayFast.packedGroup 6 0x483c48780cf01e203240f3819f004245644b341a1801a00042f6874d1cae1c8c388419f82a60c6c048801f11ca20043b880b11dc601744a682790332167a0a9c00d005f000400c801c801b0c6c017897302a625a402289750d96024400f80010032039413e819f023a207400682bf0b3a07c471484fd12d9067e4b9804512ea007c82c915711c1054e18d8045005e25d44b9801f09be24141ed87f50fee396471d819f07ee054c048801f0c460c043e38837113613440cc808711c62534287896682a725cc36584df10a6215c82c9157261a3cc439086930d2a054a0cfc01f120a20043dc87f5063600bc4b983db086a01144ba86cb012200044b58ee70c0e061482c915706410616180889b106e06640d0883f014100be048869f003e0114000802f14de06143fa87d5033e29441ed820d14b61f1423a808d05ae49cc30392030fde075c10488ac841b007c022819f14a20f6c21a818510021dc42108a270122011410687c7148a1344471420d81220114311830103ba08ac41b8087033240844d84209906e0dc4266825d0945067e022801f030a20043b887f50faa37840488209148a10ec0cf844514b60a7c589808d24e6035c8108a8d1361067e00f80450412291421d818510021ee43fa8001033e210415f923f193a02f49394209808a007c0c287f5089e4aa40cfc00114b6016421487c5193a49cc15f82b4830b24144728da314a2291491c8a62805f024434f801f00323bac0c28a590a0a00bc48288e51b46293c5218a61089e14ca017c01f1dd6061452c80910fea20042be829522161dc451280870c0e3c7479e9149113626bc5278a43154e00ba0c2c01f09be3fec28982e3247e3bac0488185120a23941698087185e0ad444d8623148d061600f8b15096a137c7fd82e30b8a1b2c04887f50fee396414a910b0f5a3cc404386070d261a5444d8a1d11422274420914914362a9c50c81530de20f5c339834b069a426c50f411f94b20aec50e411186323502074c74d188e067c1354091803e011400080e9030a02440888a15112a22645068a130d9612946d187f71c7608245048435041e0fdc311811f131612c42e78675041a0d9c503834d1aea35ec6bc865902a615ac6bb420d8b4a466208fc20f008a007c07480910222284c104820d141228346d187f70b221eb450a86050c46047c50385a51c46112471f88690cbd047e15d8a03086a00046d7847d069a02fc37783d7201212d408f8b1512c1083e00f80450222083c50a4209803e01140888a150412083e5058eeb05e9082600f804501d204445098a1510820afc2b689f712c10446022801f0122044418d820909521294531896d147a3bac14d85a5089e294c39989aa8413007c07480910c0a144440087b90fea396418d8111008a007c074809104120bb48a1923f108208e2088c045003e03a4048831b041e298c5378a5112ea08e42528da3041a0b7c06e84fb0fea1fdc9828de10f5a26c4088903f1885083e18d801f01d2083c134824c8123007c02280e900020c6c048830b142a29144ba88e50fea378413d8da486170c6c00f8001049a09a45098b1504f7043c90d42698a260b8c7928e4b0fea24144728a431472286491f82b4849b25844b9896705c22f92048c31b030a007c02280e90002006491c870f012208e410789611dd6282a11cca1512ea296c16f8eb0812316942828375089238fc04880f71169083e00f90970636083c52787e312e5083e170801f228621244258e7f0f7225f44829305148e40fc4d3418583e2007c02280e9030a12a42528a3d14c62834530831b05c21b2c4b68eb11eb64674529418581d2007c3028527008a14443fa87f7100237843d685911c761ee4107827b030a19cc990830b04d208e45318ddf02220932134c0e9003e18140008a130c3209a4501430b84120afc91f92c705da285213dc0e9003e1814288820f0aca07f600081fc8223232c4638e871b4a49b45138111056a294211cc5110fea396484c914304710616074801f0c0a0114288820f10021ee43fa8e590b3a159c185818504f6284c53789eb135d09ee022830d228626c413d9304861b011450a831b12c20b8c79883230d2209bc361430b81d220043dc801f008a082415f923f05da28542b682f586362582176c2e104f70b7c126c31b12e908261048239863625ca107c7f70f5a1fd472c801f008a173c2f485e3041a284c5378a4f1caa10d40418fc4841b0f6c15f8a510be62822104ca1313ce29ba0f8c68b229503a600080190e9a03a429185250bce185a074c019000200743a6800109f2006407482390c1e083c296874d008a0c5c000801906361b3c18a89771ae649e415c8a8112c60a6c50140e98e9a006400084f9003e142c08e8e970d021d1456190790e9a24bc2ed85ff1d2e18541ef86812616278410881910cc6160c63c8456803f01140008019124629a418d896f05c603a400f8a0f01ba08343c88a67144213e4212874d023a1b7c985892f1d2e297452585cf0bce19cc34081f10106083c3a28a550fca186c4818ec9147d007e49180e9008a29a418d896f05c6000400c80e504fa064453386cb057e3c4c91f8a21003e047400686730b3a38a20c8c4f90e9a182480385250a6a083a074c923063625bc0228a690002006400e8a670d9603a413d8a0f1e4a3d6c54c8a21010e) (ReplayFast.packedGroup 6 0x34e21cbc21b055f000415743938002085c1574033800200ca1c2c2851bcd0e061c1928686e715541414085810a11443eb434f80022fca19dc0010f9a1c0c5f941418002050219ac01905f10b9e24a82e68663000423642dd80020f2200ec001003904c609882dc838b07146c3432f865e357a17dc04921ce34520acc509022e0bec0ac432f9ac618dc6b2432d8a5e149c20883f4865734d45b18d3a864f14ac29c85fb03f10c5e18b80aa82d305a405542698ab60c9204cc09909d609a20f2c1e507bd0c962e084f0863f3abc682430d878a3462185c21b1881097e50b82bd1469005600a8bc91b020e346c24015802a2f1c1c78d82802b0e2400a42438d0a1a3417c423584022e220fbcd0103ee34d209ccd0103ea300a00fc001003d011611a8001003e000411a830304be011427b8139212a046c1214303991632041008bde85eb1b942e442ed80723092175c50519790b9e249846711650b8624f849723ea105216ecbbd21922e72169c27d1c510b3e40984af059d0b4608e84f70c9d0b0e2ab8dd6856b01541d184090701038615a85b48053038493b4025804a00a45ee42b58b561dda156c4f707e50a8600681ca83cf197c31e81ca82cf1ae439b82191f4904be448835d19a9042e00c86830d1622d41bf82f8820336ec08540ab89da059c04c9095015609f41e08f15062a04040b38c8281573c5427681671bb6387400c81cb21fe3c8420b80990a06425409c83c1026602ac08784cf023627f475d812f0d3e1ac46b6810103ce0a841568ca10b1226844a68f1313610ab651b89651cea2812150ca29134a28645228a0705760b720f3ca43020232842c489ae82f71acc7cb41418282300a077c30102f6079c34f827d01de0fec907429f8da2469c01040ad815a033c0994195801a0652140c52503d509fe18491c084f71b7c2e441e98df61baa060c17503d2030213cc309023a1ba4060426b89f209a649781ec84cf0b8416f895084bb23043e6920e849b331c7698ce483672eb40d98d2684730aec50c41fb96462d840fd8b508457000464f420f800203e2106c4cf10620ca2104c00110cd07ce26684bd0ac623ac35c871482c70004104816308c63e6426581f3041a083c1ae888c841f1f34433420d8412058c231856511b107ce104846302c61594233868f08c6058c7cc83ab041a05c43df85b5111e07ca106c1630082118c7cc8565099a124c1e683bf076e23ac35c83e51d950826104816308c63e64267913101fe3a2a104c4950d86058c1d484631f3205c423384bd0f7e16d42cd8700837f2c8c5b0820116e5058e25e84cf02c60686000813a82c7124c01e8163099e12f40cfc0fd030b000409c4163876a16ac570413f96b62c8c0fa8b60808b00040b18185027e431c19a8045000e1e6209fc185027e08d40b185c1033e36ac3a88d0e833f04fc3a982e6830b09fc0c2823517e608d40c2833104bd061e80484f9241e04ec2678078830b058c2e082350abe0c0c2fb4163846a000413380012189054e5fd8d2703f6331a0a0cd3503f6333209fc235001a17e2076c1bf01d903a600082a0803f007c64040bd89f204cc37f87cd0e2d02c637e8896815b13dc14b40918abe00f40c540858b82157c2fb40458b820ab200fcc7503ea2f7a006c00d0502007a017c00104bd007e0068235003e00040b28741030d007e00682350002059412f401d9a7e27ec606400d803a0474006801f1456114451884f700020c6c4b280bd0271007600683cb001a285c00f8a2b08a228c40178a3509be00747fd8747146d007e006801d003e1d54518401f801a0f2c26e800d0122281400f8a171ff6279451b401f801a02445028085003e021c8a48a290c4624144008771086a226c78e808300890246006801f010e021400e89050fee1eb43fa8de109ba10d44098f8d146e285c749862d02f228d424e8651205d011677189a2803f00743a689050fea378426e800d008a285c7fd8aaf003d01160068a35120a1fdc3d687f5086a02b4817809102f20c0402240ad823a003404289050ff21f2c3fa8de1000212d41dd814111c6123406e8a2924362814517847d05a209f433985851c5102460428623120a1fdc3d687f5086a0034000902f03ae05e40ee8837098228dc7258a05033222aa042c13f120a1fdc3d687f50faa37840068001145a11d48818607022a285c0178a35058605e40c28045920e28da017c74d003b003400e90ff1461007600680190636259400e8a372046409450b8a051f1a0b946f08eb10fea28b4482837314550076006831b12ca007451a84df0d9600bc02282eb140a3fec50b811d00022bc2022c00d146a137c4b28ffb142e047438d8001194e0214515843510262bc4502402f801a3fec50b82d706023ac45028a2d10263d6c31184170876021c6df8a28803b0034000801909f2126451b831b12ca10945178ff7003a281200fca3713ca281200ec27d03210036048801f008a000400c800d015a00bc212874d003a298c6d188010f72205c513811d06023a5c374861508ed00be056801f0a260034775802f102e0b8c27c809101620c043a68d468163000400c8a1d0e9a03a44378bf2815b0c6c00f804512ea054c0d08969120a20043dc816302a6007c18d81a112d210d4041890510021dc4058805d015a021c00680910002006436f83012182)) (q (ReplayFast.packedGroup 6 0x24608e811b0266144429e809103160a0415746178d3616b212fc471194909661dc8259011d076e0ed825e8c2b0b0404b46118dbe13e429d920e8c1f072437c81088c1b0d740fe460983fa46f40744605801a16b2301c72b090e1e8c0648db68ba716b41bf437586ea023a2dbcf05011d0a4e2e98292835b086c074416389ee118c26584cf02c616dc24c85170f2901166b781ad19e900a6022802884bf011412f45f7808a26ca049c045012509de02282768a8f01142a343d7808a0f5a2f9c045130117b60228ace894f011425345e9808a29fa2f3c0451455178e0228ad08bbb011451645db808a2b622ecc0451309175e0228a788bab011456945cd808a2b6a2e5c04515ad17260228ae48b8b01144d145c3808a253a2dcc045142d16ce0228a348b63011451745ad808a1d6a2d3c0451311168e02289868b3b01144c6458b808a259218ac045062915b60228a368a371efc0fe44e988c6058c3bb43658fd60a82188c31b12d90a4e15f83a284d30ee40474239897e1344218406b80d6023a0ffc3c303233f24047415789d2146a082c5cf088904062af85fa811f0a8418d808f12cd026e8248100811f023c04d8f15147d026e047869b0136041416f8eb11476055c0c8862d1431064604d84211485055e04d810505be3ac451d8365011d04165038105011f023c5224105820a3c540c886a7013628fc2108a192426181c0bc862d02ae28ea0c8cf471485041618889668157173c019408f832202ac0478e41147d023e150808f0636259a047c08f020a12240c8c1ff01562a3c0c841ff808a290c51f800d0e361d6c0c880ab013608ac15f82a110a228e4219845f196506460b48a43013608e4022800d0e361d6c11580ab8322023e022809b0156023a0c8c15b0136259c0c8848914323c4c5214191808a026c0558a3f12ce09a42b6819104722ab486c8af48323011413780ab147e00640c881cb020b04142408aaa820b01140558a3f21b22862077c62719a9026e0228a28811f28fc04780ef1b461fd46f08e591b4e026c5038045011e1c6c006875b020903be08e84731479023e0ff80ef052600340e581ff09f228fc047848f056e02540438a830b1628ea047c00d0526072c51f848913222a0c04782cf08662922149ca3f09f207fc00681cb1b461fd42ce848f012a0a4a2cec59d0b3f07fc077459d940e368c3fa8e4b12cd0a4e0438a8b1475026e8a18d9f13250256247809b026e02541fd422f852608bc250408f811e28fa259c4b3054116562c4843d253d164e01c81fc84a3094470481a88b23077c07440eb822e03aa289c21501d10c1608e83048a1b0114518431383ba1432134c2e304d10c360228a0484d3144c19141ed86f618ba0c7c0e31bed06260f68563031e06220f6c34f01d207f43818268831f1f343df8a7d0f9a1efc2c8882d000e063c27a830d241e07b2186c7cd0f7e16440c784f5105a00e42b180190e060c3434082f90d7221120c7c045105a001c2b187d70d1e0c4c00e869903d6063c3ad8215265116460b282af0e06228c53e930e8b1f134c0d0457d898213540c2456f819e032400186d1234e0fea19dc33b241d07d60fa8d06865b306c62880a317a1081622d820480030004196432b80020caa12cc00104b1159e0008d7e83ef00040fb430380020c0a193c001064d07ce00081f2827b000409e455580022aca0fcc00103f109ae000826a83f700040fd41538002054a09fc001027d06ce00081b28a970004539410180020402097c001025d061e00081868a9300044ed454180021dba14bc001052d09fe000827e84f3000413c41b5800206d229fc001180902f600080bc8a7b00045e14273800209ca0c8c0010321031600080c48a770004417453980023a2a29ac0011d9507b600081ec85df0004177453380022ba2298c0010e4d14b6000916a8173000405c42f180020bc2294c0011fe5023e000808e8a4b0004415451180021d62199c00106650ade00082b682430004090450f800222b2286c0011155078e00081e28a13000437444fd800230d227dc00119ad139e00088a489cb000433b44e380023bca25cc00110b5082e000820a84c3000413044b5800244ba258c001212912ae00088e8858b0004162429180020a42253c001109907be00081ee866f000419b4499800244c224bc0012161125600090b8891b000441f448780024022241c001101911e60008c9688eb000492f44738002486a236c00116a504de000813688cb00043f744618002423a22cc0011a110d160008344860b0004182445780021c4a225c0011a6511160008716886b0004388443180021c52216c00118b910a60008b60884f00046b8442580022d22099c00102650ac600082b08813000468f44018002339a1fec0011a690fde0008c8087eb00045fe43f180022eb2159c00105650aae00082aa87d70004693416580022afa022c16500890f7600088bf0fae16f42df89db027e135a0e0c1c10c0508d611a8bb6840b0814100cd51000234d41008c02837f00040df413b80020cc427c87cd02750f6e1e391ea87b3000448743d78f0e26d21e5c0df00410f261bd8878877f10fc150437f800234fa07cc001003203e2056c0010159015e1bf84a300ae160a1ddc001116106c62a481b11c1d0e9e00092a51d150e967a5844a835f00040d743a38002) (ReplayFast.packedGroup 6 0x3447cc40bd807613e47958065017a03f406480190a5a008205ec4f900763cac0328019068902d612a8252808b011467140838b2211c2015c083016a07f405e802b0b2607e427c80fd090e0d1422280630ac6062a05ac01d010700ac1768082813304e41fe408381d2170423680830055024e01587f301d217042368083830e03f427340799a9a359c3af8c66805700ac00681fd01d217040418dab0aa6157417a8af3005607f407485c1001a020c6d5855309f2157417a846d03f6026437e8517218201e2041c02b03fa03a423681fb09f20e3c01581fd01260f84041409980560d3a049c02b03fa03a4006801b0282055410d821701320f8c17a8f3f0262024c35e81530632363204cc02b01d2055403a8511010707ec17d402b89f200ac09d80830a0a026427c86fd016a14ec0c340b58056020c1e1850501321bf436d8171016a055438c80410da102d604180990dfa00ac09f81bb022e0f0c17d801b0e3e1c0c2f085cf016a003420b84430882131c04790bd0a96072c062838d07160494323819705de205455a89951621020e015809902e2003404180db13fe145c0c4845d02da157c2f085ff1c261f820b6c4f902770abc12e823081b700ac04c80db0dfa1bec157807504d5036e041802b0132003427c816d01b604ea0b6c4f9017a111428b818881b7409c0028c24810700ac04180990056036c27c813b8a76068206dc6fd0cf903065cb8c8701522f7a05ac4f90db2003401580990e8606242228507016a201c0c340b589f21b64006802b01321d0c0c48445016a201c0d040b5805602643a180c5001a062400d84f90db211142f083cf0106131c2a58459024a05b43b2408389a61efc38c402b8182003465f80990056020c00687bf0056117c57985ab10e1020e28b801e805703040068cbf0a9204fc27c855f1b5637bc01580990e061efc09280b505de292404180db18050306006801b055e08d40608075043609ec0df8205040202a46038c090c72097409d8117042e17cc5ff42058132081428b8302840b06fc27c82af018201d413d8099001a129c13141bf89f212aa060c099001a05544ff8517018215642b28af28183003404c815513fe145c10280c109a62e6c318843081830554006809913fe145c1028505037e0abc27c84310db218c406084d688630554006809913fe145c22f817109f2122c131409982ca003427c8099197e10c424b827a8133059404c8131801a13e40c48c4108ae01d413d409982ca310403a8099026221f224bc07518810e3e03c86fd069d0e1e5d28387071e2e8a1c4cd1d1a360e245d343b9a0960c5217ac3b9011e125c1dc808f09aa2ec41c782f489ab0e1c1c68bb2898f15741f28daa892f353c5da83891a95122e2538597082103060608600889f08d400d444b87ca4a3a223cd93071a364215cc2b9003507de0fb8d50885b111c047442983c203a220fc6c31c5219b219dc48b23aa107a098c33b1d2d03b609880ed0e4a2ed21f8c11d0565005600a8268876b136c79c432f857626ba16cc2d905ca170a18fc2110d6901ee283807a86230cbc150429782e213dc29e829685eb35241c68d4e85d7385c242429d8f86072a058c4cd098e13540584275876a023a0f5c41109ea11120a5c4f904e901ee372811d020d006e1bf818d00f60bd414e83e107ca0f3c21484fd063e062400d8549003e11640a586fd020e0494225816d0859052e214807b05ea06341f383e1053a0c7c27e801b03d603a400f854903120f942d683dd0d3623c4039814b024a0bbc68182eb01ae287c2d88791062107ae07482fb023a0f7200dc5c100ea086c0f5821700350c7e20b87808037006c2d682fb9ad2184423642f580f613f40c682af00ea0dfc1818517001a062413585ad042e13f4157821b00ea0bd45a6426b89ea09ec222407b89fa063403d82af04d60034181837f043601d428b85ad05ea085c5a6426b801a13f403d82af00ea09ec0fe818d04d60cc405e851708be227c7cc86b71f0501ee21484fd031a0c7c074846d0b8201d403d81eb1ad20bea18fc429063e0bee17d85f8863f157c18f854905f636ac1f887070e0637bc1fa8083005602d40928f9905de29221f8c31f02c90bee17d818c863f063465f82fb8cae0dfa14ec3e50caa195c14e42c5889e023a14ec44f0a66023a136c7290b59098e3df8af2808f150c023418d87e20ff405483f4810b0214101408981122eba04ec1fd0ab61822048c26d058a04cc04e8037012205a400c80c901e6098c14e800d0b5a141c1068185097a0c7c0c6429d82d2024413682738d361812136c2c504da04cc04e809111fe07f468780190b8217fc01b80f30d821b144758b77199109b629f809d803204cc4ff876704da27fc00c8133058a01d404e83fa84db09b430c849704e60772136c4fb13fe15f409980c9019e03d4162821704360a040868c8305f61cf4136829d07ad0bee6da869b20bd09b639e826d20bd0a76109829d02a2221c17d46218cae16b230fc21701d118664ff8217058913ee4ff801902660b1403a8bd707f512d65a685ac858b0b1429e80e8812304cc048853d096a135492e8dfd0661024600c80e9218202441078619050213ec64190df07ad024625a809103fa17ac07485c1003212d409980370c3b0ca426484cf0c3717fc4184619842e27fa140c21313fd)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7436c81e90822079412e869d01ea44720cbc35d055d062e27a835d099613a41f941638862065c1809048821b01a408641518612003a09dc179001d04862ed8ee50bad0436032802081cf077400740df82da070a060c4bf09a2111205ac0e3095d02961f0800e810b15941b64077814a04ea023c25d011d00be21e818a804f009c15f85dc804f00ac52c401f839609d421e8cf30315005e00f80c105562e5c0178017191631c431a8c910cb2011c644401f802e01dc0604017804e005c00f80738abe0c9410140178122005c0e58b411686009c1248073192203044ff816d0d6233cc70b829680e7072c00b8027012203044ff85031922390400f8085060609240c186b10b322d0415a84a31c2e037c086401f802e32340178b97003e0aac03940778cae3242039cc7518e20aa45ef4017805e009c04880c113fe0064090855f0c9a0bdc0c182031922088c641816300e6088c32682f70b76102c00b846505023b84319857b04e901ce326855f07ca036c85f40178532003c00b842505122cfa00bc40b016a01cc00b80e680e70544326840b047a0084337807300ee041c26b90bf09d6116a05ac151002201540288237016a478a0b1c9ff0c9a157c17b81830b76102c00c8cfd075a140c14b816305e317fc70b42818e521cb41788bab056104861cb89fe805f27fc04880270502084c2af801f03060fdc63a89ff00a6006410e819d0332320c09082d2804f27fc074821313fe03a4155821b191a31c4635802f172e1c34155802681cf039c0504337887e292a169c289001d00b6016879c856f00341d9428b87e20a2c007428185020aba128c5270a460942155c1ab01210a6619b82058556003a098c4bb0261041625f858e80cf0eac05e808e80c70d24102400f801e05a4510400f89722fb4082869f04fa03940318067000a003c00880650532379c11e82d30a4e067e297800d05a9019e082806300ce03f4048406780ce241440087710ff21f2c031869f01ca082402e82a112c6268438e8a1d0a0a136c2514135897a067c104406794361a7c072801900ba142c27b80ad01fa06841a28209090e139426480690076105c25184a911ca0e9c1b887f906ba1f2c1cc858508ee188432b92250759018e00c805d00c601ac0338329026a286c10fc06700c613dc0ddc1bb015904d647287f90f9610ec09a8473143d04d6254847d069a19cc1cd858505a501b641884a300da0e2a082c135079e087c25c80e504fa36d4454869f1bb204b405f841b020a0adc7da87ed0ce61b0c1b082ed02da183c30442b781ca09f46ec8a1e820b032406780bf0d3e09f407289050fea00642dc8f47020a2aec775829522162ac404386070a0a104c0c384030add041600681cb120a1fec40d8fb50fda19cc361858505da12b40828900826b04d410fc8af12c504d600c850b0b720adc26f83b5083600345018a1b096e16b445480591012033c06483c3026a1284001821f053d0ed624484b9115202fc50d83b5143d12e628584b90b71137e26f85b9096e016450d44df8b72137c25b80ff0a1616e415b8a0317ce180c91244df8a1616e415b88a91405136e1b883750952165226ac0b907f604da263c6350ba512e615b8a02896f05a415b8db5140512be13184a28837076c00d42b7856e076c20d84af09122892257c41b095e22bc51044af92c628845128a1f01f23fdc513441b94420adc12084df00320a8418d843f207a21944b182cf0fea1fdc3fd8eb10836289c6f08e3b1036287413782710d3636944d080030fd2043c25b830707f614e43788a1b0957174415043b58fda0ed4339834b08a50ade25582b71442258c16f800d0396236c2578490895728844578a1f0482288426d82a110ca236a1ddc15b0775125e26e918a8917118c175446d86ea023a22fc08f22aa0ea212dc25b0e110f761ba840e87b700ac1ee42b5893e0ad2170c50505c10836264820c823f047c2ee43b5894a0ed2058c4c1016107ae1ae81ea84f313dc1ed41e98cd207a2094c12904f1117638f801a85e311d4178436580561832012c02b06c9000601580008047008c012432580560c92097c02b025d08ce015823288af00ac45c4453805612e217bc02b05ed113601585ec889300ac4404447805621fa221c02b0b5111060158804886300ac2fe42fd80560bf21f1c02b09e1076e01581da87c300ac3d542c980560b221dbc35d0a690ece01585f880e300ac03842f380560bca1d8c02b114d0ebe01588a286bb00ac1ae4383805617aa036c38300d90eb61c1845c86cf0e0c1b3436d87060db21b4c38306d1023e1db808e87570ec404743a98766023a1afc35f011d0e86220808e873f1124047439d8752023a1c7c3ab011d0d5e1ab808e86b70d6c047438b8742023a1bcc39f011d0dde1ce808e86c3169404743598b36023a199c359011d0c7e1b0808e85f7165c04742ed8b42023a13dc3ad011d09ae1d7808e80cb0194047406980d2023a131c379011d09761bb808e84ab006429b425380561912049c09310e908d60158530846300ac199420582e60c7a0fcc37b266106ee07e8344832f0774159418b888e2f3a0c3c49323d105b62d5808e82a7114c04740a7889a023a052c0a7171602945c940a7814e02a45ea413b988a304c0518bc8827300ac20882fd0889036e7cc80db08f504c626481a081b7) (ReplayFast.packedGroup 6 0xc4025822703be20dc11688850016017c020842900a20564279835f002200842ff84631c2e13242394159801609ec0c68379008207f40078159232a0d940b6829082b3002c02f81310412041420682f10141014602081fd02a600c40258837044e077c116800b00be01441b390b706da05642f8803f093a15d40e582d5090e1cf421e815d20be3502028c00b00be00c4025822d044e077c0a9804103fa221421484f301a204c46f481a109a6014419480a106a610342ba82f90486042e00691b080a30144085415986ce0db479480050141054e768804b8062012c0a7c041085203d402080e902ea002c02f803b216e0d441b6836f03ce0b9c1c583650be2053c2818f270bfe083425180f10341053e0f3803b00be09242ff85ad041a141c39583e8809703d401d84f300821644214801900220084027804b0016017c00c8473099222d207ac00b008203a410b815481d700342fd40318082002c0638031042203a2063c03b00ef03a41098154806300c40b9800b00be01041a880e9042601dc1a2804d02a901de020859102e601dc0cd83fa80ef010407482130016024407e807680630b5c76880c7034606744cf82d90062003a063c2d702e6002c02f804108520224053819920be077407440a785ae0f5c18e81d681130d240d3405f8aba155c0f3403182f2017a005c2590112112c00380310782002c21680050142029c8ca81330a2e0e3c62040898062002c053855d02a6031c0ba81e1032a17ea031c5bb15d900c6018800b073a0ddc1c78041018e07840ef81dd01d6078c0318213039e09642ae844b232a0a1c14480050262022410b817501420e7c2fd820f07ae351c47c85ff1fe20b32076c00d0969022604f80ec80c701040f180c703c205d4005839d06ee0e3c04491b9039e085410880f500c6157418f83110652053c39e894b0982134417080ec829f031c005838f00820e7404481e1039e03d4031855d042a0c4435981d280c705d403140f5818e002c1c7839d008202240e7821503c603ac1bb800d08b6105425f84d101ea15742b08311088a16b2044c00b01d601040f18031018e0774044844b03f902261bb838f063e00fc0fe8c4101ea121c32b845b0c12105438382190c62056404440eb80160d5c006845b00820e3c1ce8031018e077c0ee835f01d605d4279814f0342373c8a540eb82ea085410c821b039e03ac006845b0c6202261eb808881eb134c25f905b034103b6006845a818f0104074405f84ce17da018c00b073a0e3c02081b7001a0104005838f073a2dc407680f506ee05ec0188cd30d663fc409940318082002c1bb81ab071e0e745b880ed039605ec12b81e301ea017c5da8b950b0e00c40c087890eea031c582846b04a22ea202fc04100160e3c1ce80ed037a357c35c804100160e3c1bb839d01ea05ec0de8c6500be06ac5b880ed04ae078c6ae8de90a9e1e243ba8b051a4609463d3825106dd05ee5b78b51037a2c6a07ac00d0082078c14b800b073a0e3c02080f5196a31bc5cc40f581a2116c2828dcf007e112c064800b073a0e3c0bd86c301ea00fc00583770946447425e84cb099e111429684990b5a116c82d86310a560a7a14bc00b073a0e3c02080ff01d90a4619785c48513073c048428788c6416c104428183fa1574304847b06cd053e2698119053d002e006800b0082078c679413d964e2c7c0518b30801709642ae83e506d60d9c09e803b000e00140a783a500820dac1b3800b000e00142bf860884b301040fe4249952e0a72066c437066d004600880cd0689053e28b8c4081c3385c0aa4071829e3b42020c00d0aca01041a885b501c23e64068817100e103862b2804106a216d40b880e106da03440384123a5c60d12070c1710b6a09242b2804106a201c41ab81710b6a087c0b4856501b613a407f80e1024605fc0e885ad0d564c8428386e1031e09e41fd42498aca01042da854106da01ac00b417f8d8e05fc2d6423d85f60be211cc6c306f2128a11ac39508fe0e6a06dc00101b508ce0068072840b0c14007401584d2081412c801507b20b4a102c3870711065e1488197040907962ae83e2838705c4179803281df116c0008616808f134426685ad0dc2011c1d680ef0385011e26688470cfa00fc2ae862706da15cc02341c38fba16b2077c37704ba03ba017c02f04d1065e0e189b882ef05dc0ba8475001e0a440cb81c385120a1c686419782ee05d423a800f13720a420c5cc0d01522eea097c48b02a9030610d815480af00fc291858300ae0974242836c800300041ae801910be08cc65d867d099613141e28239018214e41ef86ab007e0e0412e81e509450006000802b03be065a000c01906ca04bc2da804109ea0004038cfc10689000600c8365025e16d4000856307020fec1ce80710d7227f40cd8cdc825f0d940c5800109ea0d7400c82ad074e3f540978495098a0f0c92e851701fa0fec07f86ab031e02d40e88659075901c616481c3076d000600083650b6a114a000c35d086a138c000851709310006124835d01820ab403886dd0032000427a800d08de0a041b18139046a08f2140c24908860d74060802b055a00fc241836c8493110c1ae80c1055a138c24c807109ea00641bb833301e208d488e423d87920eb20f4c25d06b209d20f2c4f5003203d407881850a4a083412a41c38032)) (q (ReplayFast.packedGroup 6 0xd141fd800d005200e400683a100460eec000802906fe003c0368059001613dc7ea85f501fe3104246804d043a05b40e8404d8ce246ac6a34039801e0fec0788c4103be0884111804d032d00a627b806500d200640dd400d89ee008c005800d075a0f0c1f985f50bca00640148499015a001430e84f70046002c00683ad07860fcc1ae8019005202b400284990232133c29685e50bea00e431086d1188100e600283ad0a0a0d2419d402989ee008c005800d075a0f0c1f980190bca17d40148349007203c400c850500be0df42518467087215ba02fc01900060fea01cc00d075a13dc011800b07860fcc1ae8019005217d42f283490776173c28281cb0a720b7441184870412043c08c800f0072040c07b821f1a5e20c446b812706f60b548fd819300be16240da8edd00da14346588a0e80bf0a444d689af09524aea01cc0230a7204642438823001a0eb427b800b07860fcc00c80290bea17941a48039080e0dec7d087350e7a189c35c8b0f0d4100e6318803880b7060c02140398412141401184f700160f0c1f985f506ba00642f283491fe2208c00785390232121c7ce873d042e22a409180e9046e08740c1803900c231b40d940398522267c1f58401048a1022014c00d09ee008c00583ad07860fcc014840b06ba174c04383c30ade0eec1ae85391046043c007806d00720b6c174856c8073003c0a28de10fea239453382bb0a1900a627b8023001600341d683c307e60d7431083bb0bea072c01481771882087c6a381f9014e0b542c48d5e805313dc011800b001a0eb41e183f306ba18842f285f50a0a00a4411811d00be03f406780c901e201f400c813d004213bc1be851f00b500a627b8023001600341d683c307e60d7431083bb0bea003c18a8029000607e400c862708ce1a8c03d85390232021497b829f18820dfc044821f020600e410882d506720a42044cc4101d2087c46b40858a0a101c6978c4080f7049c2b7405f96ea0a9a011c00d0112008c0fe84f700f6068401e805f075a0f0c1f984730109022601181fd09ee01ec0d087cd00be007401582c50b5a1a6c06f887280f7008c0fe82af09ee01ea02fc02303fa0abc27b805f00f7134c08d811d1a321ffa02fc0230932145c00e402382d2003402f83e509ee006401586210d3601ec1ed8073018a049401180390419008e00d845d0046047a03dc00d031200ac0fd808900f605fc29f841a80bf0d3c2af805e825f0a140ed411f855e157c1f3854b00560f3c0b286570c4202c41ed845703122d3422c82ef0a9a0d543e088270cf619fc33382bd0e760a9400740fb861a14342b682cf0b1503d66a68bbb071a357a065c44703ca09a2063c1f5181102660a08073013102de25e84cb07d902262a9800d064a03a2041c25907dd01de28d83ee80db0a1482c858a80bf0c940b2405788ce0bec19a405189ee179453a404d81fe03248f18e7c808b1624022403b81fa321a008c00b0082004402a804d0076031c0db404d801601540f3807700ae013428185070c0a012a026c00b00aa017c0208429009a014400c82e680a3002c020842900a2017c00c85fe80a301440088077035601b2028c04100aa0044026833901f601da026c00b00ee017c0088041010614bc0d180e90356022402691e702e60142041c00b00be00440d58077008210a40b985ff016e013417c81a908ce020c25140b7893e124c036407780160154008804100ee06da028c1a5016e0142044c04108d20694074405786ba02f202ac0570016017c020842900320154231846706da08f202ac0410022002c02f805701ea032c08f898f0d6e439c21480190bfe03a40ef805506da37a4175815480ab002c02f805701ea00640208429023e004402a80cb131e1adc17d836106ae07ac2d6814f0111047e005805f0022015c07a80cb008210a400c85ff01d2077c0d5827b216e118c0cf82f9023e20c41e58572823f2d5c35e8b7681970104214801901d2077c005857704260be40aa804d216e008406586831d1d03d602b800b00be00440d580410852330c1b7836b08c60bec1b080f502e617fc17c8683023e1af424d8b770585047e0b981ab00822c7411c859104bd03d602b800b00be0dbc66180110082439c4c786b10d6e00646f48591025d015e02a80110016010401d803f018e07f407a81af131e194c0e589111ed233a4243824d096a0c641ae850d0866179a02ac0110016017c02084291e7e015401d803f018e07f407481af03ba015c1ad80ea80af015c140826506cd015e79f81ab08a214640e582d50d7a07b47b48423023d0156005805f002206ac281805506d60db422881570a32118c16a86b70ae603c4746405586f20104214800b00be00440d580190bfe140c17d82f908ce128c13d8f1501d2077c0ee866104be11c418a905f19d100c605e86088023002c00880310097198c14e4031808210a4005805f0062012c442822703be004402b8153106e003402a40578bfe0b9c2838089169a015c243405583960cac0f3800f045a221402f815902ba0f5c0ba8005009201541b6808e82eb02440ba817902f60d741b3846d014105ee0e585fb06b610f46a0417986de0d941484175807603f4028415d839e00ec024886908920db42d6838b185202820acc159039a073c35c80490bdd0566244829080a30d441a2401182a6) (ReplayFast.packedGroup 6 0xa8400081948303131c150402580020092080c2a1000204020bfc193054105ee1508001030505d600082b682e7182c150415f860e0a820aec2c70541055e4bc82a0829f2404150414580020a8a09fc23f054104f68e782a0826300040a282a0823f057c150411d8542000409e411985420004098411389020a82085d17b054103fe27f82a081df0a84000811881d7124415040e392ba0a82070c1130541037e1c882a0819b00047cc40cb800203fc15040c78542000406f40b58542000405a40ad815a0a82060c001021502de85782a081633cbc15040a9961a0a82050c2a10002434204cc00120b5024e81e82a0810700046e74077800203aa039c00114a101c60008afe80c300042f340598002282202ac001150d014620e82a0809f10bc150404d88660a82022c4370541010e02c82a0806f190c15040338002292a017c647054100a60008a4e804f00044b4402180020a840bd829280370a840008169019900560828191035a0f72006c001148d001e01c815c800305a400082a10042001c0068041002206b40aa833d0051003600084f70542006c0038051005d000615080210002010c34d8015004e004400082a10042001c1f785e50bea02dc01980190ace3d4c1fd800d01c1005600082a100861a6c00a8021000e0044423873c802b000415080430042006c00381a3027600dc020814f0986159c0268014806f06b400381550542000402180190d3600a429f8513043e0a8421e83bb0002001c01b91e5133e0a4416c8426806f0a8421e801b000e0112013c72f00850086150801b000e009c04c802101d215540bf863b018e0caa010c007004e026421e842b02ae13dc00d81890b821574065811d1ea6159c1e18061006e008402783aa804f001c03b40218032006c00380210176009c0b980590655014e6b3837f0dde358a028c1990ace013607e84988037006c15080071aae10f4014818a8037006c150804d0aa601440d2811f02ea001c074822903823faa00dc001054200cc0268051034a04fc00d40338a06141c021401b809a0a842a98051016206940ba85cf09ee00cc2c28007012609e408b801b03fe10f404c401b800202840248053044e0ae400d82d7057a16742e5842b25d62e0a028c04d0aa613dc0038051003217fc02a80e90082130c7a980b7108e0fb42b384991d82131407e807080ab020c00384f700e60fb406080548107001c27b807307da0d2c02685cf0542161402e827b087a08d43e588190c7e181c0084073809a154c00c800700a217fc26584c5078e0f0c292810501fa001c038c15500e2340a026c007010500ce150804d0ae2065c0548033087a001c0c08505078618a41ba905500e6038c023848301dd06060548197009a06042b8800700a20162026c1970152001c00883ef009a03a20ccc00709a60fb20cbc0a901cd053e003804104060fba054c033029e069421e800707de0d5c85b8007089e0554054821b180e18e4604414f83320abc2a9814f02ae04fc2a481968067001c0198b6d16d6069c0f781f702e215640a78157032d069e0198007040206962a98188806700cc0d2804d89ee03dc023800702e2080c020803d07da02dc4238f53098a015c02681c901760554010825b1c2d069607380e88067001c1f7804101ce00ca065c6350195026631a8098834718d413640318c6a00c20cfc6352101067631a8cf2833718d422a41998c6a070a0b1c63508b5003e0b1800e803f18d400f409d8c6a0272058c6350161065e168800e832b18d430441018c6a04020c9c635058506364ef800e831318d419241838c6a0c9a0c0c27f001d04a6094800e82ff18d422b417d87b2003a0bdc635076505e63e3800e82ef403c00741758c6a0bda0b9c529001d0596316800e82bb143c00741598a12003a0abc6350761054e1428546829f18d41d741458c6a2f1209ec635089904c631a8260824f38bc00741238962003a08fc635088d047631a8252823318d46f841138c6a129a049c6350125043e74a800e820f4ca400740ff8c6a429a07bc811001d03be277800e81c711d400740df8c6a46ea062d20f001d02d631a906a815b18d46d940a78882003a044c2850c2502162cf800e80fb075c007407ba182003a039c461001d01b674b800e80c30a14300405f8dbe003a02dc6e5001d016631a863280af0ac4007404d8566003a023c11d001d010e31a85ac80730c040074023850a0c52009c50722710036009861a800f05a400c800d0052008c1dd82c509ee002c00380390932125405684b1099e13241ae85f50bca098c05a82750bbe42a413b4007801a00a401183bb07420b140058005000e033c021805b01420e9c411807306ba31042d688a9080a011c13a819307720892023c2fb0d6e044a01cc00d0052008c005803904c6038c13a8047055a132c26283c509460bb42ff4047801a00a401c80230016098c13a8047079e17d42f285ff02da0bec6fd862708ce02d40988b21170a2d5407f817d03722df2023c02300160034014826304ea13dc1d082c50046002c00080ef0b5a0bec28380b508ce132c45e4039801a00a4011800b18220e8416284f7068a0ca407883fb00023f542fa85e5007218842838047020e124c02b82748073008c00584f7068a0fec7ea85e50bea0f1c194800d005200e418981e916ee13ba01cc02309ee))) (q (q (ReplayFast.packedGroup 6 0x7e0038009008a050466683fd0c2a008c0038009008a050460183d107a61704666803502d615441a08b6907fa140408a861f012e30ec3c28789126a209c06c8e390ef61f3c14686d50dae348429085690cf235542ad82828013008c18b800700aa002402283fc8013008c00384ab00aa0e8c376841700ae0284004858501fe04a40c040098046001c3768009095601541d1805700ee16fc050805b02c6105404384170042065c00f805d0ce602bc7e8810a80af001c25580550746154c2ad86ed0012007a02ac0070046011437682bb004204ec302800901ce12ac5bb817b00aa2dd46b18d57018e343c0cc800b1822081403a807708524c8c3638ed904d6042202ac0230dda002415d8c9108f20544302404d80b6066402a4023800e01ec0118057120a01b407c80090d9a1a6c026407b80da03e42d94073833205b40cb4061920a001a026c0070956013426e87f70ff638ec40d86f102be4b72011c02300af01b478a850c8047008c0ba813b00d9008e011812700d9008e003850b0046011c3028061027e015a030c50b0046181434d806080e3001c8b98d508047008c0df856c801b0034003406d804615b202dc19901d5015e02d80e702a2015a030c16502c5015603580328053001c172879f1209008e38d8169004601b40ad80608047008c036816900361c6c072869f009601c4302847716be05b403985b700a62e1c0bf8c1100aa00a42ee407385da23aa038c0070e3601b4011804b0d3e039400c84f909120154270802900e614141ba9219223a01c402c82308053001c0b4806d02b600a408f80390b4d01ce0b4806d02b600a42ea8ffb0bb101c600384f90e3600a4036802300961a7c072801902d21b4c88e805900de16dc02980670b0a03842e781730bb901be015827d08d2119c17e8139070a022425082110415012e34f80e502d2097417d84770c0a00ac033819700a603f410440238046039413e804b09e6304406981f10335012e0038055069a05a40cc801b00963522011c0070e3605a4036801b0332056c014802302a63624302848900aa0d340258d8080db150402a81690a1a001c0228029022600e480987f51cb2162c38d8029022e123c7bc809f024101560b480290b9a044c01c85a3200a178a01cc00709ba0ef405b402980aa043c014807b0b3a05a402380550e3601ec3028039000e0154014816900f61724026806c8053001c25586ed00aa1c6c0238169003218140048039005232dc0738133018e030468780c90476081202ac16900aa1c6c302801b02b6011c01c871b01f501b616785e88073039401c827d031a2d7c23b815907fe0dca02ac71b010a029402a874f00c3001c286804d01f501661c1868706610156023805f005601b400780c480a706642db8162809701040c5855d03f900ce047800b04e900c609f8006805305d408e8cb6804f0664643400d808a067a003c029004e006c376800902d200c40238061004200cc7ac87f50276181403982e301c60b3c9928295001a016430380870a0a039401c800716be11dc0c387b502b20dca018c031004f012c0ad80268063018415d86cd05b604540b48031034e0c845f580710f5e015418787a5045d012e02980330dda014c648860500c201bc010804b027501be02980610dda006c643816300de181411582bb02ed01be00d8c87048e058a029cf1500a601cc1e08061034e009a029c4ed0245012e0308421004d007e36182730d8d002613780090096008400f814502d21814029813b057646140544053804209bc01984b3057604ea00fc01f09e6426c02081188097002400f81690c0a1acc286914b0b620c6c2c58061008a404c3fd881b04fa0c340588ffd0c0e041a01fc03f03250026004801d82ea0072004c05303fa00240818c90801300240258053003e357c6b38bbb165e334c2a281bd1b321e2c401858d01d215ac1858d648097157400580a10095014e0048d5f003e0104029855f046604040e285af16ee2cbc1bf8d67181a2dd46858d4d00de426c00b807518ce0cfc3e885b10f7a0aec0954009803e00242e780528013007c029837f0b0a002415d806102d2143402689050ff6206c0174009818e00642a980cb0b82081406085bd02fa093c11d8009038e060a03ac125025a03ba021d2e718c5007e357801f02ea1ae435d855b0142012c0058b770ab601dc060930f11d6006416584f301aa03bc08d8125041a122c4ff401f83fa010435c86bb079a007c1038669062216042bc82cb01ea1ae435d831104ea0dd40218167055d007e0f983cd0ac61ae435d86af0106497417a831100ea007c15741978332068a00fc311032e101c00f41978b8e065c0f4888b008501d62818a710a3a310415780750816340a0d4c7030139069e7898028815b157405680a1032106961238604822334ac08883fc8347058c005837504e903ae1ba8162805300a407581a3063603e400d8027059e01ca075c0eb034705a4019405582d20152075c0eb00b1067e0b18c8681d700a404280eb0636009c089807281d73d1c0144031822a0b6c075400185420004018419d8002067c150419b80020daa0ccc001033a0a820cbc2a10002066a0b1c2a10002058a0cac4970541064e0008368831700041b340678002019a0c4c00108bd02f600080bc803f000400f82a0813b0a84000809c8307) (ReplayFast.packedGroup 5 0x3244026803300d203f403c91a90139004e0038015002e000421683750a0a065c34d801900ca01a41948135002634bc0798132802f008c000842d04d600ac016837507ea303459180170c0a1af40098bfb029a0c645ff402d800e00dc000839d04d60dd4016803b18920f54017832c8077027c0154037800e00041ce826b06ea021c051802d02c200be03180ca805b00ac000842d034900ae0048001073a09ac015816d005a1adc17681830df200bc0518bb917621d7c5ca402f800210b401682ed0d7a1adc00c860505f60d1c1ba826b073a105c0b68091006e067407682d70b0a042406b803b005e173c1c9403b800e002440a881f1bc239fc0a38905133100de0048b2d187230fc00980f10ebe3072016c16d012200041358bbb000e00240118001085a0bb417d841704d60e7400f802b02da01fc2c28505188205240c18b75033a173c119813100ea35940178d0b1152208492c904f0f7233bc0ec8322805705b46068001073a10b41ba86050d6e00240488c011646302c00980f10ebe2f6a00fc007002b05d409e4001800e007c1ba8045002a0ea401d800700121414000801f06ea00541d483ab00d201948028019065204d42c28c1102d201140828487034206440a584d90c0e26644cb84a502ad005601580cd003e0dd400a8067015a07f200ac0cd003e155c04c80148057007c06880410029007e003801f06360114000802b01b630444b6834d1a9100ae003801f063605a4000896f09ba024c3fd881b0ff21f2c25484f90056011401f8c1112da0d347da8ce1182e057405f802d129a04140d080b307f200dc08d837d10ed00fe02a80d1007d01560038001003e0c6c0b4896f09ba024c3fc87cb09520d2c0ae894d017a1fec40d8105006e127c7cd4037800e0114206840f0c0e086c0558036803f001c0228001003e010e0ad8c86807b0bfc003401f801225ca000c007008a000400f8035808201c4601401f8046001c00080450a0214140ba823300820ff45b48d49180634041a0807f01020f4c1e8816f003e318c2438105004200f408a828f006a1f3c043808b0ef60f7471c834d01b2030a01ec009020a121c0208d49008e03140ea878f26461e5c6aa88250a9a010c33f40358046140408a8343051e47da00fc007004601140008b6b0abe05c4643850500ea007c01a84d10822017c1bd82db20aa350201ac03d046605c401080bb0da1008600380451a020ff41458d20803f001c0228c8701fa0552000c01f03fa001c02281410aba03a40008bb30286086c008401f800e01146a481fd01d2001c0118009008a333401a814107fa007c6a082db1aae06a46aa82c10a9d)) (q (ReplayFast.packedGroup 4 0xfec315810d0da2063c8b1400d818a001a005c0070332016c00c84f9010a039434f827d00a6447423484cb00b2043412a804b00dd002652a806714d1001e0b48009000e002c009819900020094017805500ce02343ef802d0f06017409d400780120664000802b001200cc0cc8c87009a14543fb87ad0fea1f5402a806500ae001c303815b002a0044608400b801200cc0b4815b004d00260b4800900160032004c035001600c40b18b6d1aae2dac3028c03009e008c395801d01d20084020855f1a9201d463185812646002200ec00b006200742e08233019633346a78e030f16084440181b119d5008e005803102c6355c302869b004602d435e855d0a7e09a201ac00b0062058c01a40098012355201ac03503f90076005801d004900c61df8037005d00960ba806c803b05d401283a3025e011c276818502ea00c428b801c80db058c01840238222008a003c195000d01a614d802280cf038c011406581be001a004c0090ebd018e982802280bb0d0c01140578832001a02acfdd000d01468c18022809f0204003404d89ba001a022c271004500fe16d802280770b7c011403780a2001a019c04f000d00be0048b08805b002458c402b8012296200bc323004500560048996802700244cc400b8012000421680130c0a0074005801706ea) (q (ReplayFast.packedGroup 3 0x7c07c816900010026003831b077e03e40068961007a25d2001c16900120034089803f00523ac4003801f01f2296c50a80018002000c005400d803e001c03087fb103620043dc84f900be011c0bc80a700fa0b5c00b826f01ee003c04d841f0b9e16140a7400982d2001c008824101ba00ec0098009002a00744df8063008a1ebc028879b014e092c006401d8022002403489ac802b00ec00a87af00c626fc03389bc802b006c01d92eb1c962c2a004c013002a00040044015803e06640358072802703e40034011800e03e400f80090002000c0058a0e801b007c00380a70002066402d80030a0a006400680c9019e) (ReplayFast.packedGroup 2 0x6001c000816909f20064005800d000a0024131800f000e12240c44009803605a40cc80430011003e0b1809512dd003600c800102d225bc00384f902b61352005c007003213e4004815b091e04dc05c804907f50026000816912dd00060038009010a0c6c07c800112ea00e44b54001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28503 : (runProg 6 (evenMask 217) (s28503,get4 s28503 0) p28503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h76 h78 h87 h88 h90 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,Z5508,Z1115,Z1115⟩,⟨Z2022,(R (R (R Z6975 u24 24) u70 70) u88 88),Z2022,Z2022⟩,Z2784⟩,⟨⟨(R u8 Z260 8),(R (R Z4319 u26 26) u90 90),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5671,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u43 Z2213 43),(R (R (R Z7334 u16 16) u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u76 Z605 76),Z4560,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u87 Z1609 87),Z5839,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7572 u24 24) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3193⟩,⟨⟨(R Z908 u26 26),Z5264,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1833,Z6622,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z7797,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1193 87),(R (R Z5603 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(R (R (R Z7056 u16 16) u24 24) u88 88),Z2054,Z2054⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z348 u72 72),(R (R Z4427 u26 26) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1500,Z5711,Z1500,Z1500⟩,⟨(R u107 Z2240 107),(R Z7372 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z663 109),Z4614,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6028 u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u87 Z979 87),(R (R Z5341 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1867,(R (R Z6806 u24 24) u88 88),Z1867,Z1867⟩,(R u124 Z2668 124),Z3581⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1360,(R (R Z5621 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2076,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2076,Z2076⟩,(R Z2863 u24 24)⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R (R Z4456 u26 26) u90 90),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5755,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2316 109),Z7415,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R Z746 u16 16),Z4696,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3292⟩,⟨⟨Z1019,(R (R Z5431 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1913,Z6850,Z1913,Z1913⟩,(R u113 Z2714 113),Z3637⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4216,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1404,(R (R Z5641 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7231 u24 24) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4498,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1579,Z5778,Z1579,Z1579⟩,⟨(R u45 Z2334 45),Z7468,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u76 Z809 76),(R (R Z5235 u26 26) u90 90),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1773,(R (R Z6458 u24 24) u88 88),Z1773,Z1773⟩,⟨(R u113 Z2556 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3325⟩,⟨⟨(R u87 Z1072 87),Z5463,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1972,(R (R Z6928 u16 16) u70 70),Z1972,Z1972⟩,Z2768,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5590 u26 26) u90 90),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2029,(R (R (R Z6979 u24 24) u70 70) u88 88),Z2029,Z2029⟩,Z2792⟩,⟨⟨(R u8 Z302 8),Z4328,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1468,Z5685,Z1468,Z1468⟩,⟨(R u43 Z2221 43),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z2984 124)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4568,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u87 Z1613 87),Z5845,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7576 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3199⟩,⟨⟨(R Z931 u90 90),Z5272,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1850,(R (R (R Z6719 u24 24) u70 70) u88 88),Z1850,Z1850⟩,⟨Z2647,(R Z7807 u64 64),Z2647,Z2647⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5608 u26 26) u90 90),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u8 Z2058 8),(R Z7062 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u87 Z2829 87)⟩,⟨⟨(R u8 Z366 8),(R (R Z4434 u26 26) u90 90),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1507,Z5718,Z1507,Z1507⟩,⟨(R u43 Z2247 43),(R Z7379 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z703 78),Z4636,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1655,(R Z6105 u16 16),Z1655,Z1655⟩,⟨(R u113 Z2509 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3239⟩,⟨⟨Z986,(R (R Z5345 u26 26) u90 90),Z986,Z986⟩,⟨Z1875,(R (R Z6818 u24 24) u88 88),Z1875,Z1875⟩,Z2673,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1365,(R (R Z5626 u26 26) u90 90),Z1365,Z1365⟩,⟨Z2081,(R Z7157 u64 64),Z2081,Z2081⟩,Z2867⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R Z4466 u26 26) u90 90),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1554,Z5760,Z1554,Z1554⟩,⟨(R u109 Z2321 109),(R (R Z7425 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3105⟩,⟨⟨Z750,Z4730,Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6260 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u124 Z3296 124)⟩,⟨⟨Z1031,(R (R Z5435 u26 26) u90 90),Z1031,Z1031⟩,⟨(R u109 Z1930 109),Z6857,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2725 113),Z3653⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4236,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1410,(R (R Z5646 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7294 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z554 107),Z4512,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1588,Z5785,Z1588,Z1588⟩,⟨(R u109 Z2357 109),(R (R Z7504 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 Z819 78),(R (R Z5239 u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1779,(R (R Z6469 u24 24) u88 88),Z1779,Z1779⟩,⟨Z2575,(R Z7704 u64 64),Z2575,Z2575⟩,Z3372⟩,⟨⟨(R u87 Z1083 87),Z5477,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1986,(R Z6937 u70 70),Z1986,Z1986⟩,Z2772,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1185 87),(R (R Z5594 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2046,(R Z7005 u70 70),Z2046,Z2046⟩,(R Z2810 u23 23)⟩,⟨⟨Z318,Z4366,Z318,Z318⟩,⟨Z1477,Z5692,Z1477,Z1477⟩,⟨(R u43 Z2225 43),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2999⟩,⟨⟨(R u45 Z631 45),Z4582,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1617,Z5856,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),Z7601,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3206⟩,⟨⟨Z936,Z5279,Z936,Z936⟩,⟨Z1858,(R (R Z6736 u24 24) u88 88),Z1858,Z1858⟩,⟨(R Z2654 u60 60),(R Z7822 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1292,(R (R Z5612 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u8 Z2062 8),(R (R Z7070 u24 24) u88 88),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u87 Z2833 87)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4444 u26 26) u90 90),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1516,Z5732,Z1516,Z1516⟩,⟨(R u45 Z2306 45),(R Z7386 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u78 Z716 78),Z4652,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1670,(R Z6166 u64 64),Z1670,Z1670⟩,⟨(R u113 Z2513 113),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3252⟩,⟨⟨Z993,(R (R Z5351 u26 26) u90 90),Z993,Z993⟩,⟨(R Z1884 u108 108),(R (R Z6822 u24 24) u88 88),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u49 Z2682 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4196,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,(R (R Z5631 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2089,(R Z7169 u64 64),Z2089,Z2089⟩,Z2874⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4474,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u78 Z1561 78),Z5768,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2325 109),(R (R Z7430 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z772,Z5207,Z772,Z772⟩,⟨Z1754,(R (R Z6302 u24 24) u88 88),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z1040 u88 88),(R (R Z5439 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1950,(R Z6880 u64 64),Z1950,Z1950⟩,Z2748,Z3675⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4252,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1418,Z5653,Z1418,Z1418⟩,⟨Z2177,(R (R (R Z7308 u16 16) u24 24) u88 88),Z2177,Z2177⟩,Z2942⟩,⟨⟨(R u76 Z592 76),Z4524,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1601,Z5801,Z1601,Z1601⟩,⟨(R u109 Z2361 109),Z7522,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5243 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R (R Z6476 u24 24) u88 88),Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z7770,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3399⟩,⟨⟨Z1101,Z5484,Z1101,Z1101⟩,⟨(R Z1993 u70 70),(R (R (R Z6959 u24 24) u70 70) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2776,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1189 87),(R (R Z5599 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2050,(R Z7023 u70 70),Z2050,Z2050⟩,Z2818⟩,⟨⟨(R u87 Z343 87),(R (R Z4423 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1494,Z5703,Z1494,Z1494⟩,⟨(R u107 Z2236 107),(R Z7359 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4587,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1626,Z5868,Z1626,Z1626⟩,⟨(R Z2482 u108 108),Z7612,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3210⟩,⟨⟨(R u87 Z967 87),Z5305,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1862,(R (R Z6778 u16 16) u64 64),Z1862,Z1862⟩,(R u124 Z2663 124),Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1302 u90 90),(R (R Z5617 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2066,(R (R Z7111 u24 24) u88 88),Z2066,Z2066⟩,Z2843⟩,⟨⟨(R u65 Z437 65),(R (R Z4450 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1521,Z5741,Z1521,Z1521⟩,⟨(R u45 Z2312 45),(R (R Z7399 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4686,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R Z1675 u88 88),Z6202,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3261⟩,⟨⟨Z1003,Z5380,Z1003,Z1003⟩,⟨(R Z1889 u108 108),(R (R Z6827 u24 24) u88 88),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u49 Z2700 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4204 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1395,(R (R Z5636 u26 26) u90 90),Z1395,Z1395⟩,⟨(R Z2098 u72 72),(R (R Z7203 u24 24) u88 88),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2883⟩,⟨⟨(R u43 Z525 43),Z4486,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1573,Z5773,Z1573,Z1573⟩,⟨Z2329,Z7456,Z2329,Z2329⟩,(R u109 Z3134 109)⟩,⟨⟨Z776,Z5213,Z776,Z776⟩,⟨Z1769,(R Z6400 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2552 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z1065 u23 23),Z5447,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1965,(R Z6902 u70 70),Z1965,Z1965⟩,Z2754,Z3683⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4274,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1447 76),Z5665,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R Z2203 u108 108),(R Z7323 u16 16),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R u76 Z597 76),Z4540,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1605,Z5818,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7568 u24 24) u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z883,Z5248,Z883,Z883⟩,⟨(R u107 Z1819 107),Z6502,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z7779,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3460⟩,⟨⟨Z1105,Z5492,Z1105,Z1105⟩,⟨Z2017,(R (R (R Z6971 u24 24) u70 70) u88 88),Z2017,Z2017⟩,Z2780,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (R Z5587 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2023,(R (R (R Z6976 u24 24) u70 70) u88 88),Z2023,Z2023⟩,Z2785⟩,⟨⟨(R u8 Z263 8),(R (R Z4320 u26 26) u90 90),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5674,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u43 Z2214 43),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u76 Z608 76),Z4564,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1610,Z5841,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7573 u24 24) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3195⟩,⟨⟨Z921,Z5267,Z921,Z921⟩,⟨Z1837,Z6632,Z1837,Z1837⟩,⟨Z2626,Z7798,Z2626,Z2626⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1194 87),(R (R Z5604 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,(R Z7057 u16 16),Z2055,Z2055⟩,(R u87 Z2823 87)⟩,⟨⟨(R u8 Z354 8),(R (R Z4428 u26 26) u90 90),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1501,Z5713,Z1501,Z1501⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z7373 u16 16),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 Z664 109),Z4616,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z6054 u24 24) u70 70) u88 88),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u87 Z980 87),(R (R Z5342 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1869,Z6811,Z1869,Z1869⟩,(R u124 Z2669 124),Z3585⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3882,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1361,(R (R Z5623 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2077,Z7129,Z2077,Z2077⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4462 u26 26) u90 90),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1547,Z5756,Z1547,Z1547⟩,⟨(R u109 Z2317 109),Z7419,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z747 u16 16),Z4708,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z6248 u16 16) u24 24) u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3293⟩,⟨⟨Z1025,(R (R Z5432 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u109 Z1918 109),Z6851,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2718 113),Z3639⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4220,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1407,(R (R Z5642 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7232 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4500,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1582,Z5779,Z1582,Z1582⟩,⟨(R u45 Z2335 45),Z7474,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z810 76),(R (R Z5236 u26 26) u90 90),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1774,(R (R Z6460 u24 24) u88 88),Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3326⟩,⟨⟨Z1076,Z5473,Z1076,Z1076⟩,⟨Z1975,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1975,Z1975⟩,Z2769,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5591 u26 26) u90 90),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2032,(R (R (R Z6980 u24 24) u70 70) u88 88),Z2032,Z2032⟩,Z2795⟩,⟨⟨(R u8 Z305 8),Z4336,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1471,Z5687,Z1471,Z1471⟩,⟨(R u43 Z2222 43),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4572,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1614,Z5846,Z1614,Z1614⟩,⟨Z2435,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2435,Z2435⟩,Z3202⟩,⟨⟨Z932,Z5273,Z932,Z932⟩,⟨Z1852,(R Z6723 u70 70),Z1852,Z1852⟩,⟨(R Z2650 u60 60),(R Z7811 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5609 u26 26) u90 90),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u8 Z2059 8),(R Z7063 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2830⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4438 u26 26) u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1513,Z5719,Z1513,Z1513⟩,⟨(R u45 Z2299 45),(R (R Z7382 u16 16) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u78 Z709 78),Z4644,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1663,(R Z6108 u16 16),Z1663,Z1663⟩,⟨(R u113 Z2510 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3241⟩,⟨⟨Z989,(R (R Z5346 u26 26) u90 90),Z989,Z989⟩,⟨Z1876,(R (R Z6819 u24 24) u88 88),Z1876,Z1876⟩,(R u124 Z2674 124),Z3601⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1383,(R (R Z5627 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2083,Z7159,Z2083,Z2083⟩,Z2868⟩,⟨⟨(R u76 Z489 76),(R (R Z4467 u26 26) u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u78 Z1555 78),Z5763,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2322 109),(R (R Z7426 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z752,Z4732,Z752,Z752⟩,⟨Z1731,(R Z6262 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z1036 u88 88),(R (R Z5436 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1931 109),Z6858,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2726 113),Z3654⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4240,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1411,(R (R Z5648 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2155,(R (R (R Z7295 u16 16) u24 24) u88 88),Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z556 107),Z4514,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,Z5788,Z1591,Z1591⟩,⟨(R u109 Z2358 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3153⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5240 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R (R Z6470 u24 24) u88 88),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z7711 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3392⟩,⟨⟨Z1093,Z5479,Z1093,Z1093⟩,⟨Z1990,(R Z6938 u70 70),Z1990,Z1990⟩,Z2773,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1186 87),(R (R Z5596 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2047,(R Z7010 u70 70),Z2047,Z2047⟩,Z2815⟩,⟨⟨(R u87 Z340 87),Z4368,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1489,Z5694,Z1489,Z1489⟩,⟨(R u107 Z2232 107),(R Z7344 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u45 Z633 45),Z4584,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1618 87),Z5858,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7604 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3207⟩,⟨⟨(R Z957 u23 23),Z5283,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1859,Z6740,Z1859,Z1859⟩,⟨(R u124 Z2659 124),(R Z7836 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1293,(R (R Z5613 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2063,Z7087,Z2063,Z2063⟩,Z2834⟩,⟨⟨Z406,(R (R Z4446 u26 26) u90 90),Z406,Z406⟩,⟨Z1517,Z5737,Z1517,Z1517⟩,⟨(R u45 Z2309 45),(R (R Z7387 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4666,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R Z1672 u88 88),(R Z6168 u64 64),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3255⟩,⟨⟨Z997,Z5353,Z997,Z997⟩,⟨(R Z1885 u108 108),(R (R Z6823 u24 24) u88 88),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R u49 Z2687 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4201 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1389,(R (R Z5632 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2092,(R (R (R Z7176 u16 16) u24 24) u88 88),Z2092,Z2092⟩,Z2877⟩,⟨⟨(R u76 Z500 76),Z4476,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u78 Z1565 78),Z5769,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2326 109),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z773,(R (R Z5209 u26 26) u90 90),Z773,Z773⟩,⟨Z1755,(R (R Z6304 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3305⟩,⟨⟨(R Z1041 u88 88),(R (R Z5441 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1961,(R (R (R Z6889 u24 24) u70 70) u88 88),Z1961,Z1961⟩,Z2749,Z3679⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4262 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1437 u12 12) u26 26) u60 60),Z5657,(R (R (R Z1437 u12 12) u26 26) u60 60),(R (R (R Z1437 u12 12) u26 26) u60 60)⟩,⟨Z2178,(R Z7317 u16 16),Z2178,Z2178⟩,Z2946⟩,⟨⟨(R u76 Z593 76),Z4530,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1602,Z5803,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7534,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5245 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z6478 u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7775 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3412⟩,⟨⟨Z1102,Z5487,Z1102,Z1102⟩,⟨(R Z1994 u70 70),(R Z6962 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2777,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1190 87),(R (R Z5600 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2051,(R (R Z7033 u64 64) u70 70),Z2051,Z2051⟩,Z2819⟩,⟨⟨Z344,(R (R Z4424 u26 26) u90 90),Z344,Z344⟩,⟨Z1496,Z5707,Z1496,Z1496⟩,⟨(R u107 Z2237 107),(R Z7362 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4588,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5982 u24 24) u88 88),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R Z2483 u108 108),Z7613,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3211⟩,⟨⟨(R u87 Z968 87),Z5309,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1863,(R (R Z6781 u24 24) u88 88),Z1863,Z1863⟩,Z2664,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1304 u90 90),(R (R Z5618 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2067 8),(R (R Z7112 u24 24) u88 88),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2846⟩,⟨⟨(R u65 Z440 65),(R (R Z4451 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1523,Z5742,Z1523,Z1523⟩,⟨(R u109 Z2313 109),Z7402,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4688,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1676 u88 88),(R Z6236 u16 16),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3262⟩,⟨⟨Z1004,Z5381,Z1004,Z1004⟩,⟨Z1890,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1890,Z1890⟩,(R u113 Z2708 113),Z3620⟩⟩,⟨⟨⟨Z139,Z4206,Z139,Z139⟩,⟨Z1399,(R (R Z5637 u26 26) u90 90),Z1399,Z1399⟩,⟨(R Z2099 u72 72),(R (R Z7215 u24 24) u88 88),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2887⟩,⟨⟨(R u43 Z530 43),Z4490,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1575,Z5774,Z1575,Z1575⟩,⟨(R u45 Z2330 45),Z7457,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z5214,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1770,(R (R Z6402 u24 24) u88 88),Z1770,Z1770⟩,⟨(R u113 Z2553 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3314⟩,⟨⟨Z1067,Z5453,Z1067,Z1067⟩,⟨Z1966,(R (R (R Z6905 u24 24) u70 70) u88 88),Z1966,Z1966⟩,Z2762,Z3684⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4308,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 Z1448 124),Z5666,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2204 u108 108),(R Z7324 u16 16),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u76 Z599 76),Z4546,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u87 Z1606 87),Z5819,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7569 u24 24) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3185⟩,⟨⟨(R Z904 u26 26),Z5256,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1827 107),(R Z6532 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7781 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3462⟩,⟨⟨Z1112,Z5493,Z1112,Z1112⟩,⟨Z2018,(R (R (R Z6972 u24 24) u70 70) u88 88),Z2018,Z2018⟩,Z2781,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1130,(R (R Z5588 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2026,(R (R (R Z6977 u24 24) u70 70) u88 88),Z2026,Z2026⟩,Z2786⟩,⟨⟨(R Z272 u14 14),Z4322,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1466,Z5678,Z1466,Z1466⟩,⟨(R u43 Z2216 43),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2978⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4565,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1611,Z5842,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7574 u24 24) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3197⟩,⟨⟨Z922,Z5270,Z922,Z922⟩,⟨Z1840,(R Z6652 u64 64),Z1840,Z1840⟩,⟨Z2628,Z7803,Z2628,Z2628⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5606 u26 26) u90 90),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u8 Z2056 8),(R Z7058 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2827⟩,⟨⟨(R u8 Z357 8),(R (R Z4430 u26 26) u90 90),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1504,Z5715,Z1504,Z1504⟩,⟨(R u43 Z2243 43),(R Z7374 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 Z698 78),Z4620,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z6056 u24 24) u70 70) u88 88),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3237⟩,⟨⟨(R u87 Z981 87),(R (R Z5343 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1870,Z6812,Z1870,Z1870⟩,(R u124 Z2671 124),Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1362,(R (R Z5624 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2078,Z7146,Z2078,Z2078⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4464 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u78 Z1548 78),Z5757,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2319 109),(R (R Z7423 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R Z748 u16 16),Z4714,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6256 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3294⟩,⟨⟨Z1029,(R (R Z5433 u26 26) u90 90),Z1029,Z1029⟩,⟨(R u109 Z1924 109),(R Z6855 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2719 113),Z3641⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4224,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1408,(R (R Z5643 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7233 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4506,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1584,Z5781,Z1584,Z1584⟩,⟨(R u45 Z2337 45),(R (R Z7502 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R (R Z5237 u26 26) u90 90),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1775,(R (R Z6462 u24 24) u88 88),Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3328⟩,⟨⟨Z1077,Z5474,Z1077,Z1077⟩,⟨Z1981,(R Z6933 u70 70),Z1981,Z1981⟩,Z2770,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1146 u70 70),(R (R Z5592 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2043,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),Z2043,Z2043⟩,Z2801⟩,⟨⟨(R u8 Z309 8),Z4340,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1473,Z5689,Z1473,Z1473⟩,⟨(R u43 Z2223 43),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2989⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4574,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u87 Z1615 87),Z5848,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2456 u64 64),(R Z7587 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3204⟩,⟨⟨(R Z933 u90 90),Z5275,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,(R (R Z6730 u64 64) u70 70),Z1853,Z1853⟩,⟨(R Z2652 u60 60),(R Z7816 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5610 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2060,(R Z7065 u16 16),Z2060,Z2060⟩,(R u87 Z2831 87)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4440 u26 26) u90 90),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1514,Z5723,Z1514,Z1514⟩,⟨(R u45 Z2300 45),(R Z7384 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u78 Z710 78),Z4648,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1664,(R (R Z6122 u24 24) u88 88),Z1664,Z1664⟩,⟨(R u113 Z2511 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3242⟩,⟨⟨Z991,(R (R Z5347 u26 26) u90 90),Z991,Z991⟩,⟨Z1879,(R (R Z6820 u24 24) u88 88),Z1879,Z1879⟩,Z2677,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3966,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1386,(R (R Z5628 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2086,Z7160,Z2086,Z2086⟩,Z2869⟩,⟨⟨(R u78 Z492 78),(R (R Z4468 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u78 Z1559 78),Z5764,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2323 109),(R (R Z7428 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z756,(R (R Z5195 u26 26) u90 90),Z756,Z756⟩,⟨Z1742,(R Z6272 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u124 Z3301 124)⟩,⟨⟨(R Z1037 u88 88),(R (R Z5437 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1939,(R Z6868 u64 64),Z1939,Z1939⟩,Z2731,Z3670⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4246,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1412,(R (R Z5649 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2175,(R Z7298 u16 16),Z2175,Z2175⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z557 107),Z4516,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1599,Z5796,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7507 u24 24) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3158⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5241 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R (R Z6472 u24 24) u88 88),Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z7736,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3394⟩,⟨⟨Z1095,Z5480,Z1095,Z1095⟩,⟨(R Z1991 u70 70),(R Z6939 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2774,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1187 87),(R (R Z5597 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2048,(R Z7012 u70 70),Z2048,Z2048⟩,Z2816⟩,⟨⟨Z341,(R (R Z4421 u26 26) u90 90),Z341,Z341⟩,⟨Z1490,Z5696,Z1490,Z1490⟩,⟨(R u107 Z2233 107),(R Z7345 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u45 Z634 45),Z4585,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1621,Z5859,Z1621,Z1621⟩,⟨(R (R Z2460 u16 16) u64 64),Z7608,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3208⟩,⟨⟨(R Z958 u23 23),Z5298,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1860,(R (R Z6752 u24 24) u88 88),Z1860,Z1860⟩,⟨Z2661,(R Z7839 u64 64),Z2661,Z2661⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1299,(R (R Z5615 u26 26) u90 90),Z1299,Z1299⟩,⟨(R u8 Z2064 8),(R (R Z7109 u24 24) u88 88),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2840⟩,⟨⟨(R u1 Z414 1),(R (R Z4448 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,Z5738,Z1518,Z1518⟩,⟨(R u45 Z2310 45),(R (R Z7391 u16 16) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4668,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R Z1673 u88 88),(R (R Z6186 u24 24) u88 88),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2515 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3258⟩,⟨⟨Z998,Z5363,Z998,Z998⟩,⟨(R Z1887 u108 108),(R (R Z6824 u24 24) u88 88),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u49 Z2688 49),Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4202 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1390,(R (R Z5633 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2096,(R (R Z7190 u24 24) u88 88),Z2096,Z2096⟩,Z2878⟩,⟨⟨(R u78 Z503 78),Z4480,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1567 u90 90),Z5770,(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u109 Z2327 109),Z7444,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3124 45)⟩,⟨⟨Z774,Z5210,Z774,Z774⟩,⟨Z1756,(R Z6348 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z1063 u23 23),(R (R Z5442 u26 26) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1962,(R Z6893 u70 70),Z1962,Z1962⟩,Z2750,Z3680⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4268,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1445 76),Z5661,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2201,(R (R (R Z7320 u16 16) u24 24) u88 88),Z2201,Z2201⟩,Z2952⟩,⟨⟨(R u76 Z594 76),Z4532,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u87 Z1603 87),Z5805,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2363 109),Z7552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5246 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z7776,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3417⟩,⟨⟨Z1103,Z5488,Z1103,Z1103⟩,⟨(R Z1995 u70 70),(R Z6963 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2778,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1191 87),(R (R Z5601 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2052,(R (R Z7041 u24 24) u88 88),Z2052,Z2052⟩,(R u87 Z2820 87)⟩,⟨⟨(R u87 Z345 87),(R (R Z4425 u26 26) u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1497,Z5708,Z1497,Z1497⟩,⟨(R u107 Z2238 107),(R Z7364 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4592,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z5984 u24 24) u88 88),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R Z2484 u108 108),Z7618,(R Z2484 u108 108),(R Z2484 u108 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u87 Z969 87),(R (R Z5314 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1864,Z6783,Z1864,Z1864⟩,(R u124 Z2665 124),Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1305 u90 90),(R (R Z5619 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2068 8),(R (R Z7114 u24 24) u88 88),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2852⟩,⟨⟨Z455,(R (R Z4452 u26 26) u90 90),Z455,Z455⟩,⟨Z1528,Z5749,Z1528,Z1528⟩,⟨(R u109 Z2314 109),(R (R Z7411 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4690,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R Z1677 u88 88),(R Z6240 u16 16),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u113 Z2519 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3263⟩,⟨⟨Z1005,Z5398,Z1005,Z1005⟩,⟨(R u45 Z1892 45),Z6843,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2712 113),Z3632⟩⟩,⟨⟨⟨Z141,Z4208,Z141,Z141⟩,⟨Z1400,(R (R Z5638 u26 26) u90 90),Z1400,Z1400⟩,⟨(R Z2100 u72 72),(R (R Z7229 u24 24) u88 88),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u43 Z531 43),Z4492,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1576,Z5775,Z1576,Z1576⟩,⟨(R u45 Z2331 45),(R Z7460 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u78 Z806 78),Z5220,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1771,(R (R Z6404 u24 24) u88 88),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3317⟩,⟨⟨(R u87 Z1070 87),Z5457,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1967,(R Z6910 u70 70),Z1967,Z1967⟩,Z2763,Z3686⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z4317 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5668,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u43 Z2210 43),(R (R (R Z7332 u16 16) u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u76 Z602 76),Z4548,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u87 Z1607 87),Z5828,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7570 u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3186⟩,⟨⟨Z906,Z5257,Z906,Z906⟩,⟨(R u107 Z1828 107),(R Z6568 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z7782,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3463⟩,⟨⟨Z1113,Z5498,Z1113,Z1113⟩,⟨Z2020,(R (R (R Z6973 u24 24) u70 70) u88 88),Z2020,Z2020⟩,Z2782,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,(R (R Z5589 u26 26) u90 90),Z1139,Z1139⟩,⟨Z2028,(R (R (R Z6978 u24 24) u70 70) u88 88),Z2028,Z2028⟩,Z2787⟩,⟨⟨Z300,Z4324,Z300,Z300⟩,⟨Z1467,Z5682,Z1467,Z1467⟩,⟨(R u43 Z2218 43),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 Z2983 124)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4566,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u87 Z1612 87),Z5843,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7575 u24 24) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3198⟩,⟨⟨(R Z930 u90 90),Z5271,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1849,(R Z6672 u64 64),Z1849,Z1849⟩,⟨Z2641,Z7805,Z2641,Z2641⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5607 u26 26) u90 90),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2057,(R Z7061 u16 16),Z2057,Z2057⟩,(R u87 Z2828 87)⟩,⟨⟨(R u8 Z360 8),(R (R Z4432 u26 26) u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1506,Z5716,Z1506,Z1506⟩,⟨(R u43 Z2244 43),(R (R Z7376 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 Z700 78),Z4624,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1654,(R (R Z6098 u64 64) u70 70),Z1654,Z1654⟩,⟨(R u113 Z2508 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3238⟩,⟨⟨Z982,(R (R Z5344 u26 26) u90 90),Z982,Z982⟩,⟨Z1873,Z6813,Z1873,Z1873⟩,(R u124 Z2672 124),Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1363,(R (R Z5625 u26 26) u90 90),Z1363,Z1363⟩,⟨Z2080,Z7152,Z2080,Z2080⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R Z4465 u26 26) u90 90),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R u78 Z1553 78),Z5759,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2320 109),(R (R Z7424 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R Z749 u16 16),Z4716,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6258 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u124 Z3295 124)⟩,⟨⟨Z1030,(R (R Z5434 u26 26) u90 90),Z1030,Z1030⟩,⟨(R u109 Z1925 109),Z6856,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2720 113),Z3652⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4232,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1409,(R (R Z5645 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z551 107),Z4508,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1585,Z5784,Z1585,Z1585⟩,⟨(R u109 Z2356 109),(R (R Z7503 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R (R Z5238 u26 26) u90 90),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1778,(R (R Z6464 u24 24) u88 88),Z1778,Z1778⟩,⟨Z2574,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2574,Z2574⟩,Z3337⟩,⟨⟨(R u87 Z1082 87),Z5475,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1983,(R (R (R Z6934 u24 24) u70 70) u88 88),Z1983,Z1983⟩,Z2771,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5593 u26 26) u90 90),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2044,(R Z7001 u70 70),Z2044,Z2044⟩,Z2804⟩,⟨⟨Z315,Z4356,Z315,Z315⟩,⟨Z1475,Z5691,Z1475,Z1475⟩,⟨(R u43 Z2224 43),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2997 u90 90)⟩,⟨⟨Z618,Z4576,Z618,Z618⟩,⟨(R u87 Z1616 87),Z5852,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2457 u16 16),Z7597,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3205⟩,⟨⟨(R Z934 u90 90),Z5276,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,(R Z6732 u16 16),Z1856,Z1856⟩,⟨(R Z2653 u60 60),Z7819,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R (R Z5611 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2061,(R (R Z7067 u16 16) u64 64),Z2061,Z2061⟩,(R u87 Z2832 87)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4442 u26 26) u90 90),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1515,Z5724,Z1515,Z1515⟩,⟨(R u45 Z2301 45),(R Z7385 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u78 Z713 78),Z4650,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1667,Z6148,Z1667,Z1667⟩,⟨(R u113 Z2512 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3246⟩,⟨⟨Z992,(R (R Z5350 u26 26) u90 90),Z992,Z992⟩,⟨Z1882,(R (R Z6821 u24 24) u88 88),Z1882,Z1882⟩,Z2681,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4192,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1387,(R (R Z5630 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2087,(R Z7162 u64 64),Z2087,Z2087⟩,Z2872⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4472,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1560,Z5766,Z1560,Z1560⟩,⟨(R u109 Z2324 109),(R (R Z7429 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z758,Z5198,Z758,Z758⟩,⟨Z1749,(R Z6276 u16 16),Z1749,Z1749⟩,⟨(R u49 Z2531 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z1038 u88 88),(R (R Z5438 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1943,(R Z6873 u64 64),Z1943,Z1943⟩,Z2734,Z3672⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4248,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1413,(R (R Z5652 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2176,(R (R Z7306 u16 16) u64 64),Z2176,Z2176⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z558 107),Z4520,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1600 87),Z5800,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2360 109),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3176⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5242 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R (R Z6474 u24 24) u88 88),Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z7754,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3395⟩,⟨⟨Z1100,Z5481,Z1100,Z1100⟩,⟨(R Z1992 u70 70),(R Z6942 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2775,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1188 87),(R (R Z5598 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2049,(R Z7016 u70 70),Z2049,Z2049⟩,(R u87 Z2817 87)⟩,⟨⟨(R u87 Z342 87),(R (R Z4422 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1493,Z5697,Z1493,Z1493⟩,⟨(R u107 Z2234 107),(R Z7353 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4586,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1625,Z5862,Z1625,Z1625⟩,⟨Z2481,(R Z7611 u64 64),Z2481,Z2481⟩,Z3209⟩,⟨⟨(R Z959 u23 23),Z5301,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1861,(R (R (R Z6767 u16 16) u24 24) u88 88),Z1861,Z1861⟩,⟨(R u124 Z2662 124),(R Z7841 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1301 u90 90),(R (R Z5616 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2065 8),(R (R Z7110 u24 24) u88 88),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2841⟩,⟨⟨(R u65 Z434 65),(R (R Z4449 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1519,Z5739,Z1519,Z1519⟩,⟨(R u45 Z2311 45),(R (R Z7394 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u78 Z720 78),Z4680,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1674,(R (R Z6188 u24 24) u88 88),Z1674,Z1674⟩,⟨(R u113 Z2516 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3260⟩,⟨⟨Z999,Z5372,Z999,Z999⟩,⟨(R Z1888 u108 108),(R (R Z6825 u24 24) u88 88),(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R u49 Z2694 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4203 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,(R (R Z5634 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2097 u72 72),Z7195,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2880⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨Z1572,Z5772,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z7453,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3125 45)⟩,⟨⟨Z775,Z5211,Z775,Z775⟩,⟨Z1768,(R (R Z6356 u24 24) u88 88),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z1064 u23 23),Z5446,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1964,(R Z6897 u70 70),Z1964,Z1964⟩,Z2751,Z3682⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4272,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u124 Z1446 124),Z5662,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2202 u108 108),(R Z7321 u16 16),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z2963⟩,⟨⟨(R u76 Z596 76),Z4536,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1604,Z5812,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7567 u24 24) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5247,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z7777,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3418⟩,⟨⟨Z1104,Z5490,Z1104,Z1104⟩,⟨Z1996,(R Z6967 u70 70),Z1996,Z1996⟩,Z2779,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1192 87),(R (R Z5602 u26 26) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u8 Z2053 8),(R Z7054 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2821⟩,⟨⟨(R u87 Z346 87),(R (R Z4426 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1499,Z5710,Z1499,Z1499⟩,⟨(R u107 Z2239 107),(R (R Z7369 u16 16) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u109 Z660 109),Z4596,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6026 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z971,(R (R Z5340 u26 26) u90 90),Z971,Z971⟩,⟨Z1866,(R (R Z6794 u24 24) u88 88),Z1866,Z1866⟩,Z2667,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1306,(R (R Z5620 u26 26) u90 90),Z1306,Z1306⟩,⟨(R u8 Z2069 8),(R (R Z7116 u24 24) u88 88),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z2861 u64 64)⟩,⟨⟨Z459,(R (R Z4454 u26 26) u90 90),Z459,Z459⟩,⟨Z1534,Z5754,Z1534,Z1534⟩,⟨(R u109 Z2315 109),Z7414,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1678,(R Z6244 u16 16),Z1678,Z1678⟩,⟨(R u113 Z2520 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u124 Z3291 124)⟩,⟨⟨Z1009,Z5411,Z1009,Z1009⟩,⟨(R u45 Z1905 45),Z6849,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2713 113),Z3633⟩⟩,⟨⟨⟨(R u8 Z153 8),Z4212,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1403,(R (R Z5639 u26 26) u90 90),Z1403,Z1403⟩,⟨(R Z2101 u72 72),(R (R Z7230 u24 24) u88 88),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4496,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1578,Z5777,Z1578,Z1578⟩,⟨(R u45 Z2332 45),Z7464,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u78 Z807 78),Z5221,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1772,(R (R Z6456 u24 24) u88 88),Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3324⟩,⟨⟨(R u87 Z1071 87),Z5460,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1969,(R (R (R (R Z6920 u16 16) u24 24) u70 70) u88 88),Z1969,Z1969⟩,Z2764,Z3688⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R Z4318 u26 26) u90 90),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u124 Z1457 124),Z5670,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2212 43),(R (R (R Z7333 u16 16) u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R u76 Z603 76),Z4552,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1608,Z5831,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7571 u24 24) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3188⟩,⟨⟨(R Z907 u26 26),Z5258,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1830 107),Z6602,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),(R Z7790 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3464⟩,⟨⟨Z1114,Z5504,Z1114,Z1114⟩,⟨Z2021,(R (R (R Z6974 u24 24) u70 70) u88 88),Z2021,Z2021⟩,Z2783,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28503 ok28503)
