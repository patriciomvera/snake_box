import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s38163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743073) (lf 57349) (lf 57349)) (node (lf 999903581552427150) (lf 79172353622032) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860077) (lf 950356287794053132) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 8560136003903971360780) (lf 16980386013) (lf 16980386013))) (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 327708) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15503794375) (lf 1044957720237375526) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 7010564470111323176980) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3457359) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176328683662) (lf 954862082686615592) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929465358) (lf 127557509644368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 1071946878650286116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148056213) (lf 116561655005256) (lf 12148056213) (lf 12148056213)) (node (lf 2023641) (lf 8781496930589865377800) (lf 2023641) (lf 2023641)) (node (lf 2105589) (lf 855780691592855600) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 102264245534736) (lf 1351843) (lf 1351843)) (node (lf 138551150198964) (lf 950362884998135822) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345474265) (lf 6493920524759159963662) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 900803498022609028) (lf 3309873) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538124898317) (lf 837768490630152220) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147973) (lf 1153037514493132842) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040680) (lf 1153002877057892372) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9346855575561) (lf 3490139) (lf 9346855575561) (lf 9346855575561)) (node (lf 30240126951443) (lf 98967589650476) (lf 30240126951443) (lf 30240126951443)) (node (lf 62128917192783) (lf 7231754255613330292744) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 8560090982201348735014) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 1597468) (lf 10671562903) (lf 10671562903)) (node (lf 12819292327) (lf 123159530176596) (lf 12819292327) (lf 12819292327)) (node (lf 6510288921) (lf 6051171644292049518604) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 846774591849726002) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 927820695592353808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292319) (lf 1004393987374891044) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 792711605111881742) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (node (lf 11879686309) (lf 109958679560220) (lf 11879686309) (lf 11879686309)) (node (lf 99740291179273090748661770) (lf 1153044111965552688) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846282987) (lf 8560054952304818077732) (lf 16846282987) (lf 16846282987))) (node (node (lf 3288473609) (lf 3342697) (lf 3288473609) (lf 3288473609)) (node (lf 133602945163411) (lf 8264979113515059462196) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745107) (lf 7010501413119470108680) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 792726998274670634) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280490633) (lf 12215148598) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576115755) (lf 8265069198701746569292) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 6272631652368769122316) (lf 1007699) (lf 1007699)) (node (lf 14020102025498824769596) (lf 1044938474622943292) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 1098994318561935396) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 6936714443421567451156) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3293509) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040468623) (lf 102265185058846) (lf 16040468623) (lf 16040468623)) (node (lf 12249052440094493409292) (lf 122608163618876) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1135035764260307116) (lf 9445534696641506197540) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299797) (lf 123157516910646) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 765686708812726280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 9445615764733333897258) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537051025421) (lf 1597552) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911276699) (lf 950362884595482632) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 765688907835981836) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186097745982) (lf 1071964470836330564) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 90119) (lf 17249067233) (lf 90119) (lf 90119)) (node (lf 6509813789) (lf 774698303698042896) (lf 6509813789) (lf 6509813789)) (node (lf 68723570810909) (lf 1004406080392364044) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232471756) (lf 855760900383555596) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 84122371432583) (lf 3162411) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 116553870016540) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 950356289807319082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 7231970434992514236436) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 3424597) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672337) (lf 13422362664) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978770998051014) (lf 140751649374288) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856716849) (lf 9003056033251550101540) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136316053) (lf 89619861667856) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 139651399532616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728663) (lf 855758701360300040) (lf 1728663) (lf 1728663)) (node (lf 2105577) (lf 8560172052492199690288) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 116557896908816) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 950349691261059092) (lf 34638576148511) (lf 34638576148511)) (node (lf 140752589668572) (lf 9445471634152094990350) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 2885787659) (lf 3277107) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 12482723868) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 1004406082808283184) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960214593576) (lf 6272640672762163413028) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1140973577) (lf 3440993) (lf 1140973577) (lf 1140973577)) (node (lf 63225878470707) (lf 109962706092076) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843418185) (lf 6493893499862860808200) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 8781496947082539794470) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 10603487262) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 15033303136) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777877) (lf 6936615359831718608908) (lf 1777877) (lf 1777877)) (node (lf 17114816699) (lf 9445579740334361378866) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 927825091356753944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196298398) (lf 1004399484933111844) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925351) (lf 7231970431693979353102) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3244349) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611185293) (lf 1135019264605519900) (lf 11611185293) (lf 11611185293)) (node (lf 15772278987) (lf 1004406082942500914) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 7010555471708161441828) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015053) (lf 3285391) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929043885775664726162) (lf 116560312827956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 9445471630853560107016) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 9445525692740786323498) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 1008919573745631310) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608356753915930) (lf 7231862344203410636812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249050869) (lf 8781695117560772362300) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 113259898847256) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 1153011673151037476) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 8560027921910960783380) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3424585) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819193999) (lf 116558836432926) (lf 12819193999) (lf 12819193999)) (node (lf 14832738501) (lf 1098994320172548156) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574823) (lf 8560136017098110894116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950764670996) (lf 109963645616186) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9003002017000365523092) (lf 7231916385199915925512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023607) (lf 9003056036550084984874) (lf 2023607) (lf 2023607))) (node (node (lf 33537050976269) (lf 17047249022) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 116007604191240) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 6936768482219049484300) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985919) (lf 1099005860212703312) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1946361873) (lf 79172353720336) (lf 1946361873) (lf 1946361873)) (node (lf 95509714816837451367415836) (lf 1071972719187050508) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 778271) (lf 9445615748240659480588) (lf 778271) (lf 778271))) (node (node (lf 110510650499205) (lf 3309867) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772115115) (lf 819749693805658140) (lf 15772115115) (lf 15772115115)) (node (lf 48933166948361) (lf 1004406082405629994) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 9002857866071852417044) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892722831) (lf 3359063) (lf 13892722831) (lf 13892722831)) (node (lf 11216124826914660876304) (lf 15033172008) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092016033906830) (lf 1099009165123027054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926083956785) (lf 6936741474914936373286) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 954862087250813074) (lf 1008913528579162128) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65425170161715) (lf 13691125836) (lf 65425170161715) (lf 65425170161715)) (node (lf 1630359) (lf 9002893888271801679880) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 1044931877553176624) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3178765) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 139647641436176) (lf 55528894308389) (lf 55528894308389)) (node (lf 1432179320012849182) (lf 950357387842568212) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 942181) (lf 8560036925811680657422) (lf 942181) (lf 942181))) (node (node (lf 10403029131) (lf 3391797) (lf 10403029131) (lf 10403029131)) (node (lf 11879686315) (lf 13825064988) (lf 11879686315) (lf 11879686315)) (node (lf 972888033719779464) (lf 122607358312496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 7010510435711887654948) (lf 1925227) (lf 1925227))) (node (node (lf 5435957263) (lf 3162467) (lf 5435957263) (lf 5435957263)) (node (lf 92487031319405306755432466) (lf 123156845821996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843418129) (lf 9445372551661757775880) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329300565) (lf 1044926379995037734) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6715326495144419672198) (lf 1008913529518686238) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499317) (lf 17046683760) (lf 1499317) (lf 1499317)) (node (lf 15101272217) (lf 9445372553860781031436) (lf 15101272217) (lf 15101272217)) (node (lf 2072701) (lf 1098976173398556722) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 11074183301) (lf 11074183301)) (node (lf 10846928731713944436742) (lf 1143997876691763224) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1630403) (lf 1004406082002976804) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9002857862773317533710) (lf 1990891) (lf 1990891))) (node (node (lf 80999653353768227677749252) (lf 3211583) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243179) (lf 810734797835272222) (lf 12819243179) (lf 12819243179)) (node (lf 42336231399437) (lf 1071972721737187378) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980418765) (lf 8781442902787499622436) (lf 16980418765) (lf 16980418765))) (node (node (lf 79724123619464) (lf 3441009) (lf 79724123619464) (lf 79724123619464)) (node (lf 33538661834789) (lf 139650057355316) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632900) (lf 6936723444023752441864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 846770193803214890) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671579283) (lf 13826023502) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559979) (lf 950340894362599432) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 9445471633052583362572) (lf 2056413) (lf 2056413)) (node (lf 16980549821) (lf 9445831947411052724284) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128485) (lf 138548666662936) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 1004399485067329574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 6494019607249497178132) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401546) (lf 3375437) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583335) (lf 139648580960286) (lf 16040583335) (lf 16040583335)) (node (lf 1695823) (lf 1153044112770859068) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573222) (lf 7231979450987862016036) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154611) (lf 123157785346106) (lf 16443154611) (lf 16443154611)) (node (lf 680007) (lf 6936777487219280986120) (lf 680007) (lf 680007)) (node (lf 17114783927) (lf 9002812845468741419056) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228112399) (lf 684626310882066448) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150619963546) (lf 1071972718918615048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 8781442889593360089100) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 9445804950002544263272) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 7600833256674315042832) (lf 303139) (lf 303139)) (node (lf 139100906021037) (lf 950349690858405902) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826975) (lf 1152998479011381260) (lf 1826975) (lf 1826975))) (node (node (lf 7379382255801213173892) (lf 3506477) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 927836086473162780) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135164195684672269221896) (lf 122606955659306) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 9445588731040941719572) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 3359067) (lf 13892706439) (lf 13892706439)) (node (lf 11879686289) (lf 954873077803057192) (lf 11879686289) (lf 11879686289)) (node (lf 44535523155985) (lf 6272523563778688778248) (lf 44535523155985) (lf 44535523155985)) (node (lf 111225898279995991730552880) (lf 792724799251415078) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2080579607) (lf 107214866432028) (lf 2080579607) (lf 2080579607)) (node (lf 12819292339) (lf 123159127523406) (lf 12819292339) (lf 12819292339)) (node (lf 6510288981) (lf 1152996279988125704) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 9445777897618454413360) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 7600977371862391160848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866551) (lf 1071972719723921428) (lf 140200551866551) (lf 140200551866551)) (node (lf 942187) (lf 6567833601843698991118) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3408183) (lf 13624270987) (lf 13624270987)) (node (lf 12684992683) (lf 16912449564) (lf 12684992683) (lf 12684992683)) (node (lf 1044953874296242312) (lf 1071972721602969648) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1958123) (lf 6494019616045590200356) (lf 1958123) (lf 1958123))) (node (node (lf 44531361882121) (lf 3342691) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 918828889500385324) (lf 133603213615283) (lf 133603213615283)) (node (lf 62128917192721) (lf 6272631650169745866760) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724904574675183108148) (lf 9003083055948826001446) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84122774184073) (lf 11544059948) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 918844282663174216) (lf 1531963) (lf 1531963)) (node (lf 761939) (lf 6936642381429482881036) (lf 761939) (lf 761939)) (node (lf 14020102025499227619420) (lf 9445588753031174275132) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 900803493189976088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530505183301) (lf 122606553006116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990819) (lf 1071934784022380558) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879637135) (lf 6641602572536254922782) (lf 11879637135) (lf 11879637135)) (node (lf 100344237589254090412032012) (lf 950363987596787772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554170441932) (lf 7010564478907416199204) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 96766755176584) (lf 3178869) (lf 96766755176584) (lf 96766755176584)) (node (lf 64324987412517) (lf 109963377180726) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510599237781) (lf 9445480638052814864392) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664330421) (lf 9445579735936314867754) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12550627467) (lf 15033720928) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 1004393985495842824) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 9445480640251838119948) (lf 1728715) (lf 1728715)) (node (lf 70927023792239) (lf 1098982770468323390) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 40134925950983) (lf 3162407) (lf 40134925950983) (lf 40134925950983)) (node (lf 10920940892388331913224) (lf 774706000279355420) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5302198343) (lf 950363986120392742) (lf 5302198343) (lf 5302198343)) (node (lf 1876133) (lf 9445498659048394145812) (lf 1876133) (lf 1876133))) (node (node (lf 9961376916589078724614) (lf 3490125) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176731369638) (lf 954857684640038952) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 61028197556239) (lf 1098994320306765886) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718439) (lf 9445588739837034741796) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322573461) (lf 9298167921729048674362) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 7010609499510527197192) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249001705) (lf 8560136023695180660784) (lf 17249001705) (lf 17249001705))) (node (node (lf 105014032031887) (lf 9663905808) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504365) (lf 950349690724188172) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241755165) (lf 801717704855011340) (lf 6241755165) (lf 6241755165)) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 90117) (lf 70926889525345) (lf 90117) (lf 90117)) (node (lf 8191210140077751713934) (lf 711647908646338576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860061) (lf 1004399483322499084) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832804045) (lf 8781496932788888633356) (lf 14832804045) (lf 14832804045))) (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 109955994943516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13490512007) (lf 1071972720931880998) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 801722102901522452) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956875) (lf 3293521) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 12214255656) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 127550328922192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913457) (lf 1098968476817162276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 878285499884830736) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443154597) (lf 123158724870216) (lf 16443154597) (lf 16443154597)) (node (lf 1777815) (lf 9002857859474782650376) (lf 1777815) (lf 1777815)) (node (lf 2007273) (lf 8560145030894435418160) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1204363) (lf 3326211) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 109960827043856) (lf 1368227) (lf 1368227)) (node (lf 138551150198956) (lf 1004406080526581774) (lf 138551150198956) (lf 138551150198956)) (node (lf 1153045214564942040) (lf 6936642382528994508814) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1138699) (lf 3162419) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 12080021532) (lf 33538393350181) (lf 33538393350181)) (node (lf 110514274869385) (lf 950357389721616432) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 9003056024455457079316) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 3318163) (lf 1140973581) (lf 1140973581)) (node (lf 63225610018867) (lf 6863008545114027376684) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750412305) (lf 630578719991365640) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 7231970444888118886438) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 123158389325852) (lf 10268893319) (lf 10268893319)) (node (lf 12819292311) (lf 14227996756) (lf 12819292311) (lf 12819292311)) (node (lf 5973286937) (lf 6124958620587021942796) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 8560136024794692288562) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 1008885488885170192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325175) (lf 950352990869733412) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 9002803819577788989454) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3506491) (lf 24740957888523) (lf 24740957888523)) (node (lf 12685025453) (lf 927853678659469340) (lf 12685025453) (lf 12685025453)) (node (lf 13893214411) (lf 846774592051052594) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 8781415881189735350308) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 3162479) (lf 5435957257) (lf 5435957257)) (node (lf 133603213598867) (lf 109963242962996) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728707) (lf 7231862342004387381256) (lf 1728707) (lf 1728707)) (node (lf 16443662517) (lf 8560081977201117233194) (lf 16443662517) (lf 16443662517))) (node (node (lf 14563877013) (lf 13087719478) (lf 14563877013) (lf 14563877013)) (node (lf 34638576115739) (lf 927853680941187148) (lf 34638576115739) (lf 34638576115739)) (node (lf 1007691) (lf 6493992581253686394892) (lf 1007691) (lf 1007691)) (node (lf 17249050875) (lf 1071960072789819452) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 1099000915631702052) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 7010501419716539875348) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3342661) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819194023) (lf 109961766567966) (lf 12819194023) (lf 12819194023)) (node (lf 13758980293) (lf 1044951124644003900) (lf 13758980293) (lf 13758980293)) (node (lf 138553767592108) (lf 7010609514903689986084) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 12214730806) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 8560054936911655288840) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023667) (lf 1044928579018293290) (lf 2023667) (lf 2023667))) (node (node (lf 1946329101) (lf 16912769148) (lf 1946329101) (lf 1946329101)) (node (lf 105015911211163) (lf 1004406080123928584) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 8560054939110678544396) (lf 2056347) (lf 2056347)) (node (lf 115457138711701987074490430) (lf 1153029265336959044) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 155655) (lf 155655)) (node (lf 2080579601) (lf 9664004112) (lf 2080579601) (lf 2080579601)) (node (lf 68723570745373) (lf 950367282910494732) (lf 68723570745373) (lf 68723570745373)) (node (lf 794719) (lf 9002866868873060663308) (lf 794719) (lf 794719))) (node (node (lf 110510650499207) (lf 3195179) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772000427) (lf 7516520476) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 1004399485335765034) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 846758099175309332) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3473749) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695639569) (lf 13690830888) (lf 62125695639569) (lf 62125695639569)) (node (lf 999912930287337614) (lf 140752454680656) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084153425) (lf 9445777891021384646692) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117110136283269) (lf 878304191582781456) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 113263388508236) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 8560145008904202862600) (lf 1827015) (lf 1827015)) (node (lf 2105561) (lf 8781532981377116962864) (lf 2105561) (lf 2105561)))) (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 123154966773776) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705591) (lf 950350790772703252) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589668568) (lf 6494001589552452780046) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 2885804043) (lf 3309875) (lf 2885804043) (lf 2885804043)) (node (lf 11068316686594672508964) (lf 954865381221548060) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 128106595131529) (lf 950367285326413872) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 6494001601647080685604) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175854089) (lf 3473761) (lf 26939175854089) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 112161729380396) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388905489) (lf 6936615357632695353352) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329415253) (lf 9002857875967457067046) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546503) (lf 10940039198) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 138553498501216) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 7010402336126691033100) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 855781791104483378) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 954846689523630104) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 950357388916310052) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 846754800640425998) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3277117) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992653) (lf 113257214492700) (lf 12684992653) (lf 12684992653)) (node (lf 13893197963) (lf 950363986925699122) (lf 13893197963) (lf 13893197963)) (node (lf 16980467917) (lf 7231916400593078714404) (lf 16980467917) (lf 16980467917))) (node (node (lf 97316511015049) (lf 3342703) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061900174174208146) (lf 123157382692916) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610133) (lf 6272640657369000624136) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549845) (lf 9445534699940041080874) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080612379) (lf 13423370312) (lf 2080612379) (lf 2080612379)) (node (lf 94905178124558541550665754) (lf 9371954912317672259668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827037) (lf 738667310071709708) (lf 1827037) (lf 1827037)) (node (lf 17249050845) (lf 9003056046445689634876) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128487) (lf 116558433779736) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289221) (lf 1153044111160246308) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 9002749779680795328532) (lf 6778560549) (lf 6778560549))) (node (node (lf 774698310208405636) (lf 3457353) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583339) (lf 123155906297886) (lf 16040583339) (lf 16040583339)) (node (lf 13758931085) (lf 1099000917242314812) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574799) (lf 8781496945983028166692) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058227) (lf 112162668904506) (lf 12685058227) (lf 12685058227)) (node (lf 729171) (lf 792708306576998408) (lf 729171) (lf 729171)) (node (lf 17114783987) (lf 9445777894319919530026) (lf 17114783987) (lf 17114783987))) (node (node (lf 51129237020685) (lf 1008918477656555596) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 122604673957896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321741) (lf 7231916387398939181068) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 1153049056546455632) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 1106053) (lf 1106053)) (node (lf 6509797401) (lf 1134986279256391696) (lf 6509797401) (lf 6509797401)) (node (lf 11658900734476825231388) (lf 1098994316951322636) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1843423) (lf 1044912086343876620) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370117) (lf 3326251) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633913990596238000266) (lf 11543085084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 950363986388828202) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 9445579723841686962196) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3424599) (lf 10671480971) (lf 10671480971)) (node (lf 1369155862660481040) (lf 917544) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 44535523156041) (lf 1153052361456877678) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577380161132323209296) (lf 8560054953404329705510) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7822230218758660702340) (lf 10939990040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 138552156323916) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023575) (lf 1044909887320621064) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 1098975073886928944) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 7527172381168909221904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1432213954964701214) (lf 950362885400789012) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 827459) (lf 6936741461720796839950) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3424565) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 14227767324) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 1044931877553201200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255299691) (lf 747687703466000420) (lf 8255299691) (lf 8255299691))) (node (node (lf 44533509398543) (lf 3195235) (lf 44533509398543) (lf 44533509398543)) (node (lf 102816619602099) (lf 11543642156) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192777) (lf 6936642379230459625480) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329169461) (lf 1153012772662542374) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 1335336) (lf 1253401) (lf 1253401)) (node (lf 1499289) (lf 139654889193596) (lf 1499289) (lf 1499289)) (node (lf 1777865) (lf 6051198665889813790732) (lf 1777865) (lf 1777865)) (node (lf 68727732084797) (lf 1153019369732309042) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192706764834) (lf 711652306692849688) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663171) (lf 950363985986175012) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9445579720543152078862) (lf 1925315) (lf 1925315))) (node (node (lf 81000833945388945089052676) (lf 3244351) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879669903) (lf 10603528222) (lf 11879669903) (lf 11879669903)) (node (lf 44535388872717) (lf 1098994319501459506) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980418733) (lf 9002803831672416895012) (lf 16980418733) (lf 16980418733))) (node (node (lf 792713258540826760) (lf 3457393) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538661834773) (lf 7822338320538517733428) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762089264516544363790356) (lf 7010510420318724866056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443416757) (lf 8560136020396645777450) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671579275) (lf 14228414548) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559963) (lf 950349690455752712) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810587) (lf 6936723446222775697420) (lf 1810587) (lf 1810587)) (node (lf 16980353213) (lf 882809985938522174) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 139648178307096) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 950357389050527782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 6936741465019331723284) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3391821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040386703) (lf 9371873817837565493278) (lf 16040386703) (lf 16040386703)) (node (lf 44535523139655) (lf 104459175329854) (lf 44535523139655) (lf 44535523139655)) (node (lf 13503521126143666995278) (lf 855774094523088932) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 12483166266) (lf 103915996995733) (lf 103915996995733)) (node (lf 974931) (lf 801715505831755784) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 9445534703238575964208) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664369572064459407374) (lf 83572547584016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 1098994316682887176) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369941) (lf 9002803818478277361676) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 9445831971600308535400) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 98965710602256) (lf 319523) (lf 319523)) (node (lf 139100905971885) (lf 950350790370050062) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 9445777877827245113356) (lf 1843297) (lf 1843297))) (node (node (lf 900799099506311300) (lf 3178801) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 954857684640038940) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754491495030974873608) (lf 1044951123436044330) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9076870068535266164902) (lf 1044916484390387732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892837519) (lf 3391835) (lf 13892837519) (lf 13892837519)) (node (lf 11879678096) (lf 1008919572671741992) (lf 11879678096) (lf 11879678096)) (node (lf 53331750412361) (lf 6493884492663606050824) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161131920359472) (lf 8560081975002093977638) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 3691192343) (lf 286748) (lf 3691192343) (lf 3691192343)) (node (lf 12282388647) (lf 13825343566) (lf 12282388647) (lf 12282388647)) (node (lf 5973385289) (lf 9003056017858387312648) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 9445804919216218685488) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 8265060158517142978576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 1098994317488193556) (lf 12819325087) (lf 12819325087)) (node (lf 876611) (lf 6936768483318561112078) (lf 876611) (lf 876611))) (node (node (lf 11476885643) (lf 3424567) (lf 11476885643) (lf 11476885643)) (node (lf 11611234445) (lf 17046683676) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 1098994319367241776) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 6936741473815424745508) (lf 2056427) (lf 2056427))) (node (node (lf 3288473613) (lf 3211625) (lf 3288473613) (lf 3288473613)) (node (lf 133602810945683) (lf 927836088755142700) (lf 133602810945683) (lf 133602810945683)) (node (lf 101553901283135817486237712) (lf 6493992579054663139336) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 112434676543674628493180980) (lf 9445831935316424818726) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10268893333) (lf 13087637548) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399027) (lf 8265069196502723313736) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 7231790286609372577804) (lf 761931) (lf 761931)) (node (lf 14020102025499227619388) (lf 882808886426894396) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 1006706695) (lf 1006706695)) (node (lf 12282290311) (lf 1008889885857480728) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 1044951123033391140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 1152999578523009038) (lf 1597603) (lf 1597603))) (node (node (lf 81000834017453136398098436) (lf 3195205) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040468647) (lf 94568603549726) (lf 16040468647) (lf 16040468647)) (node (lf 12248998395249496195084) (lf 950367286131720252) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 138554170441900) (lf 801730898994544676) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 112162400469046) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307415701) (lf 6494019600652427411464) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298262528114529304756) (lf 9445588743135569625130) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 837756402512576650) (lf 15033172035) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001394393267) (lf 950352988990685192) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 6494019602851450667020) (lf 2056403) (lf 2056403)) (node (lf 70927023726655) (lf 1153025966802075710) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 10603446300) (lf 1400875) (lf 1400875)) (node (lf 6912811079) (lf 950367284655325222) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 6936768486617095995412) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593089371192508422) (lf 3359055) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071953479747289230) (lf 837768490630152232) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 61028197523471) (lf 116011630723140) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718415) (lf 882795692287361060) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 3408255) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058213) (lf 9371954898024021098554) (lf 12685058213) (lf 12685058213)) (node (lf 1777875) (lf 7231970428395444469768) (lf 1777875) (lf 1777875)) (node (lf 2105591) (lf 8781496952580097933360) (lf 2105591) (lf 2105591))) (node (node (lf 999886538786652302) (lf 918813493921284112) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064504349) (lf 1004392886252634124) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369885) (lf 7010609501709550452748) (lf 8389369885) (lf 8389369885)) (lf 2105473))))) (node (node (node (node (node (lf 155653) (lf 17249067261) (lf 155653) (lf 155653)) (node (lf 2080612377) (lf 6346391609265000529936) (lf 2080612377) (lf 2080612377)) (node (lf 33538661785629) (lf 950357387305697292) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353237) (lf 9002857861673805905932) (lf 16980353237) (lf 16980353237))) (node (node (lf 79791760605864921497911300) (lf 3424553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736881380117200906) (lf 112155286634524) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503843527) (lf 1098994318696153126) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 9002812830075578630164) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 3375445) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941055115281) (lf 927841584031383592) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405532717199) (lf 130856044576848) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084202577) (lf 1153011673150914596) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136283283) (lf 107212047613968) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 13422690376) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728711) (lf 9445579717244617195528) (lf 1728711) (lf 1728711)) (node (lf 2007257) (lf 9445588746434104508464) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 112159850332176) (lf 1400995) (lf 1400995)) (node (lf 138551150149804) (lf 950363984509779982) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709958095064) (lf 6936714440123032567822) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1006739467) (lf 3195187) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 837769590141796380) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 1004400585250062384) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 9445804903823055896596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854093) (lf 3375457) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439150206995) (lf 100067101294636) (lf 32439150206995) (lf 32439150206995)) (node (lf 62127843434513) (lf 8559919828922833928200) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 846767994779959334) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 10939662364) (lf 12282175639) (lf 12282175639)) (node (lf 16577454263) (lf 138552693194836) (lf 16577454263) (lf 16577454263)) (node (lf 15101272277) (lf 6272532573176966791180) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 8781496953679609561138) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 774702701744455704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551833759) (lf 1004396186398179364) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 9445525677347623534606) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3522875) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879686285) (lf 954875276826345500) (lf 11879686285) (lf 11879686285)) (node (lf 15772262603) (lf 950362887414054962) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 9445498667844487168036) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 3211631) (lf 44533509398537) (lf 44533509398537)) (node (lf 6863008549520194945170) (lf 112162266251316) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990867) (lf 738665111048454152) (lf 1990867) (lf 1990867)) (node (lf 139104664576213) (lf 8781442906086034505770) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14563877001) (lf 12483584058) (lf 14563877001) (lf 14563877001)) (node (lf 67624193450035) (lf 1008918474234003532) (lf 67624193450035) (lf 67624193450035)) (node (lf 614427) (lf 6936714439023520940044) (lf 614427) (lf 614427)) (node (lf 16980599029) (lf 1098981670956695612) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 1153011673150939172) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 7231862348601457147924) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 3375433) (lf 112709673787525) (lf 112709673787525)) (node (lf 11476983951) (lf 112160789856286) (lf 11476983951) (lf 11476983951)) (node (lf 112713566560397) (lf 1071972722408276028) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7231970443788607258660) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 11363464594523139899412) (lf 138550679928886) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9003002018649834406036) (lf 9445498652451324379144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089207) (lf 1098971775352045610) (lf 2089207) (lf 2089207))) (node (node (lf 4093878293) (lf 16913031292) (lf 4093878293) (lf 4093878293)) (node (lf 138001528610987) (lf 950363984107126792) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956932425629850) (lf 8781415867995595816972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 8781695121958818873412) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155659) (lf 141304291885280) (lf 155659) (lf 155659)) (node (lf 6509813785) (lf 927820693310341136) (lf 6509813785) (lf 6509813785)) (node (lf 11658617006051033448476) (lf 116007872626700) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 778319) (lf 882782498147827724) (lf 778319) (lf 778319))) (node (node (lf 110511187370119) (lf 3244331) (lf 110511187370119) (lf 110511187370119)) (node (lf 102815948431499) (lf 139646432772124) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 950357389318963242) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 8560136008302017871892) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671497359) (lf 3490133) (lf 10671497359) (lf 10671497359)) (node (lf 1369121227708629008) (lf 13825065000) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1071978770998050958) (lf 1099005866588143720) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084153393) (lf 9445804912619148918820) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 810731505810817156) (lf 10939924496) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680295) (lf 116561923440716) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 9445588724443871952904) (lf 1826967) (lf 1826967)) (node (lf 1908953) (lf 9002893910262034235440) (lf 1908953) (lf 1908953)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741763391493) (lf 9664593936) (lf 24741763391493) (lf 24741763391493)) (node (lf 69823216705567) (lf 950352989795991572) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 6936723447322287325198) (lf 843877) (lf 843877))) (node (node (lf 5033517067) (lf 3326259) (lf 5033517067) (lf 5033517067)) (node (lf 11068316686594672459788) (lf 13422362652) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107668906121) (lf 1004410480854859824) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 6567788577942053109796) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898505) (lf 3490145) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319406406334308386) (lf 113261241024556) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62128917192781) (lf 7010402333927667777544) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329415221) (lf 9445579733737291612198) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282224791) (lf 10603749406) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 639588118269378572) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 9002866889763781591090) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546759) (lf 1008889885857382424) (lf 30239321546759) (lf 30239321546759)) (node (lf 614467) (lf 1004400584444756004) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 8560136005003482988558) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888517) (lf 3309885) (lf 24740957888517) (lf 24740957888517)) (node (lf 6936768500368374268044) (lf 1008922871206674460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634004080183119200394) (lf 116010422763570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980467885) (lf 792723699739787300) (lf 16980467885) (lf 16980467885))) (node (node (lf 97316510998665) (lf 3375473) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061901273685835922) (lf 12080513076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 6494001586253917896712) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549813) (lf 7010609518202224869418) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959660571) (lf 13691805772) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 116009483362340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 8560027917512914272268) (lf 1810643) (lf 1810643)) (node (lf 17249050813) (lf 9445777904215524180028) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 950352991003951142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908965) (lf 9445471637450629873684) (lf 1908965) (lf 1908965))) (node (node (lf 918813498284261508) (lf 3490121) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419471) (lf 10604118046) (lf 16040419471) (lf 16040419471)) (node (lf 14832738445) (lf 1153024867290472508) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324303) (lf 9002857874867945439268) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 113262180548666) (lf 12148170917) (lf 12148170917)) (node (lf 729159) (lf 8560081958509419560968) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 9445831937515448074282) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 1008922875703066708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 1044951121154342920) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402717) (lf 792710505600253964) (lf 8389402717) (lf 8389402717)) (node (lf 141304358887615) (lf 1153052355081388112) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 6509797393) (lf 1143993478645350416) (lf 6509797393) (lf 6509797393)) (node (lf 103916399665325) (lf 1153037512479866892) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827023) (lf 1071933684510752780) (lf 1827023) (lf 1827023))) (node (node (lf 110511187435657) (lf 3391789) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 900814488306286620) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 950367284923760682) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 855765298430066708) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706443) (lf 3473751) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862660448272) (lf 16912449576) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750412365) (lf 1153055659186454644) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 6936768496512700645414) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087049461892) (lf 13087473688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 139651667968076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002143725928598) (lf 1071931485487497224) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615675) (lf 1153018270220681264) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 8265042144118633463824) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325111) (lf 950363984912433172) (lf 12819325111) (lf 12819325111)) (node (lf 876647) (lf 765690007347609614) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3506485) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 15033171996) (lf 11611234469) (lf 11611234469)) (node (lf 8560262138234951729288) (lf 1044951123838697520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 8560036937906308562980) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140957193) (lf 3228003) (lf 1140957193) (lf 1140957193)) (node (lf 100617462112403) (lf 138550008840236) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750363153) (lf 666607517010395144) (lf 53331750363153) (lf 53331750363153)) (node (lf 64328208916533) (lf 9003056034351061729318) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1677893641) (lf 1597480) (lf 1677893641) (lf 1677893641)) (node (lf 1482905) (lf 7600977402648716738632) (lf 1482905) (lf 1482905)) (node (lf 14564270233) (lf 6124985642184786214924) (lf 14564270233) (lf 14564270233)) (node (lf 70926889558077) (lf 9445831941913494585394) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13221798021) (lf 3473689) (lf 13221798021) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 86871619387416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 950367284521107492) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 855761999895183374) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468651) (lf 927828389891735582) (lf 16040468651) (lf 16040468651)) (node (lf 51132458639373) (lf 1099000916571226162) (lf 51132458639373) (lf 51132458639373)) (node (lf 15369609389) (lf 9445525689442251440164) (lf 15369609389) (lf 15369609389))) (node (node (lf 96766755192972) (lf 3482023) (lf 96766755192972) (lf 96766755192972)) (node (lf 64325524299827) (lf 9298167918430513791028) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 747672310303211528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 8781496949281563050026) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550660251) (lf 14228676692) (lf 12550660251) (lf 12550660251)) (node (lf 138001528627387) (lf 1004392885984198664) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056415) (lf 747674509326467084) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 8560172060188781084734) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 7822320290746845429784) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 950362886608748582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007269) (lf 765693305882492948) (lf 2007269) (lf 2007269))) (node (node (lf 918828891648401540) (lf 3440973) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583311) (lf 9371900839435329765406) (lf 16040583311) (lf 16040583311)) (node (lf 44535523139599) (lf 116011228069950) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718443) (lf 8560145024297365651492) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 138550948364346) (lf 99517816152213) (lf 99517816152213)) (node (lf 974919) (lf 8560090965708674318344) (lf 974919) (lf 974919)) (node (lf 16577896681) (lf 7231970450385677025328) (lf 16577896681) (lf 16577896681))) (node (node (lf 87421577519247) (lf 684626315713904656) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 1153037512211431432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 9445525676248111906828) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 9445831974898843418734) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 7600869285471334072336) (lf 352291) (lf 352291)) (node (lf 103916332548268) (lf 950352989393338382) (lf 103916332548268) (lf 103916332548268)) (node (lf 8657838161) (lf 9445804899425009385484) (lf 8657838161) (lf 8657838161))) (node (node (lf 900803497552822404) (lf 3211569) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124898341) (lf 94565516541980) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 1071972721200316458) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1071938082557263892) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3440987) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 1144027563506122792) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 6936606350433440595976) (lf 62127843434569) (lf 62127843434569)) (node (lf 1990771) (lf 9002803832771928522790) (lf 1990771) (lf 1990771))) (node (node (lf 3691241495) (lf 1335324) (lf 3691241495) (lf 3691241495)) (node (lf 12282388631) (lf 138552290541646) (lf 12282388631) (lf 12282388631)) (node (lf 5973385241) (lf 9445777875628221857800) (lf 5973385241) (lf 5973385241)) (node (lf 17114833147) (lf 9445831940813982957616) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 918813496337596432) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325179) (lf 1153044110086504468) (lf 17114325179) (lf 17114325179)) (node (lf 106994141370981130044981282) (lf 7010555459613533536270) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3506487) (lf 13624500363) (lf 13624500363)) (node (lf 103915728511141) (lf 918844280247222300) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 1099000916437008432) (lf 5302231115) (lf 5302231115)) (node (lf 1925323) (lf 7010528450110397169700) (lf 1925323) (lf 1925323))) (node (node (lf 5435957261) (lf 3228009) (lf 5435957261) (lf 5435957261)) (node (lf 102816619585683) (lf 100067638165556) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 6567779555349635563528) (lf 1728595) (lf 1728595)) (node (lf 13724936101521842143284) (lf 6936768498711723900970) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10268893321) (lf 12080930868) (lf 10268893321) (lf 10268893321)) (node (lf 34638710399019) (lf 927851481917931592) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007709) (lf 666609716033650700) (lf 1007709) (lf 1007709)) (node (lf 114852675792889672658288700) (lf 8560172059089269456956) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 2617319431) (lf 2617319431)) (node (lf 15503646887) (lf 94568200896536) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 1044957720103157796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 6493992585651732906004) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819243151) (lf 98966650126366) (lf 12819243151) (lf 12819243151)) (node (lf 12249052440094493458444) (lf 103359663702076) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 128658162942124) (lf 8560090981101837107236) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 3422724115) (lf 3309941) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 113261912113206) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 6936741458422261956616) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 882798990822244394) (lf 2023543) (lf 2023543))) (node (node (lf 1946378253) (lf 15033983072) (lf 1946378253) (lf 1946378253)) (node (lf 103916399583387) (lf 950356287525617672) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 6936741460621285212172) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186634747998) (lf 9445831948510564352062) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 40133852274697) (lf 3227943) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994520700901422022666) (lf 927828389891653660) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 4899528711) (lf 116009617457190) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 792714903646765076) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593097067841052682) (lf 3408207) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1071961176731369614) (lf 12080021544) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929465414) (lf 1044951125180874820) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 8560172045895129923620) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840616371454885892) (lf 3441023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685058197) (lf 112163608428616) (lf 12685058197) (lf 12685058197)) (node (lf 1827033) (lf 846751502105542664) (lf 1827033) (lf 1827033)) (node (lf 2023657) (lf 9002857881465015205936) (lf 2023657) (lf 2023657))) (node (node (lf 999903581552459926) (lf 927820693310242832) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860085) (lf 950350790235832332) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305045) (lf 7231970430594467725324) (lf 15101305045) (lf 15101305045)) (lf 70927023841393))))) (node (node (node (node (node (lf 548869) (lf 141304359002337) (lf 548869) (lf 548869)) (node (lf 2080612369) (lf 86871082516496) (lf 2080612369) (lf 2080612369)) (node (lf 68723570810925) (lf 950362884863918092) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353229) (lf 9445579719443640451084) (lf 16980353229) (lf 16980353229))) (node (node (lf 79791760605869319544422404) (lf 3457321) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550774955) (lf 113254932480028) (lf 12550774955) (lf 12550774955)) (node (lf 13893165191) (lf 1153037514224697382) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 9445534687845413175316) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3391829) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695672361) (lf 12482723880) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405532684431) (lf 134154579509328) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084202545) (lf 8781695104366632828964) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117108257235077) (lf 878288798419763216) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 138551887888456) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023635) (lf 7231979435594699227144) (lf 2023635) (lf 2023635)) (node (lf 17248887001) (lf 882802289357127728) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1597579) (lf 3178761) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 113259361976336) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 1044951121556996110) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 738668409583337486) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1812045835) (lf 3227955) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 12214255644) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668906181) (lf 950362887279837232) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960348811304) (lf 9445831925420820168724) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 44531361898509) (lf 3408225) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284424723) (lf 102266124582956) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750395977) (lf 9445363544462503018504) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 8560136018197622521894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 13087146012) (lf 10671546515) (lf 10671546515)) (node (lf 12282290327) (lf 139652204838996) (lf 12282290327) (lf 12282290327)) (node (lf 14564368585) (lf 6493893502061884063756) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 9002857882564526833714) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 10200776728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325151) (lf 950356289404665892) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 801718804366639118) (lf 1876131) (lf 1876131))) (node (node (lf 42334217674763) (lf 3178813) (lf 42334217674763) (lf 42334217674763)) (node (lf 12684992677) (lf 112157702848540) (lf 12684992677) (lf 12684992677)) (node (lf 13758980235) (lf 846774592856358962) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 6936768495413189017636) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 3244399) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273753084066) (lf 113261777895476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728659) (lf 8560027915313891016712) (lf 1728659) (lf 1728659)) (node (lf 139104664576181) (lf 9002803834970951778346) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972861642219094152) (lf 13087752250) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 32439015923739) (lf 8265096221399022469198) (lf 32439015923739) (lf 32439015923739)) (node (lf 1007643) (lf 7010501415318493364236) (lf 1007643) (lf 1007643)) (node (lf 16980598973) (lf 1153024867290447932) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 1153037514090479652) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 738671708118220820) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 3408201) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419495) (lf 113260301500446) (lf 16040419495) (lf 16040419495)) (node (lf 13758980237) (lf 1071979319478042684) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574827) (lf 846766895268331556) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950764785684) (lf 139650191573046) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9002984002601856041108) (lf 6936768480020026228744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023655) (lf 1153014971685797930) (lf 2023655) (lf 2023655))) (node (node (lf 4093878285) (lf 17046986878) (lf 4093878285) (lf 4093878285)) (node (lf 102816351084699) (lf 950367282642059272) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 9445498654650347634700) (lf 1810525) (lf 1810525)) (node (lf 141304358985967) (lf 9445804930211334963268) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 6509813777) (lf 1008885487810969616) (lf 6509813777) (lf 6509813777)) (node (lf 11658900734477227950124) (lf 1044951121422778380) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1040479) (lf 8560172032700990390284) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 3260715) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550758539) (lf 810742494416699420) (lf 12550758539) (lf 12550758539)) (node (lf 44535120437257) (lf 950362886877184042) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8781496937186935144468) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3539285) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369155862660481064) (lf 14227767336) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1071978770998018190) (lf 1153049062116687976) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129454063665) (lf 9445831934216913190948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954846693886673028) (lf 13087408144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680279) (lf 123158993305676) (lf 34638307680279) (lf 34638307680279)) (node (lf 2023623) (lf 882780299124572168) (lf 2023623) (lf 2023623)) (node (lf 1153056760913527000) (lf 9445615768031868780592) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1089541) (lf 3326217) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 138548129792016) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216672799) (lf 950356288330924052) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 747675608838094862) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3375413) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 13690830876) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044953874296258756) (lf 116010288545840) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108541542600) (lf 6936723459416915230756) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473615) (lf 3514795) (lf 3288473615) (lf 3288473615)) (node (lf 92487031301390908245950482) (lf 116559775957036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395921) (lf 639585919246123016) (lf 53331750395921) (lf 53331750395921)) (node (lf 64329148440629) (lf 8560145025396877279270) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12282159239) (lf 13087522846) (lf 12282159239) (lf 12282159239)) (node (lf 12282405017) (lf 16912449648) (lf 12282405017) (lf 12282405017)) (node (lf 1843417) (lf 8781289767206029213708) (lf 1843417) (lf 1843417)) (node (lf 9372081034555501134010) (lf 9445588747533616136242) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 83570400133144) (lf 56628540153895) (lf 56628540153895)) (node (lf 1614019) (lf 950362886474530852) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 8781496933888400261134) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 3162431) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879669927) (lf 123152819290140) (lf 11879669927) (lf 11879669927)) (node (lf 1679437) (lf 1044951123972915250) (lf 1679437) (lf 1679437)) (node (lf 15772262573) (lf 8560081973902582349860) (lf 15772262573) (lf 15772262573))) (node (node (lf 792713258540826760) (lf 3408241) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 6567788562548890320904) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 7231970447087142141994) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959676955) (lf 13825761358) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559987) (lf 950336496316022792) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 8781388846397831544844) (lf 1810635) (lf 1810635)) (node (lf 16980549853) (lf 9445804925813288452156) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 13355835527) (lf 13355835527)) (node (lf 26940786647049) (lf 10201464856) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 950356289538883622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 6936723450620822208532) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3244363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819161231) (lf 138549069316126) (lf 12819161231) (lf 12819161231)) (node (lf 990904631520952460) (lf 1153037515701092412) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291535) (lf 9445579732637779984420) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170901) (lf 116560715481146) (lf 12148170901) (lf 12148170901)) (node (lf 974937) (lf 9445525674049088651272) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 801737496064311344) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 123156241973344) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1044957718224109576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 8560081960708442816524) (lf 6510321693) (lf 6510321693)) (node (lf 140204578824383) (lf 1153055653616320592) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1204357) (lf 1204357)) (node (lf 6509764625) (lf 94567664025616) (lf 6509764625) (lf 6509764625)) (node (lf 139100906021045) (lf 950340894765252622) (lf 139100906021045) (lf 139100906021045)) (node (lf 2089183) (lf 1098955282677628940) (lf 2089183) (lf 2089183))) (node (node (lf 684626317392527492) (lf 3457325) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 918828887084204060) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 116009885892650) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 9002866873271107174420) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480967) (lf 3490135) (lf 10671480967) (lf 10671480967)) (node (lf 11216124826914660876304) (lf 17046683688) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434573) (lf 5239505895649074839560) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323012656) (lf 7010555472807673069606) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 954862087250813060) (lf 107212987154460) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544503480342) (lf 116562057658446) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 1098953083654373384) (lf 1777753) (lf 1777753)) (node (lf 8523833459) (lf 9003056039848619868208) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 900799097828081680) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 1044951121959649300) (lf 105015911309471) (lf 105015911309471)) (node (lf 942183) (lf 8560054940210190172174) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3359031) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 917532) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044953874296258696) (lf 1044957720908464176) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7181262891) (lf 9445480653445977653284) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175837705) (lf 3309923) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816485367955) (lf 139649520484396) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843385361) (lf 6125057697579801018376) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936101522781798452) (lf 9445777892120896274470) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10330573011789929414664) (lf 123156241842216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12215287960) (lf 8265060189303468556360) (lf 12215287960) (lf 12215287960)) (node (lf 1777817) (lf 6493920523659648335884) (lf 1777817) (lf 1777817)) (node (lf 68727329235005) (lf 855787288662622268) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 10200875032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 116009483239460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1044913185855504398) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136398098442) (lf 3547567) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243175) (lf 1008893184392364062) (lf 12819243175) (lf 12819243175)) (node (lf 12249052440094493458500) (lf 1153037515030003762) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980222125) (lf 6936777502612443775012) (lf 16980222125) (lf 16980222125))) (node (node (lf 96766755192968) (lf 3506545) (lf 96766755192968) (lf 96766755192968)) (node (lf 29140480991253) (lf 102266795671606) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 8560036922513145774088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 9002857878166480322602) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12550627475) (lf 15033172003) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 950350789967396872) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 8560036924712169029644) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 1044939574134571070) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929608) (lf 1008889886931681304) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 1004406082137194534) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 8560054943508725055508) (lf 1876165) (lf 1876165))) (node (node (lf 1171471) (lf 3457357) (lf 1171471) (lf 1171471)) (node (lf 855780697633505422) (lf 11543085096) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 61028331806735) (lf 1044951124778221630) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943823) (lf 9002866882067200196644) (lf 16040943823) (lf 16040943823))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 139650460008506) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 9445534681248343408648) (lf 974871) (lf 974871)) (node (lf 2023669) (lf 846773492338098224) (lf 2023669) (lf 2023669))) (node (node (lf 105014032031895) (lf 774698303697944592) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548349) (lf 950340894631034892) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 6936777489418304241676) (lf 8389369933) (lf 8389369933)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 100065222246416) (lf 417827) (lf 417827)) (node (lf 1135011022429913260) (lf 950357387439915022) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 106390194929471084095537232) (lf 9445831921022773657612) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 900803498022609030) (lf 3244337) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 1144008871808172060) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 1098994318964588586) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1098959680724140052) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3473755) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 116555749425192) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523123217) (lf 7010393326728413020168) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 9445525690541763067942) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 548892) (lf 10268893331) (lf 10268893331)) (node (lf 16577388723) (lf 139651802185806) (lf 16577388723) (lf 16577388723)) (node (lf 6510288969) (lf 9445804897225986129928) (lf 6510288969) (lf 6510288969)) (node (lf 16980599027) (lf 7010609522600271380530) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 8265069165716397735952) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866527) (lf 950350791846445092) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 7231916388498450808846) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 954873077803057180) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181295691) (lf 1153037514895786032) (lf 7181295691) (lf 7181295691)) (node (lf 1925291) (lf 765702101975515172) (lf 1925291) (lf 1925291))) (node (node (lf 44533509398541) (lf 3309929) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 102266661453876) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 6936714436824497684488) (lf 696403) (lf 696403)) (node (lf 16980549875) (lf 7231916403891613597738) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268876937) (lf 13087703092) (lf 10268876937) (lf 10268876937)) (node (lf 33539064487979) (lf 1008916275210747976) (lf 33539064487979) (lf 33539064487979)) (node (lf 680011) (lf 9445399575458545303564) (lf 680011) (lf 680011)) (node (lf 14020102025499227422780) (lf 9445615774628938547260) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 98966247473176) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115943859833552900) (lf 1071972720797663268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 6567779561946705330196) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3260741) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040583345) (lf 100066161770526) (lf 16040583345) (lf 16040583345)) (node (lf 12249052438445024641036) (lf 116011093852220) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554170245292) (lf 9002812838871671652388) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 10134659219) (lf 3342709) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299813) (lf 116560447045686) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 7231889363602151653384) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800691) (lf 8560172049193664806954) (lf 8523800691) (lf 8523800691))) (node (node (lf 15944730714125) (lf 1335408) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393259) (lf 1004399483054063624) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056395) (lf 7010528436916257636364) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634616894) (lf 1044942872669454404) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40134926016521) (lf 3260711) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380184383522) (lf 98959536488476) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13893181639) (lf 1044951123167608870) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 6936777493816350752788) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067841052678) (lf 3440975) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1071961176731336846) (lf 900818886352863272) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100948774286038799349235726) (lf 127550328823888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084202601) (lf 1044925280483409956) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 83418980840616371656237060) (lf 3473791) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16443220149) (lf 113263120072776) (lf 16443220149) (lf 16443220149)) (node (lf 1777863) (lf 8560136001704948105224) (lf 1777863) (lf 1777863)) (node (lf 17248985321) (lf 9445579739234849751088) (lf 17248985321) (lf 17248985321))) (node (node (lf 999903581552459918) (lf 1008885487810871312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064438813) (lf 950352989259120652) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305037) (lf 846753701128798220) (lf 15101305037) (lf 15101305037)) (lf 70927023841377))))))
set_option maxRecDepth 524288 in
private def p38163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35cc1d4834f0f06365c1b18d35073609847fd807100e643b639190eb8f1a16523bac4a70d5d0ea634782231022351410c8be917d608ec32f86690cd6365c6c786af0eea129c1d4807104c1439e8718d9310da20446a280390432439c874c23b0cd24392873d0e31b2620446a2835921cb1e0c6cb50e390da20446a28039043219947fc823b04e235ac161895ea1c301cc13050df8d32165286ec0530d85257e1a78223102235146be902d06a20d7c6b98d9707361c847fd4825904a257a49ec9611279436e35c86daa1b307640eb802ca1af08741de9058a1ab087443c888904aa002414050d38276348a419c9671065434630387d4a19f223483e902ea19b04ec18650cb8d6a3652407c80f00214326092830ca18f075c1f750c590f22594861c89b061943063908d96a17f19e436d50bd92c2232285dc21b04a609541c680611b120ba469750b98d061c0c35050a98fa61f1c05a4315a0de0c52847c12f1a5d42262a4854f1b1e41ae227905189d611d281fc44b0cce153c22f481d908e258441a48198b4e159240ac4e909c61792408d03f1ad6088440882950cf20914121804d1a460a9c1bd8d7c902319e484c8d7d211e365c8358017005e013469180551b1e014469a88190f6207a440a822110221c7438f8d7306da0d2c12183b9056a10348548d60902341ac0288d35211e365c02a8d8f0a9e42646be804d1a4607a40178015102a207411e836d1ae6087c0ae817d108a20444518331077e41446b0481da13235f48478d9720d600bc0268d2300aa363c0288d3510321ec42a781e9102a088412182b51ac2087485490891b1220746b9815d077e05f41988845216f25944515089877a103240ed06b002e0ad46b0822107320d141dc9088903307a440a903f1ad6104c2a788c91196206440e8847106e05f400690aaa1631cec0be895d90422572835d0b11a6a42646be908f1b2e20541108679048a091c15a836d1ac235cc10e83bf0e3e0574198906b216b229c4b0888ca1671e246c9509ba136228a858c221070219e412350af85e2362257ccaf90dbe180c2b450ad83ce10323c3c68f04c201c403987870ef21652855c13b01a142a6054821d118e232c408881d111220dc14080d90d62429e26786d8a14b113c23a50a380e61652850c44b08be1cec84fc8df213b25244ad509b92ca231a84cc37b0cf208841638242a12f0c4c84ac8332127259c44e508fa11e0ad4848c67d04424242828c22107724142847c67d0442423c848c3830485423e6b0867d04420b1c6be908f07720efc6b983772082005c123508f87060b2469182c71afa358410e867d102a0884123805120b234d2846c7811b3142261648d23058e35f40288d35043a416440ac221069e422440a83b9211a19e41238017211e365c82082b5058e35cc6b083bf1af9423e1a782210cf2091c0288d35211a0d841638d7ca11b0d3c833c22120cd422e4b28878a11308746b0834f210f088433c82b50485419e33c8242902b0d3c81f8d6b044219e41218247058e0ad400b801b00a235f46b08d3506c20d4c6cb8d730e420d241c5839b20d63554445881510f6419c13590858f06364a841d04d0505420611080550cfe091a83fc25500c234ba83ec81910f941ee44990798c7a209449c50778966141e228806f0a0e1a4c2445037a06e358283ac6d920e71aec838c6bd0bc941ae81f906b1ad541be43c8965113541b61eb9050a0d741a41648d22a0d302a414d827ca0cf094c34086870cba1ae46ca503f858240fa832c87b20c7259c445506182ba0caa82fc0a9050a1ac482ec7d10db5416e40e88a8a0b307a405482a1081a09f482688c6a0af41344185055889e015433f8470a0a7113c02a867f08e5414635f8292a09f16a42b348219042212a826c9651111412e43d904992ce2292823c21f00160164197838b04c141164918838a08720d446ec96111b94106390834aa07f088481d8d8f207a00bc02680511a4634d433c8243069e0db41c1837b1ae6365c6be821f02ba1c7c2a781e902fa211440888a306620efc1dd8d6105a2362281ec2210cf2091281dc22100aa19fc1225039809a03aa364c96110e102f636480bd052540de1eb8d7ca06b20c446c80d902ea117a819c819126a18f2818c5fd0b4a189236fc6df0c821b8a817c21d00c20952431c97910c540b66a28d7d06ba34d2734d02d1cd20d84774502d86be0d8c746502b80ba1a1412a4d918896010422f845b1b2212342a78d34940b07c45024d919b2e12346c85029817a1792475c95511d5409e30985ad0c49409613582631a8d403e30a900ea04702cc15780ea894f129c2508594a0431b0437e501f8f5a1eac32e501da00a080c25cc1d30059095e3428256896712e42bf84b28d87113c2af867b08e91b0636186c10bc9406e49386a992da241a353c6a90c5a1a9a80cc90912c6216a80bc96d124d405625e84d8a027185423f84c30a1540463d1828708320fc2807c47f0a1d403623f86130a15402e3d487f4a013184c2ff8622a00f21ac497898087db07341fd83ca87bb0f7405d829287d70fb42f183ea8de71a0c35a86f2a00b069c0e88202a0071b2c368865ca0031b34369865c9fff07540fe40b5816202d42f24ffd843a0ef413f4ffb82c60d227fcc219046d34867fc8039006634827fccdc90062350a7fbc04b01d9) (ReplayFast.packedGroup 6 0x34d41b58d7d0e3a0e7a853c2af0525256e241802c8e3b1c7432886431022351410c8669007a08ec439894912b621c44b088350e6e1ce43d8854f1b1e1b6436d84cf09d60ac46918d6103d2157e05480d8873f089c4088d4517d22fac6b5839f04c609c46aa8d9307361a3c130801f00e601c42af90ed06991176225854f08b9157e6b588111a8a0e7c1318d550736089c1388d930d1e09840368d2f00e201cc010801f17d22fac1dc90ed06920d3c1b783711a6a365c01e86690abe358414887878cda19722afc219052e02ac13e888d12c221c411d439f9ad6089c2af839b214e0ee43c38d61073e09844088d450c961a543478d951b261994871439f87722fa45f58013003e01cc038806d073e34bc3918721067216548698d968f0f35ac2af90a70736089c4088d4517d22fac17383d71b2a35f415190af0e061c1c6c987871b31438e11388111a8a086414b86b504fe22344b08871046a08dc1a7803d1ff634d21cfc3b90736089c4088d450026007400f806d069234bc1b58d7d073e21b4437896512ce222444e90e31ac243d60558afaa1c720446a282a3061a047c09290faa1a720446a2866904320a5c055827d111a2584438823506c634d40e1818ca14f35ac2af839b044e2fa45f590a721c6007c039807100da0d141a68d2f06d61c8c6be8595073e21b44b2888921ea35843c690d2a14f35ac2af90a70736089c324864b0d2a1a3c88083471b2a364c1b58703215e35f287ac0ab15a1438e2af839b044e09827fec6b51ff9434e6c98d6b0abe429c1cd88111a8a0b9c6ca870321a635f415190aea1a7089c1b583470ca20ae414950af873e21bc849830ea14f0e6c11388111a8a008c051834506de0dac69a8d7d007a0a8c1cf886d10e225944b08889106a2b446b082e5016634bc691906d83d22be2568c8111a8a0a8c10c828115f61ad41de90af1b29157e6aa8d6b044e20446a2821917d22fac568896510da0e7c6be836b0abe2b6411b802f0002000c020803d0072363c69a8d23089e058c0c68195038606ec2ae906d0c861c9439180b50b2a00b4241806f08e213942f283d903b60d141cc8200a0db058c11388111a8a08647fd834b07160ee41eb82511ac221ec831827c95b3204487a8d448abf089c4088d45052a0a9414b8d231ac202cc836439f902235141fb82a315b2365c113872121c60dc44088d4504322fa45f5867520a208cc11b902d0cd619947fd8d8f1b260e7c22780530abe129c23950518cea20446a2802f008200f401c8d8f1a6a348c227855f20a12b6610c866906be08d2568cd551ad6089c4088d45043221e444490d315a20d3c1b7836b06e234d46be8d9705462b648538d6121fa0ef46c490ff0f6a366488490d59b2a1a1c35a90d4a2130bd43c48d2f1b261a1481750ff9022351410c803d046621cc4a4895b0cd243fc14086390e6d43fe4088d450cd2086400480a904aa348c31b86850e76364c2a7866d1b1e013c84450a78d7e20446a282191ad635f4151803d046621c44b088c9106a21bc4b3889d21ee348c0f48af91a5e02dc1768d950d0e0c3c12a87030012364c33690a6a1ef02cc15d829295f3029409280d095b320446a282191ad60a8c69a803d046621c44b088c91b2e35545f483b921fa358435f8ad90cee363c206840f0a9e07a43d88d2305762be2869c88910f220446a28219071643dc12886350d0e00240308d951a5e43fc14090d2a1ff20446a2829721a70bb46b04ad19aaa35ac11388111a8a2b441a283490c8619443908d9721fe20446a286690772086487e8d6107ae35f41af823510de21c44b38961113a2324186840f0f621b6c15d90d2a1fb222443c827f04fa18d4004825495b30ee4206840f03d21ec436d82bb1a452b464448d551ad6089c4088d450432008c00b802b02b605a40b381631a6a00f456890fd068e190c328871d0e4a1c846cb866906c608e443989491092440456c829322120ae46be5109902235141b1803d17d22fac15d8d2303d205f42a4854f220f363c882c81508e92b664088d45007a08641b18669047221cc4a4895b1092222443c8d6121aa09fc1408687001202a40558d9504a2348c6978ad9059635f4844873b080605f2881c7891b312b665f582f51b1210a40fe8ad8a20320446a28295052e0a4c6b050fd9022351487e90ff85460a5c81b50fd877220446a28d35007a086413f8d6107ae35f4816823310e2258446481e508192b464088d4502c634d401e80170046222443c8d551ad60864317863504a6095400480611a5e2b441dc8afb1ac20f5c6be902d054608e4437887112ce258444e88c9061a103408f81e921f7348c87cc2bb01d52bee10c829704f92b4631786b1102235140b18d35007a059c0b48023044e08645f583470c861c846cb8363047221c44b0883511922bec8538d610d6a365417a8d89085207f456850a79022351401e829305760a5415c8d231afa07a420980d90f62429a87bc8111a8a08641c5839b1aaa098c12943a990da20446a2803904320ea411d90f58cd243ce33290efa10a365a871c371073a059c1a443a98752355443688111a8a00e44088d4521c6365c8778ff921e3199484250ef902235141339084a1cf169c2ca50e390223514334835f1ff235f413182c31ad50ea643688111a8a00e45f48beb0446438c6c9868f21ce)) (q (ReplayFast.packedGroup 6 0xe64157838b073e20446a28d890772086416a82d31b2a34bc343806104b221f44b088d3063610c40a844e58c6a09621ebc219047611d41af90ee81df012c21880ef015e0f5a218c14907af34bc0f88430866700ac1cd8d55055e0ccc1dc839f15b20f5c1ed83d91ac213944088d4504322fa45f582c31b223ff46918039220e09f4446889112c2248c4388839046e099c6c9866d0636047c06a84cf084a1b743e990709ffb056c4704d919022351469a90af007a365c1b1904089cb00ac157839f07b20f6c19988111a8a2fa45f58295206e348c0ad88e11a6a42bc6cb836309ca03cc0278d8f0a9e10943e985691691238602580f309cb42a421244118bca02d427280f287c34134436402b902235140158d911b2e19a415783b9073e0864470841103b20f641f383e11afa35846c490c1053a420c11d886d12ca222438ecffd0e3a09f2841c8111a8a00bc02080391b1e348c27582c501e5364611383710e420d22470c02b055e0ee41cf82271022351410c86bb0e4a0f6c1f487a3069235f46b0834f06de0dc414e8d351b2e00f4334823b10da21d44b28923111223846c882c51a46441c13e4d91902235146cb86690db61b7c33b866d099e363c6c88d92882300ac15783b9073e089c4088d4504322fa45f58411099e20540ad8d8f1a4619ac0209107206e44240f38d7d06d60f5c1e782c3069210946b0864b0ca21c8c3e987cd0bca1fcc18d84c3023e1bf406a8d9510621ad4841510b9246238281bc8111a8a0a7c1549036a2130ee44088d450432036441a883112c225944388889047643046be83d704fa3582883c0a9014a35841698d2e88230abc1dc839f08220a5416182b1058a0fc46b08d230152441c88550c1844e20446a2834f06be43041a451079022351401c839f1afa2244491883903ce034416e81231a5d104620886bf00560e7c11388111a8a086416782d505a635546ca8d2f0d0e018436e86430cbe19dc33683491b1e364c1a7804104ce08e412a895fa11621b2208c02b044e20446a28d6108220a748838d7c882310440178d61055e0ee41cf910907e2257c43689651112442e4088d4504320b7c865827e92bf00ac11388111a8a086423a8d930cda1b7432883490f060d3c6cb8669047510460158227220e104436f447590223514332821912bd10464088d45082235f46b0829d073e0abc1f884751a4635844088d451afa0a740f3910b05ba34bc09189f6a217040c0a84475902235145f48beb016a1f3c6cb835f15262c840f2836f1a6910466b0841101e6348a208c6df1022351401c91091afa0a74015822717d22fac3d884110dba194432986bd069217941b783710c0a34d46cb847503ca2a6a208c02b055e0ee411388111a8a0864321865f06920d3c1b7823b1a6a21c40f28961119210424afc23b046e257c87d51098056089c883c36b069243fe32186510db900ae15788111a8a2fa45f58023002e05a4015829521fe35f41eb83db1ac20a7c4258d22a1ff0a5415788111a8a2fa45f582a9053a348c6b083e9109703cc0adc4e709da1792015c8111a8a058c69a803d055e0d0c19b816902b600ac00b83b904322fa45f590ff1afa40b40f291091b2e19d442587b10f461044464896110e2211c11d817d0cd61524883484b9022351401e82190eb61e0c2a48d9302fa1994425823b124621d2884c8111a8a00f410c8669047621cc4a4884902ee44160d983b6a1ff20446a281631a6a00f4157833707720e7c56c83d71ac241041b190af1b2d43ee1338d54a15f0b0c853c7d1084941064088d45043208ec4368965111209fc13e86b50e3b02ac6ca82e11a5d11d65f48beb0a92153c6c7867722090abe1cf8475055e41046be42af873e20446a28475044e0abc1a387211b2e0d140b18d3506c6429c38e42af88ea0e7c157904185861072157c39b1aaa0e2c8538475044e20446a282af1b2e41040b18d35205a00f484288111a8a0864332868504ce08ec857896510d90abe6be83991b12429c23a839f102235141af8aa31afa20446a2835f167e2c841de8d61055e079c69150ed80960632857c8111a8a086443c8252a14f11d41cf82271022351414a907f1ac20a74853507f852a41fc853c41d1af941fe4088d45055241fc6914475873e089c4088d4506d635f423a82a9053a348c6b0907f81661afc8534475902235141b88d970cd20dbc69a803d06d635f41a7839f044e086411d886d12ca21e444490af08ea41fc1a6838b07320e6c6c48d552112358405990a70d8a438e1698d951a5e1a1c869c06104b142261de827f04fa18d40048258a0ff20446a282190cd20d3c01e823b10e62524424815b20fe07940be507f8a9e363c33b8017211111d685788111a8a08641b88d970cd20d3c1b78d35007a08ec4398949109221c44b0883510da2594444836b1afa089c5f48beb1a4607a48718d5520fe099c6c983b1069a005c015815b02ce05f42a4854f1b1e11d43388473094e1a2c32e44758c82434c2678474a1c70e7c16d82d7059e36546c48ffd1ac141fe1b78d3506d620446a2821906e2365c334834f007a08ec436896510f20e7c871907f0d0e0b546ca507f9022351410c82d320fd438e691888910f235f44088d4504323584054828121fa18d41de902f1b120b7469750d381b202a435f8d60a15f0dc46cb834f06de) (q (ReplayFast.packedGroup 6 0x1c7c4088d4506b2001c6c48219071a0cb4454894910fe223c2188d2f05c2365435a868701e910c6055806109ca0a1220fc02b1ae608b46cb871f102235141ac80071b12086416982cf05aa34bc6aa8d95071a0184343832d20960962118c6310c5a086443e88a704a608c4196422d9022351420f90f10459107e0038d89005635cc4088d4504321ac431a82571aaa0e3420f8d9505aa0b846b08d2f07820184055867504b221ec4b3888b04fa1c7414a905d1af9107e0158d73000e362412b8d55071a18d431d86b11022351410c86b51ac2089416982b120a234bc030825910f6259c409841f07720eec1498d7d014600440ae8d35070a1b0a20fc8111a8a086412b8d550c6a00ac6b980071b120e3435a8d6105a634bc030825910f6259c45282b10c720cb41a78351214e35f21f3c12301a5095e16782db21963582116c22d04ae365416d84751aa9095e3419084845b001c6c4802b1ae620446a2821920a219d43c18d93045a35f416187d104ae35841e083e71aaa0b6c16c8d951a5e02ac142888b12ce251484687db0dfe1bc21f3c0071b1200ac6b986750f06364c828822d1afa0b0c3e882571ac20f044088d4504320e34133825310f221ec4b2896710da222c11c905f050a0d5c69180a3015634d4697804b064f052407542578d7e1b6a116c0071b1200ac6b988111a8a08641a8822d053a358416982cf1a5e3554030838d04ce095c4af8238845b00ac6b988111a8a0d440038d890776086411d886d12ca21e4444827f11a235846aa82d3071a434c69740f584b2002414240079022351410c83e701ea35840038295052e0a7414f822f1ad635f469182d705ba0b7c6aa8d2f1b2a099c05586b50d0e364c1168285111a258449a8783005635cc4088d450432365c218871f0c7908b64088d4501ea358400382971ad60f9c16b8d5504ce364c16f8d950d0e1ad416e8d2f0156018414f8d23053a35f4117822d052a00ac6b982190772107c6cb871f086218f449c88d51106208c12c8327002110c63368be917d6112c6c784eb009e1b8c85480f281eb0f9c4088d4505a20b8c6b582631aa9001e1f388111a8a08640038961111a03d46b582631aaa0bc41778430800f0f9c0158d7310223514438893515b2238416b82df1aaa365413386b50d0e364c872821906b21c7c003823a91c32b64453887107ce20446a28d6b04e2364c0158d731022351410c8be917d61e0c6cb83590e3e08ec0028041007a00e41988d8f1a6a348c1df84eb1afa0df416588e0883f1f44161837f083d0f9e0158d731022351410c83e71aaa0b5c17182f105de35ac6b08d951a5e0a5c1f4888d12c221c411a83591b2e43c40158d731022351411a83591b2e08648204001843221c443e82370002094223ac68521090f9e81b8d7d205a35844088d45043224cc1dc83e7052e35ac16e82df1a5e365405586b50d0e433c14243e7a06e35f449983d507a60ee48168d61005635cc4088d4504320f9c87e835706b2259469a8d9710da11d4820d051046d40de8168d61005635cc4088d4506a20a741f34933805635cc4088d4512660f9c1a783591b2e1f4421043e7a05a35844088d45046a0f9c4368d2f12ca0bd486a4933a05a35840158d731022351410c8295052e35ac16e82df1a5e365435a8687205e21e443d896512ce21b449990372082365c334871f0472001e003863ca0831f442115037805635cc4088d45069e0d6420f87d11b2d40b60158d731022351411282d105d635ac6ca8687217621e44b2886d205a0a941518d231afa0f447fe502d805635cc4088d45046a0d3c1ac83511b2e35f41e886c385721f4420f42359022351410c8233046a00bc020803d007219a46c78d351a46365c27586c29ffb1afc87b4d91a12621ba509c7d10cea1b8223ac8111a8a2fa45f5847491a702ec2f240f585be432c4088d4504320b7414080ab1a5d03c6078801501e92346167871d1ac1232e85e8870907316cc2ca44758cd6363c02988150d8510c66ca8d2f07d31ad415743e780c208641f382550c5a18d411a83e1055d0f9e10c887910f625944b3886d111608d431782ae80d701ac2ca43d79292232a1d4c215148d0e7e1038a4686672844507880314250abe055828081df17f42b2402b866600ac1cd8d5507323624157838b073e20446a2821917d22fac0778d35205a00f41eb8d6107ce0fa456c83a9052a40dc691815b0d7e0b541698d951a5e1a1c36e80610cda09646c9887904ce2594436823887530f5c6b088111a8a08641d4886d12ca21e416a90e2875320446a28d35007a40b410c83a887af20446a28d35007a40b46be8219053a20e44b2886d075311d411d40ef866635f4015839b1aaa0e646c4838b073e20446a2821901de0a5415882c51ac2348c41c8965075103be1998d7d055e20446a28be917d610c46c788d31ac20a745f58be9073e0abc19984311b1e234c6b0802b073635541cc8d891afa0e2c1dc88111a8a086441c896510da03bc1eb847588ea19a487740ef9022351410c8003007209f4691888b09d6259c46880ee91a719dc1f383e90d7e205436e43d786660f5a218c3331afa00ac1cd8d55073236241c588111a8a086433580410862358414e83d710da259441cc879111242221ebcd7d10220f5c6a2471d9022351414e82190e3910c6015839b1aaa) (ReplayFast.packedGroup 6 0x1dbc32e45658b561592311c6130b5a188a849c97f12032554480508f8eb218143ea508d863e0fb2844c619087e3ffa842c6010c4d420e0c4856490f3407c43c507f8b3e14cc30f5071821e404a82fc5450bc921e621a83ef07e20cfc43c505d8d1e1aba818c7df0a3640c2828c6730485413e3028564a083044480940ef8a8203ba81bc5ff0c4940c6444861ea05b178c3ea501786be3b826cbc3951177258c45d485392c6214a6cac7670ec619726c7c7a70f4a19726b9c5450f4a1c9a6aac541209d34d630b87a9087e1fe2697c10f0a152fae2a086030ac92b662a0856495a311842b04a09898613ba502c66d0db525ae060814e927315042b0492d925e24b249ac6b904a524ce0b18344814306ac2418594813f027c00980a091c31a24468c66d0d5d233e18f8fa891531bd437c865c914b1d0c3a8865c914706b40fe488b83a604040fd4889924a21fe4bc897690fb183c3b0842f0fbd21e6148865c90e309741d6486b8c260caa42cc47f096d204e4b6896a8f6b25bc31b85548e9324243de896312dd1c7624f86e3920e1b0e4b688e68c6f258c48444e5886e06b47ff447592d610ce4b6897a8863241c4b68850865716bc195441f8d121fc2207d01712d50f7e39f87490cb90f76497886a865b25b442c432b8c02202c31343258f261ef215bc1a11ffd09663099030846f010411b42578c0611842b14235810a08c643c8965104d03d63d4802b8ee21fca007c2230d324382003c76721bd00060158d731022351410c8be917d6003c6b580f500020a5414b82a5054635846918d7d044a1afc7fe80b307ba0f7c0ad80051a6a00f41ab815d000e2b6411c886d12ca228c198871f1426365a003cbeb17d2003c6b588111a8a000414b8d61054635f414a82250d7e0f741528d231ffa0f7c0ad827104a6364a002c04b01e5000607a800f1ad600ac6b988111a8a08640008257000e35540028d9304e208d443689651112228c1188331001a2bec12c423184ae003c6b588111a8a00146c98271046a21bc4b3889d10da259444480071aaa03d410c863904fe35841738d950e060c3a002c257056e03d41928d35046200ac6b988111a8a08641958331000a43a2195c02b1ae61c7c8724231801e35ac0008257056e08c46be80071aaa047c4088d45043222a44a4888f065a18bc11d802f000600e45688d2306563582196c257000e3554000811f01ea003c6b588111a8a086413f8d6105ca34bc0928d2300960cae05990f8864b095c15b88111a8a086401e90e8856f08c46be80f504ae21c44b088c9081e1e246cc87b521c909666b082e5211d08c612b80f5005635cc4088d4504321e0c6cb86690e3e09641be8d35007a0574118425984ae00040078d6b15fa0c2c5a64257805635cc4088d4506b2365c0078d6b043241443c18d9304e2199411b886f12ce2274846870d061d094602580b501d5001e0078d6b10223514131802b1ae6001c6c4838d01ea086411a886d12ca21e4451825100160caa118c23b066208b685b886c800303d40078d6b000e36240158d731022351410c822d1a5e00046aa82f305ca36546b086b504fe222c4b3889d061a0c4c13887072206364a000c38d04c60c3444f896104620002116c00f1ad6001c6c4802b1ae620446a28219045a35541c6826300c20c348378250845b00ac6b988111a8a08b46cc825712c209641ac87811b2d095e1168d99001e35ac4088d45113e095c1864259801e35ac4088d4510e208d412bc271216508b607a800f1ad6001c6c4802b1ae620446a2825706b2365c116889b12ca222446790f51ac20b9c6ca87db03e210ca12bc0f5001e35ac0038d89005635cc4088d450432095c6ca82e71ac202ac57d888d111625844b38871114e22741168d970cd21c7c11d80050661095e10c87070fb60c4c44f889b12c2259443888a71286095c11d8005066218e431b86f084af18b431786f0845b003c6b588111a8a0c34138908481eb001c6c4802b1ae60f046b080f505ca003c11681531ad620446a28d23054a34bc092825704e2364c3478d2f1b1200ac6b983c11ac208941dd8d7d07722fac35f82b907ba0a4c00e8261074e080c5024257801e35ac0038d89005635cc1e08d6101ea0b94697822d1a4604944088d45054a054c1dd8d7d05722822129c66d0db908b60038d89005635cc1e08d61044a0ee47fe40f5800e36240158d730782358411283b9001e35ac4088d45043235541c6826301ea34bc1768d950d0e094c43c896510da08b47fe8d22845b20446a28263005635cc10c82a5007208d411b835921e503d60078d6b102235146aa8263005635cc0038d89071a0eec6be83c11ac20ee410c80f700c20bfc12886c510f221ec4b2896710da204c07a8235064a08b46918039014a08dc3198010845b089405982b7052503d611288111a8a0a9488080b31a45003e0038d89005635cc4088d45043208b46cb83590cd21c7c00783b907820eec6b08d7d044a0b4c16782d51a5e35546ca8061071a1a1c12c887910f625944b3886d114a0cbc002815d047634d41be907e801f00ac6b9822d1b2e1c7c4088d450cd20d6410c8be917d6107c6b080f51aaa088c16d82d904ae365469780ab050a22344b088a7126a0cb4198838b001e18f4340868304c2364c03980710efa43aa07ac41f1ac200ac6b9822d1b2e)))) (q (q (ReplayFast.packedGroup 6 0x2584423482b92c220aa46dc96711b521be4b3886e91ef255447b489792aa225a443c955110d23be4b188ee910b258c44248b392c622ca489c96d122523ce4b688f2916325b4458489592da225248ac979122922fe4bc88be91ab23544a5491f91aa2502471c8d511c5240e49189029087248c421482d924620b2424c949109118f64b2863c901f2594407491d92ca250a41ec965107918f6498863c923724dc31e45c9923e172248cc91d0b91245e49085c8922b24642e44913923617222bcc9150af123be48985789047245c2bc44c191de1302008c8230021206e40d8010902f205c00850058c1641fa7ffc3710e42059c1ce834895a3169c3018ad09ffb06840fe47e38c1e1f8a3aac6050ea9107e30b841e9267089c4994ffb807e40fa1f4c21d07d135ce30b900a8493088412442478442091a236c44f08d911ce22784728e4f1514393416b8a8e05aa121c22104850916110824484830884120426184460982312c6130c4915a62a085688ac715042b145678a82159a266c453099911be227846e9a8b02c47fb4471889e11c2285c6150a151226228848885270894149450d8c2a1432284c6150a11143e30a850e8a23185428847f98c2e1fe23f8c6170fe11fd630b87f4966f20446a2434b844e0d2a1a6c22706990d261138348868b089c1a24347844e0d1a59ac2271ff5080630c820083f718640fd41fd8c3207f23f9c6170fe51fde30b87f6966716b44844437886e4392598c79d21f11dae3b58d72965f08947fe40bd844a02f2596c5ad20112ca630c9004964f067c0e34b25835a1104101c61904052c86240859495b7115c24c4a5d897a135a50bc10d1377075421d81ff8c3207fa4dcc043012d1d562a0875521f9107e3b7841e91eb185423f8594919f34746e9826d1c010ade47a82b704b22cc215bc8f50b5215041958b35137226ec10982150412297450b8adb0c32068444583b507660adc2128b21164a2ca420490f10306061c0168107014207ec3bd87650ec6075459b8347164e1ffc46742b78b3e084c52e820915b6068430c8215142e182c1958b350bf60ed41d98b21164a1024599880320fe0adc4928b2712f207343ca831f117e0f2c2139120911718644454b2b88aa12c2486c4a50b29241e2a78cba8f6b1ccc3da48f5920e23d42d9832b0dbe242630990368c57184c2d9862a920f23d4597832b166a2cc42cc860b0b6614fc2fd8213042a082452e8a1715b618640d090f1076605b459283b5164210243998555120e24344b6892f12f622d41b3831f164e43dc7ff8b37084e1e4c3ff90ee91eb23d42db85af227123d65978b2906562cd45968909202a23d459949098ff6405247ac8f510122cda47ad1410c261e4c2a98b2a91d3447447445538b3614fc2fd84572286154c4868909125e258c4b988f50f7e079c27051438bf607940f187bf09c225cc47cc92f11f145063098529165718942ff8b2a8f6b14fc2fd84090f6944fe88a8972a02b184c31546c388f2405424c86c311e52cb65988213165940c633986ae965b29745988b2906562cd48a0859b0a7e17ec10a8209142e2b6c15b8b2708061e541da913f16421ed63de81750f690ade0d086190c1643dc15b81d509ca2cdc21381fb164a1e4c087876120622cb28a0cb350ffe2cdc1da8b2102ea44fc204853f0b3617ec2aa890d125e22d41b3820915b643dc1d98b27063e2c9289fc733076a2c8289ec6e3092d44ee0808107005944e652e8213166144de30982b6a26b1e3c34e8714a2670df41db51318a36447a828c22120a144b630090268f431e843cf865ca253258c47451018cba0f7c3b1878e90c3235c43050f1834202540e3508586fa10724bbc9790c1e25dc3ef48c18c264212453c961114d0cae89690f11182185c880832b16614406460879d21f2111c89448c1966e44b48808b2711822cca897c79b0c1e10ac877c7610fbd2306400820915b606841d983b5164a2c843b0912b21de10ce21988c0a25b21ac598512b8f3610ac84646298c2618a2894c20915b534be30c847f1a5d420e2d5908280571864222802aa24f030426e48e591f62392877c79b0c1e18643ef87dd084e1bac8778200a24b039401651238a7e154a888c6190c024442890c10d040115862b08ad108ca1b72313c6130c4d447e23c849ca20321ac880511d92c62542827c5a9209d446e22b849681eb185c40280f4903f0044491881ea1071d6484145658a8218142b251019662082488051198b22071a880c86b220123ae4758854a22f04448065115925e2432889c613222316c431348fb92f223ea887c7a3082e44363a687d4a2131a2437e5107808603aa881c87f129944068808adaa09f15048274ad18a822b4212bc54104ad254e4aa8952a2032cc421d90f521e143f62328560a1f3185c40287650fe520662a086050eb2206287bc43f0c2e0ada827c74b209d43d630c82b6a1e718647ff50838a82181484150f184262972877c11b165943ae2a09082a1d3062c0c2802ca1cb18640d681d50405438e26185e4a1c3217c4978972a1bf0ff43de50d58ba2174c1f744e58c32139207ac43901e9434e2d58bea9147174c2e588a2a19f023c044802ca1970e541e590c1917242f64b688c0a17714fc22b8550a1671e4c43e48b792f222da857c6f5214d42a623c891192f224442bc50a78ed6) (ReplayFast.packedGroup 6 0x3ba470082a51ef135d66ba8def054637326bac2a9054e3b3a6a7cd7504e6099c6a74d759e4209946ba5255808a0272929d2531dce0a7c6ff525385420a746e552519ea237841548ebea49f0524285524d8026007c0c7524b84ce09ac7635249808e40f2764c26704d63b226ddc03d008200e46dd52479c0e0a7c7ac52459dce37fc1528f76a48701341205241803203aa91fc3591d4d3aae1368eaaa47b24e40ca523b8096065291cc5f9019e07b23fac7f50fee1dbc6c752378bd6187a91ac5eb0a5a187a919c5eb0a4e187a918c04f245f02bc076522d80a201542b1522b819e3742914c5c309f9489e2d285fd244324e49108ad8a44b046c79e522395b224e40b1922180a6063290fc5d10ba60fc290ecb292436080c49785e1090e142a90dc5910356142c90cc4cb0059095e2d38256a42f169c25b52158096013c2b1513ba3fa44ec909d1fd040207fc0d584b8a423429c3fb520f820604240164cd5809a3352906cd8f215f1fcc85787f4a4171a8c48f8876a4131e6c0cb520783aa07fa902c5830b2212d241fc45b11b620fa901c4870216142a900c6651ff247fe4af8254a3fb07440d381fca3f70d541ca51aba356116a823c1d1208d47e6416893ea3ef44ac219912ea3eb07442f251f3808603b28f8c51523df12f428051ed82ea3a428f5c28707d547a60eb8348a1cb06ac87249798a5212f423c8978a23b14a488e51e78bfe18a22a9c5290aa547962d684b6a15318348544f9f8f2a1efa79ec4cd0bc93aee18f842907fa3e7a434c86903e53ae648b89729bbb3fbc7d983591e09376e36488349b8337046ee8eb91e7a0aa46ed4ddd852e0a941518ddc9d730a7414f8de89b8337047638dc305423ae26e0d1e51b820a9c75d51e585360a646e251e382be06c28f0c0510cfa09228efc053214947760888156a23b12f488e51db917625f489748898fc6222430f51d98d1a1a2c2ca51d5a3aa142a8ebc5290e39475617a8508a3a717c426e90fd0aa9474610e8297046d232e14e82a31e91104e4658412a02f47448e990171f51474e1aa83591ddd474678791d11fa133ae3b08197832e187a66ac67905920922664c4572245318e496861e989b31346758c5106b23322626cc6319aa0d7c6264c6386aa0d4463151d186a23ed28e7c28707e1365e3b08d9712f947360cd90c1863e10ac3b0912b21820e528e5d063113925de8de84ae832f25dc4924191832e005c0c851c9802a02628e3c59b2239471605b802c898340cc26051c38f261ed28e0c63d11b142fe35f90be90d321a428151bf80ce26e28dec049214946ee39990dea373115c7dd51b78d12363a8dac25b005946ce33a91b18d72197286fc79521bd46be821845aa35b1bec3fc45c58b8a13728d5c8e310ed46a656c8939030e469e33b8470a34b12242ca51a3929213728d0c73302ea102474849758ec223bc4be48c5879623144ba519f815e03aa8cec7a90ff1466e23f8508a333170c26e5197897a24528cac7630e4d464e2c08593038d4646027846ea31f11e480e518d8bd21664293845721e1462e085802ca31319dc23951878406461608981170059460e402879d23031d943f8517f867e1c9a8bec761214145ee33f90a4a2f3240449551778a2a40728bac6f90dea0f7a8b9c6b90db945c62c78510a2df11140fe516d920225fc3f1471d88ae17c438e9122a2d7013c238513fa27e1ee28b4c60f03361d8441189810fb9459e27e90930fb9459626e85c30f71458e2f981730e6615528b0c771088a1fe28afc4dd11ee21728aec43f22b1456e04c801f031945663d487f290d3240443451578f261f728aac04b01d5454e2e187dca2a30a3c1f849558b4a25528a7c1d504051b8e011818c8d831bec2864551893e1b8c2a8433583520cd2282c6c10a0a13328a6c47f0a15452e3d087d4a293131c277514788f213fa8a2c4470405450e33a86daa28313142f2494b835e252a89ec5af1211406e80d8550a2731f1c2f2512183fe164c2f187f8a23b115c89184d721fb23dc48550f9888e2cc2878d1230d52249c30f50ef8be2115c89e9122a1cb069c01650a18f261f7a83fc0bf00590cd619a816aa0d319ec238506181ee054282cc4c30a1136467fc8d91062d411e0d3816aa07f1e743fa5037903e246a3dec5fb0f2a100c3de5035816603ca422c80f108940ae02a867f049140963ce87f0a03b12f427e500b8b861efa549c4c30a1525e637584fc92db21d482280da856f0adc5494967813a259602280490ac5258e034859488d311a449c49618cea19dc3c7858f095d25562fe8626929706a4016494991f623c24a1c44b206915862a085609283199c85049378446411a498c21d20b124be30c901c873f082c1cf42378cd608da050c61901410abe10d82ae924709a4812421f843e4182490c26d2055235e10e9068865f087c1974331843e0cc212ac21b04a90a0610e828084fb087413e4283843a0a0a13fc21d04fd0a1610e828488b7112c22d445f8896117a11dc219047513fe30684fe8aab14fc2aa45518a7e15422abc53f0aad187e305861e8fbf183c3ef41f38c2207ca3f0c60f0fc11f7630787dc8fcb183c3f245038c1a140a27ec60d09f9140630685008473086411c4233843208ca462c8d71189245e4978916904724bc411485f925e217a476c92f11d9205e4b08816908f)) (q (ReplayFast.packedGroup 6 0x406c30f535b87d64d661cd82f8a6af185c3d4902907e128de2938a36a6ab022c25945618b4e15829a9c965038d4d462d68858a33325344a7887f11e61f7c2de9198a69f23e44ab534d88a2150c2ca534b81ba038c0164b278b56060c593534985b60b5c3fc533f8212096c99f5347866e4d160cf816aa5a74b4c1305343834601d29a0cf751efa153c73d51198afe446299fc48300e94cf625b84b10ce2429299dc0630086026a99ccf671f660efc7e34a3f8a6214b428b8a3ea66f25ec85e83caa66b14fc2f8891288b314a422c84d6a6671bac3f1909323dd4cc60d1808d038d43ce21d90f2a65f1e7422387f2a65b04448a6532b8ba61892994c1ad08820802993c6eb0a2e1c5a992c6250afe160c28585e103f533262f88cc89f3f17dc7cf51d78b36475a38ec59b0e3943be2cd90ee92c319b44b053118d7e4c42969c22325a54c8e14d927e977b2ed45de52798a4249e2990c1a703f54a1e1379286a4a3185c928513f8bd244fa8f1c06523c54976059925ca2df06b48b751638b3a458a11bc219046d31262d28c48a3c30e1c8f047558b4e1d5298fc3390ed548a637592290fc14866287850d090e486298ed0050a6624ac4a9871aa1cf150487345058a3611e427e40b98bca02e4282531b80d2128c244526783aa18643d186070bc9494e0ea81faa4a3150c22885b70eca165278dc79b24cd1d26399874898c7318c4b947498e9215526abc97b10261ee269bc5a50bfa24e20dcc1b90b29248e69b8f1b12463ad41378d569347494c92849919346082410389909347268c1078984a63308244c253178a8611443c287770b290f8e1f185e4a62b113c22880950b6a12c28dcc51323713c6e69b8d6d1d9e099478d530fa61e200432e89e92626185c2a1876508a216dc2ca81a125bd4c4e4ca821313414c4615886dca61f277432e48e98a3a447c474871a89970414265850aa5ff49dc36c86bb0fe144762fc85a302e2447289fc5990c3d32a62f9913f0aa9322e2988716989317f42b147c1887a45623ddc7bb0b7a1f02622cc49191632441518c4499170a6497f4c499952312414e8c8aa61b00740754be397c632a2835c04f0cee41aa985c20f13e54c266358cf105463302658ccb118b14c1e1da92c49933326414e8ce0a60b08345345303853e3022980c227044a0fca837c06120dd248610d8920845b08b419851bf829a46fa968c067012d2f565ea92d0996332c41518ce0a5ff0a5c62852fd803203ca97dc04d20794be6339804d04894bce1f0928e84ff1ad413f4c038e3e0cc25fdd2f3180630241518bfaa5e74bcc62482a718a14bde13892f5854a2bda96dc03925b54bce15282a919510cae01c832b25b54bc633992ef808e0912976c82d10e94bae35792e98c921b72973c3830fa94b9610489f8988319a462052ad8bae17548e74c5d841e2ad25f1cbe304de31425f7c28b05124b4c956826097ab2f545f7826f18b92f561388bd4a5c70bdc34a86fca5c31a54130506d806e41b296fc9af04122682962c61325894b7601c80a525b74abc11d52c5a58a4b6696b8ab5041a291a96bc20525ab082453652d38c9a097c01652d198922f7c1398cb6a59f1a3c13052cd84c20bea965c06700c60bea8dac28923694b261028a72a58f08245d652c58c261864961caeb14f6084c52a52c196e2082455452a3a5462bc295fc42d16ad4af61b583aca51b4a3411d52bb87c208ea85ad0b5065d4ae634792b780ce0982638c21314e12f5613a8bd4988300e411d48cda08a233219ac18106692f665ec8c7117be09946244bd997b2098c1348bd497b32f641378c40a56b13dc3794c7798a232a41318c7699034ad495b8c4104e2320295bc26b04c6317295acc49196e099c63852b380b60212958c95f25354abe6ed80d0a55b008432e52ab84122b4a954c42f08562b82953c1e301a14a9602e9294a54710a45bb52a1842a2baa08ec6150c3202bc08e529f8d6a0a0208ec14702394a7638186830d454a6e0309294a5331a2430a8617252f1ae437e52958d0e0952940c0ab25014a4e367865c95af27cc503820513f1296e5698a5384122c42441c2550d46247c441411d80c604724f8c9f115ae294c10b8a0293e3296c106820f13e1296e52d820b141d4a461b683f2a39702ac8e5830ca51f00e4119528d87c20a02945c5b30b6e02728f1c1b923c54a2601d845b2086034a943c297250b00cc7fc520b8d061994905928380723fe2940c6b50622472e8e58280a0df0c448378254a4ff02a4140527d8b62242293dc721069148be0218147245d2ef65de8bb90a362f0a5dac52d176949e628b851d176d2ed6290853317692ef628a8527177949de35c86d8a4ab01940dc9254a4eb16a4302874b127149ce2558671009211ca938c66d0cea1e3a937c59f0a36187a936c59f24d717b430f526994ca2b4453352678a421bac93287dd0ade15d430f917909f949964bf8981120224b427e856d0c3d25e637589790ec245b2931c5ab011e061c0e341978b3e14cc0cb5261809219c42558470a4bf1afc33c82b50db94976159804d01e5496e1a683889d57254c4954d4d8c0a181c8524d379a9a09c413582751a6d3536755827304ce3532755ceab1a75496676a82a91be9495e00b80ec9e873c847a98ee9052e3de2790cf2105320a8c7604f219d9e0a747a14d759aea) (q (ReplayFast.packedGroup 6 0x29b2a5dcd8509263efaa5cc481096952de2648510a95f0054a5753318026007c0ca9330a2db145c8b654b5868a24cc0b381c6a9671bac28145e98bd217ac2f78ac4a3db1ccc8f654b1801e098434784b4a95f02dca3254ada102091c33984b4a7bb08849ee8246a957011c3398246a953151c2a08194a2731f4c89c54a7a94e3e643808f94a94f1c243818feaa6a716ac0c39352a94b1c841a354a3839e067421481f2a7430e1c9d054a180b600c409080849243198c490949f88b6236c43d549d83aa1ea469a82ed07e143ae2d590ea80af169c02b46c78d8e0a4a66bd45f19ad526e08684368a0723ec43f8502a9331afc35d83f0a92f00dc0f480d0a6e70e0c9b9549584e24a0a732c06104a936ee6dd8e651b6600fc6e44e65806e00ec7324b538a9e0d8c5a948458f3a180440387d4872f1d841cb4179908a05e2a49c161031952462a085450eb5140e28185010aea454a992c10f264a173c2e9850b0b2207eaa47c1a1040152365518b4b04122b72a45c49308b5522615a8240a90f047ca218b830a6e2ea2a42c5af1012189aa41cba710022e8aa40cb6310062d924e0c3b3138151fe6c793b8a8fb1ab43558d8ea8f72ddc3758b72a8f317b4401936088d31d3c2d4846892c316cc4b0517f8eda45fa9c9c4e3272533262cd8cc8a677051c99d53318b6a4cc2990c1d126412fbe1118beea35318148d449438076250a0cbc801032d486e0d3921a8aa3166c2a846c38a261b0a78dc8011e354fc69f884eea8ef1aac3c754758e962b42a39c7210eb551c65188801145951be355946d890212baa35c6e528d310f48ce54678d3e4c72a32d39105994dd63999374a8c719d43ad54618f261efaa2fc5470a8a0d22a2ec5850a1548a63f185752451516e3c987e0a8b30a3c05f545794e2200c537545596a220045a65453a8a62ecc4018bb0a8a720043ff8bae890b1214285542fa0260b84a1a541ba85e506c5c2542f8a6650baa28c5a917d550ee65585e490f310d4a1d8878a89f0a8c782544d8a9e3e1aa25c4c7017d51261508f48a88f1b942825443a886288c29c8b84a88b337c14e8c96a88714d42998a2ca8830444a1f48df9092237aa1fc4c30a19438e30a90e2a6cb11ac2b14115822a4d92a1ec2f705fa097437b865ca877097417f543991b624eaa1bc3bd1e8150d6261919aa86710f4857505f8cba407c82f541b8a66506a6c9cd931dfe0994798543187fe2dc2a17c52116fd50b6104899ca857101491c516d8dd645b480e5007a00e07caa14c319056d4d7e296935ea2a343648a8802ca84f0ffc15b54258dd62ac2a11c1710aa9508605a80f2a83f2b642b485a720a95076299852d16f9506e28d8b9aa8330c1c38d541782c650560288194a82710648f5536d886a4db29a3c181268d504618c828705ed503e2da818700ad4f8618c93e0a81b089c11183aca8170c640a7533f84d24a920d7c08b035e4cfaa04c227044a0faaa03c6772149501616e87f8a807480c86c44398ee210e48ce83ad05ce0fd224cc4790a261262a00c0c103d94ffe1048aaea7fb0be49fdc2fd27f301b413053f7a29a2e629fac6770cea24e2475c1b711d6447a9f9c04b031d4fc633b86daa7df044428553ed8426298a9f5c20915594fa632486daa7cf06740f953e58caa1b6a3a4c5f30e9101be23084ee80d701bc03553e380c600b29f0c28705994d1e0eb9346a313462427753df81124d2c0aa53dd8c8a00b29edc66504754ede19886310475135e90a80ec88cf135c9db87b880af119c4b29215245a015a8c7c513231d4ee645493b8a7b311842d3895b011612c29ebc0e702b14f562d88624a7a702bc0ac53d18a0e165295fc42f257d4f3e25e8b46a72f068c9cb53a9920a242c43f88f727521f7a9e6cdf51ade048472253cb8eda16529e4c771087246723abc47f26791d1e3ab87470cb925de23f85ad277a25da9e3c4bb12254f1683e8834a23714a488d5127a24e0b329e1c31d07e903be2d280ee92b711444ad53c18f724efe2e184dea2cb23cc4099164a6a34cf402784b092ef11fc2d6897726a14ef633b866d095d4eee4198828a7731dc422187f8a76f11543948d368e9305cc3a453b5852e3bba9d9c7930f2a2dda9d8c4bd266908d6490805d0469437e4168084918b231486f53af800e09829c6c63f27194eb61788510a757115c7ef53a98b8613629d3c2b10dbd45ee02a917a923323bc48c53a58cee11b29d1c38127430144123539f8cea4c429cec05104814e6e0b1834a8ee71dcc3b69000a733185437e50698c8e195436e4c498b4a03bc8348c48a72f120c87345bb8d7e0a4a270c221044a0b3226dc4db0b7613823d6d3930cee17943d686d8a72b058c1b78348a72719dc35e86d8a72319e4123538f8d7e1b629c6c6490db14e2e04081b6a713018c04b538785921b7a84dd09b08194e1616086dea7071dc43fb4b7b8f2a1e4c5bd5381858a1b7a2bec57d0bc94dfe32186510db14df628a9236a6f7042c0ab518b8222403a082c10523154de60888154a6ef0a341f85375880e1eea9b9c67d048d4dc67ac8f4905463b129b7c4870a214db614382fca6d7044428653698c2a11fc8735367850e0be29b2c11900594d8e2f0850aa6c31e549b051b585fe46d417e536188021efa9afc5151735477e33b91de899711fc265535d80ce026a80dc52708ae) (ReplayFast.packedGroup 6 0x3b0a4eacf511e820a8c75f49d1a46a45e48c749b18f2a183425e8eb8932f263c4ca8211134126162cc901a8cb7196c4e6931313b9260e4c18213130926464c889b1130e08544cb465b939a196c4c789dd139708544d049af88063e7a32dc9cd13a256144ee844f1396279493a86530cae196c32686451342275443f89e1135e16dcabe81a1138644bc92849d593ba146c4ea86530cae196c3268645124a44fc4f0d30f13c1272e4ee93151396167c28d8ceb134126be10489aeab0b4c544e54ceb8bda1e542db8209135e55f40d089c324a210ac67549cd8b5e561448489ccab0b133c329864510d61b624bac19b12ea44baac1c79b0dd61f82ac0c445166155fe3a9955f8b56557aabec7690c3206b49a6557b8bb617542ca51318b3e44c2963d2c715e155e63028938aaef19d432e44c18fb61bfc5d8447b88f211ec26055758c1a12f448a9556aae74dcc3c748e59ace13fe0978d2a893311e422b84bd0932239427f557184361a1c83c556f9a7e09a4757556d8c0e438aab5c6eb29b555a60fd85e11a5d559e37d9182aacb1d2c3ea5563896e12cc231895aaac3202c888555f8312159aaaec447291f0434a47555b8ea603baaacc7930bee14c425e86eb29ba536c09d955791e2137275cceb91f3d55560d0810d03f5554e0d090f2aaa3046c4dd51bd8cf646f2aa7c54723e955363b4859488671d843cd912b08661f9287fc5f32a9543463cf90d121fd456e022915aa91700d4a45554b8b3615528dbc7650fee46dc3f955498ba25212361c4570d85551e2ed9180aa8b09c47585543837e437425a5541838606ec2ca553f810205c438e4431886206daa9ec7fb222547e602d8493010a47e435343d5879e0dac1a343d387a60f540ad553b80c240bc07c8843110110460278410aa7319c48b554c3815613dca618284aa6f0ee41a6445d807e1172a9ac065037a025a441c2670d0a01844414c0382ba300a193c0af064d54ce02491a6aa63163c3c7552f8f1e1da4a96c763069142c62a7803f02ba1c7c1ad90b0aa5746144975529a08a0352a93c6e50fc55476a8e8cc8aa4b45bc2f19160aa4704349945153a1ca165289bc43b226d14168a98504aa4305c4891551f8a82413c93a8053102a469aa8ec90511f6463a8acc76522b1546e086913b242a25940a7551983aa1792a11c5f52845545e3b2915c80af062c02b55158ea65142076c01d01d9544e8748ad8a1c343840f650eb8ea643aa8bad175230554463a0874f1151543e31f86890eb61e3a9ecd50d0bc2174c12b806f22920584a4980df27b243a2a86c5e10ba6118c07284eea74316cc25b467d8cfa4e82a45c6632915542e0ea87a9087e0fc2a84c2c50582372a157d08b209a40bc31a82aeaa0f162c2bf85910b0a476425286aeaa0b3d74759826d1b253d7611482731b2535867ae84931ac1348601a8d20aa0719b436c55018b5e4052a7fc44702361fe42ef85e30a22164410154fd9b820b3415b5251a4a227a2469c0bd0d7e234c14954fba0ae0a02a7cc545069553de0d081faa9eb0adca79d4f316260c2450554f3860a0c1c51654f1a086036278bc1290246346a764cec91e2d53be0d18962a9db09840de8006a7d318fc9f44da78446089417d4d299a5204d46d3468b8d16476425394eb8b5211ca41cc6af0ed220e2a74c14903f5539e0e981faa9cb1a2435c930ea6ef00b486c93768aa3115c2a854e38cba407c3a1833923291a96a1c86a4a9c306fc022814b2711537e0d09252a9bb1bac292879319162534a6dc8fb10fe4074a6cc5750fb9535e2fd840b0f7d11d623a8f9ea9ab103c91b5337863e4cdc89754d38f2a100c0e683caa99f0754a6754d1a2821972a67c43b202123163ca831f07fa2312624c5fd12ca3122a66c7930ffa1f72a65c1ad03f90c3e187889f20fa4a6a3fbc7650fed08b63178639045a08ea39ec6670e794edea298ba9175a1ff45d552b18ce211ca950c5b12029427e14a86dc8e7b153c22e909f0e7941be27b8705173514ee27b853aa047160c1d38ed69f4f223436488a7276d3b7e32486ae857b0af41bd82429daf003c13080710b293a1695882389cd71a1c131906e9cbf0b0c18d4c5d9cbe39ac62e89f89cd7081c1048a2a9cbf29ec9508a069b6f007400a809a9b6b0ad49784db39b6639ac0f181e51ba6098c6f44db39b6a36cc0f38e609b6b36d40f38e7b04c639ba6dacdb704c636d246fce5f11be3e9c1af83511d0939ae0f181e51b89397e72f8e6b1dda0d6c76b4e6b86a60d8476f4e5f9cbe39841aa8e6a9f4f237c73f83591d21237e1b1835d06ae3e9a40dc01d002a025a22fcf751dca098c7914219807e237a0e2c14d0086408a063c1c5095a027a062c3630a9e0864333844b018a08ec06380111036238c4248ffb019e05f2063c0c3018e117c0be40c58a9e112c436887310ea203c424910b02fa03147fd54c98e3e0cbaa63c66906c600f411c54c581560fa4a61c0fb10862242a60c01505120912918d231245e12c2914c42f12f133ae3ff8cea8a0721fc47d86eb0a0607c4914540f82364ca28a4c0950b6a180c2308257281e12c40c1895b01be4522999c517266552fe10a89f292bb286c10a8b4a82f705742a7871f02f6257439d48df82f6117e46f845e9283153c38f8940a97b0e641a2417782ba05da78fc26504de3c7a985ca552616))))) (q (q (q (ReplayFast.packedGroup 6 0x2942699528958b325c1958ca1236230b45ff854124e632540f185d90b9a134c2778b53158a0dfcac751b18a82151c0df8045031d328619582390a82151c2e6857b0086189464b82cb191e328461681bf031d3286195854124e63254335804104720a541ae81e5047621d48858ca121bf153c7fd845d0a4e2b325a9c32b0a8249cc64a878316a6327a506d0cf24a11a9e60e86a5a7c604f45ff43738916027a195c32b0d4e0dca195c6a7192e2f6c3528c1d025a016c2c285d90a160cac019873b141a283c43a851b21bd1a9e11c86a706323222742c66d20b9397e1b18e848d4b2f6c3538c8905b231b413280330e7621b484586a499431e0c64f437397b61a9c6448ca106e65652650cc9b192e32845ed86a7191208e409c82c517fd32865ed803304e61cec43a882d0d4e322464b8495010a016c02e8c1d05b231b2353cbdb006608e414a826f0e7621bc44e8c97028a1a9c64e870906211a9e5ed8c97006609bc39d8877123e32843538c9a99432f6c64b8145006609bc39d8875105a150434491b104460064636805d010a122c24792b119291a9e137870f092a1a9a39dc239052a3fe43348665193e1e0c64d46a585c20b6464e92a518d91a8634491b086e708e42ed858704ca31b416c934905b60b5c60e8c9d19261f6c1628bff024228c211cc239065717342bd86248473397c5ed803306560dcc65095970cd21cec2a08af70d4a2ffc3508c8f06be41ac11c831b192a21d408f8149105a325c60e848f2565397e195837319421cec57b86a517fe24ee0a6831a8d4b0aa43e68c8e86570dccacb86690e761a9464d86a104ce09cc6478c6d17b60d7c18d82d9023e053460e8bff014a0aa419546a58f123282350c3730f9a32821b9c73b19421e2464d959b2b2e19a4ac9880d0dbe397c2678373192a325c24686a508b50dce39d8e5f2b26566cacb86690bb6161c33b86db192e1ae464e87f90e021a8449d886f0472531c1af8359185a323c1b98c8cab371a143418c6d05b6327272fc73b0bb6161c133934918d93286acd959d191e565c394873b0b0e15ec3c792711cbe568c64e873b1942567c2ec8585192e14243828b9b09ee307416c814b18da2f6c132861d1621568e35c868922e61abc82086fcab430ee4601559f8b9a15ec3134035892600d2aced5970e5217342bd959b0c4e176c2e683f70faa4edc650559b8bb61cec2c395998fe20b7c3f955978e76564c64f8783193615043c08ca12b0e323c15b82a917fe41ac64a831b023e05240a68c97183a2f6c385827323f11cee64495970e76327cac3c37f2b0d1cee64482b7054a2ffc39d827104c609bc64d8c6d17b6088c34792b927c646c484ec3a105f91cee84e873aab17153c616509d869e0d8cac58c2c8e7715048358c952b2619a4acb823910da21cc85b909d0e761ec4acd836b06fa3234acc8c2c8e7715048358c952b3a0dac1be8c8d185a1c7c2a7873aab3b15048358c952b37562c616854f1691566660183b90845565e64782a3056d56563c48ca0a36315142a1866d2361564e2a0804100723254ac8d06b17fd563e2a78c9eab1b016c0958084ab17012ca5455878fa2561a1b9c5450a8e0f3c1b9834aab1317642a085cd231211ba9f1c0430a86151c05793e28afb15ec2be4ca98b3a32a2ac3c67529212ee629a8539177142ee2cd90ba976f2edc298852d14692ede5198539176d4bb62e78508810f00cc11992ed010d561624591a6a0cb17fc300927687cb1ad4952906505010f8e1f283e2aafb00c409c8084aab3058c0c7552194da547651582111569537624691aa8827104c11d549d8ffa537239ec03f0e7950ce3d49432818b00f40624921887e527201ac035124125061ad8940a95f02bca5751ab808246aa96cc14325b142c633390b0886710ac21954ff8b3a5482624c5a518914dee045937aa92b0a94a4a49858bd6261285fc2b5217d300e1ad8c02a8471ae450243d587320f52690c0771a414d962ce942288bb199c22e42bf857e4be297dc2c925f511a6301846890f3369c43c51b59b4e46d2475c5a311d510e63d48438a6b710d49ad51a98b5646a29abc5f709b94c4e0ec9356a38f17c48e351bb8be646ea037c60300dd498e0d092632275485e021919ea2ff1eac8bf51ab8cd646ac11b4acf80a20e041204a77809e41ac2759217234d27d64fa8a4314ee084456749f5a62627d410a8a4ea627085c989533586ae0d6c7874f318c064d92759ceb31e623b341358efe9e63099c1318f909d673cc478c82711d65284e35f8a12948314545205319844a005401380b724254c5600a8292a627290c1098a00a61f16d404981c6a5b3050409a8dec8c5b3fe43168e64a157078c85552c389161222928d2d9258545e637d94fe9fcf16643da45818b02409226ccff509b23f9a1c3c939070e158a752c44f08a212ba26cc54f1d49077e8c788fd11e617e425e860d08ae547499a81df09b1408e3fe95588cb7196c4e689dca037242436c4eb98b26408a4e5c64d13c1266628a85eb0ade15d430f91792039261e492913e930716cc25a465b9396196a3e0c765100a1f0232dceb90cb64c644c3465b8cb63ae4aa989828a0b1d84282498b8dd61d843ee465b9d72196c4cc82151315141637585049d733ae432d89c69e8b1a7c88f4eb9942e4b7a675c7650f8127967aa8f450546) (ReplayFast.packedGroup 6 0x317a22ec15d006e0f04629829b01521a9c01b80a9043a4c8c31d86350c7221ec39d8c5b0cda1a2417a8c1900c23994407826911b21abc5e9848b0956117462a473b84d6208417a8c188c7300dc14d80a9106642aa195c26b18b508e611683c107720dec61983b106f631d401b829b015208e4141c6a7253d08e666c82210a8a150c6728239047e1ae4350865d19c61a0413588a90152112417a81ef18420494a9d423985360ada116c239053602a41a7832b006e0574116827d189e22341bf88a718063182116c22d1f4e0a0a195c29b01520d3c6198c2906fe00e461d866904760cac436423984720dec6194239853602a401b823902ba00dc14d80a9069e0cc431c82830d4f05fc44846a586f62f82195d04d04f908e6455817fa08a42aa0bbd07b050500f601e8c4302fe011c0bb837b272105fe01e8c4302ee0dec0bf82c720a105fe01e8c4302ee0b1c64d803d188605dc1bd85850af640ac25a9587273a327c6168bdb007a310c0bb837b20563254249817f191209d42a0854f163105de0bb803d25f6310a10fd09b043d05de0bf8c89191e2ffc1538239007a310c0bb823d847a0ada0bbc5410a8e0cac0c78c8f17fe30b40f4823902fe322401e8c430a820e0c64f86a5192a05dc9398c9b192e1c3c55b41778a8200f46218c8f185a2ffc0f4823906da32341c18c9f0d4a32548bd84cf006e05fc64482a7069e2f6c09b80db106a211c0da81768d4b153c559432b82fe32246478bff054e08e41a7803d188616242bd81b3065630b401b81e906da32340bb8849106e2be460e81c7006e05fc644803d188608842a1854700c600b405190aa865708e401e8381188508e62ee85db0a8a151c11c83f107e60e641a442398656151c01e8c430a8250545ff8c8f0a8a151c1a58c8d0472324c1dd8c2d03d20d4c55042398a8a151c1a58c8d191e05fc644803d188608e41958bff074231b4352804700a22f6c616826903d20d4c53f46a5807a4e44621423984722ffc195c03d19aa310a11cc03d188608e45ed8047272108e606085450a8e0d2c6468c8f02fe00f4621832b18da08e4352805128ca2b3a352c17f1912323c15380c1185a07a45478a7f28ca09d400992cf19350cae64785450a8e0d2c646823902fe3224134832b193601dc01e8c430b0a15ec8408c95096a124c57f432b807a310c2a0867306561e0c9d18c951602562c64f432b807a420462142bd8916414a0bfc03d18860b040bf4239807a310c1a98355185a19f464f417f807a310c8488c9f02fe00f45678c4282ff00f462185dd0bb61504616903b192a153c0bf8c9b0ce64be482882bd17fe0db46478c8d07e607a48588aab08022a6a0bfcc2d007a310c81d8c950a9e05fc2c4857b038e16142bd817f0d3a12d45ed8c95092615040da8a7482ff00f46219249007a0b04621403d807a30b48d8832a819715042a3818e807b05fc64d8665065608e411485dd0a86151c2c4803d0196327c3528c1d03f6262464486a704e204bc021873b10da21dc845891f104231b41118067005a4d2c6db8a03091607c494e8c9305e232724c4c5dd0b121a940fd8c1d0bb617642c28587131231b416d8c9d0a220b5c9a48c9303e22b9c5768ac58dd62bc24c4c6a5183a00f40bf8c9b04ce1a1403091ff0e7520863428e648d4b1a9464a80cb193e05fc64d832b0bb216142e6857b192e12bc246882100862ffc27781e309a62af2410c22904720cac562806301351a9611482390656032c64f8ac5007a05fc64d8665052a15142a08547009219ec8528c97099e1a9411d834f06ae0d74a488c8d191e10641a546a5865601240bf8c9b10ea4114352822318da099c41089888d4b0cac3528b52958b052c0a386a7ab0e0b32065c03d02fe326c332832b04720a542a085cd0af60d8c11d8875208a442c065811f0d4e051c5ff8c970c4a078c86f80db192a133c4f8c049280d1a9e0658239052a00f40bf8c9b0cca0d8c11d88752216307435389f1192a11742468c9693e30cac11c85dd0bb2150c2a38049158a31b41118067269641fa353c0cb023e08e414a803d02fe326c3328363047621d4822832b029a2ffc05292a6819708e414a803d02fe326c3328363047621d4822886d21160cac0658c95009227c43538c6d04ce1a14410898916a6399460e4b53865608e414a85430a8e018c9f1802d17fe028c06a4ac582fe326c195804910ee247c2a08c890cee11cc24581930e1e325a410c541192e04f4ac846a78656088c64b882102621a9a410c5430a8e0cac024822300ce00b40518239052a05fc64d8665047621d4822854101aa2ffc07090a50c7e20824f8c32b00921504267940690430cac0338261012e0ebc50d41938cca099c34286a2819708e414a803d02fe326c3328363047621d4885887310920cac2a78ffb08ba122c2678541019628a20bfc32b04720a542a09273192a01043358ac5032630b43c18c9f0a9e28a41b1823b10ea442c4108ffb08ba133c24580cb813e36dc0d9817f019647cc5ff4193958a0cac2a09273192a19ac0208239052a17742a385890b9a15ec0df80450326027c04b9389069e122c033823b192e31b443a910b08b6134c5ff82c5191218940fd826313e12b16195854124e63254335804104720a54114811f19422ffc8d88c2d158a323c166835d029608ec60e8c9710ea)) (q (ReplayFast.packedGroup 6 0xf142158af515e6152c2a684f909f624620bfc32f043e0cac01b81eb00be00f41e4817f18be316c38182e50c7230620bfc037069e09c41bf817f10ea411457c82e5184d0f260f1832a843f0cbc19581eb00be00f41a78283079218fc347863103d2117401b85db0b0e087c17282e30ff218cc62f8c5b18321c0c31cc125212e2be2319c58905ca177417182030a8a151c1388c2719ee2be4319883517de1b24024823b0cd633f2318cc4f04e2338a10fc38b0c620e6c1d08c4b043e314a318c38b04e20e6c1d08ccf19ee087e1dd821e88bb1174138826f17d911765e9827518b50f2619782830bba0cac0f5805f007a176c2c3858905ca0b8c3fc8203076209840338631079218cc0f4845d189d0f262a28547050e0f2492d463395222a7c2178a788c63314c1378be488bb09bc5f043c9844a15142a1828b2aed0cbe02f803d065e0f1e11285450a861afc33c865c865f0cac02f803d0a821a3c197827507060dec6868ce3054e07a415a903b1536153c67e432f8656017c01e832f0d4a0a9c0f4838317e60ad42a0903b1536153c5f3432f8c7e017c1b8803c8657017c01e832b065e18fc3478c3704ea2f441b8c047056a0912197c05f007a0cac11285450a860cbc5e88275186e19cc35f865c865f08942a18547008e019c016867929810cae11285450a8630a41388c370d1e08b635f878683d7017c01e822d03d630a41958263065d0cae116827d03d630a4152832b182e0d3c119886f113a4322197c2e7185507ae0f5832b80be0bb401e42cd84c60caa0f5c05f007a0b3415381e9065e0f241b8822d04fa017c01e8af9106a1b2411286a1078e07ac34a8c3f04e231fa1e3c34f02fe0f1a1e4c32f054e08b413e805f007a0d3c1b88af9106a1b2494783c785ce30fa1b8c2e718350cbe02f803d045a09f4112832f04c62a02197c2a718322be441a907d0d42316c1358820859b08b413e805f007a0b3419783710572313a1b8c295069e098c119886f113a432415c8c20865f0b3402f803d05720b9c63a42cd845a017c01e82cd05ce30fc15282b6859b08b413e805f007a0894166826304d60cba166c225059a4bd4197c6a118b50b361a78685059a0dac1bf832f25ee3062197c23f0d0a399443d886f292a312c630815d06e20bac62942cd989e3084152823312be3992116c05f007a0bac11642bd810a0af466d422d86f60e0c1b6805f007a0894362832f069e161c2c482ed05ce0eb41e382a7059a31e46158c73183600dc0f483bb045a2be2166c2a70bb617741f782cd079230c415a83bb071a2c8a166cc2519ee0b3413593c510410f260f483c9183e0eec1c68aa4879307a401b82a715f220dc82283d71142103486483bb04d6333a1e3ccc519d230cc6718cd9184231d40ae8371871a09ac410904b29910cbe2a285430d1219cc32e42cd99b230d48368c2485070a941538c4e82ff4f6c11d86691a19017e02f836b02fd09f601c8037185108e62a085850af608e211fc6650cc2318211cd407274a012425b417f84fa017e11c805f053602a413d8303018215142a18c3102fe3314666813f292e411445086b9056e0b3411f82210cba1a8434a8ccf18e61c3c135831082ff00dc14d80a902fe0f1a11cc05f053602a411c8cd1050630c211cc36d053602a411c8c2918be0a0e01b828284730c0c060827b04720d3c02f83c906d60b3414d854106e20cbc22e826304e209bc63a8c8518fe2f5c0f492731536153c63d445d85362bda1e4c29b015233446398c4b253e098c9794239865e08e402f829b01520d3c01b83c906da0dc41b58ce5189e33a494f866925750f2614d80a919a2331494f888d0d920f1e1a7837b06fe312c1898cd2865f017c14d80a9069e30c461c929f06da0dc44468c2918761b2462043138cd208ea11cc05f069e0c4c11c83b9126108e60f4834f21ae00dc14d80a904723344665929f1122411457c82ef183d0c4e1fb805f186209f613d830301820db4a7e42398a8a151c1cd834c845b2334206405f869e0a6c02f83bf015209f444783d72159017e14d80a9069e08b41e0805f007208e46198c3506fe30ec334823b10da21bc826889d253e30e41788c2b04c6433211cc05f00720a6c054821d069e057411c929f111a224436488a7046608ec13882630c6218cc334832f103e0e2c02c83c706fe0c4a1e3cc75259e338a189cd0d259e321211cc05f062600e414d80a9069e0f1c01c829b015209c41318c7f0f0608e4642431380be00e411683c1053602a41a7831319b20dfc11c8cf88627017c1788312878f05fc947431380720a6c054834f19ca0dfc68882398cd208ec0bfc17f10e907ae2a285432365017e14d80a90472017c0f586b5253e22344489045053602a410e834f0a820dec1c18c3319d200dc0ae831319b645ec26780d5027e337a189c71f114e112c333881f20661a0449b41eb845a0f041bd8cd905e2339202fc239045a0f041e383c907720d3c6278c2906fe318438f8c530742057401b8bcd04960a6c054853d05e20bbc62f8c190d6a4a7c092888d1122224c4539045108623541978af903d60c4c22481ef01f203f402c805f09f24b3c48b8c5b117a1c0c34183970de10c4e054829b18be4a7c826889b024a176c2c387f106261c0c3c48c5a847308b414d80a9047230fc6278c2906fe00dc630845d0506) (q (ReplayFast.packedGroup 6 0x14246828bc70dd650145e544d589aa052c5f483030a8a15043d3849308ae4c7468087fb290619b44e994e50fe11e9e08687a5a7d62b8a3c3cba308ae2e1239dc5950e9e05242ec85cd09de052c25886250e761e9c5f3849519fa1e9429385130a522f244f787868f4b052c5f3849519fa05242ec85cd09de1e945c847a7829605242ec85cd09de134c247848d17da2e440a485d90b9a13bc3d2c53324f227ac5e087878d4214223a7c1490bb21734277814b096218946068bcf1816123c39dcb7d170614b45c247398e7e1c9a11ac03104690cee19d87268de31e24a8046e38b521652362c3a30b291a9e30384ee8d4b11dc337c5b30961150e32d920d0df914f69178d848507200c14144fb85ca053a214d22103210f066bc8d5d078235c21e3c7a50f4e22a490843919f723ea41e08f58850714b4a6a8f9e80df13ec14185430f4a1e743d485e308420e443379549078e1fa4214838b068e3aec0378ffd15d501be3f48403063e3aec3fd87a70f3a178c2ef87911fce08547fe8a0715d23e8457685330a5a2b8c0378ae488530f1c3f49549072213ec1d985e316c208247fe8ade878f552433783910f3a1ea421084fb0506150c201842907662d841e384f984122b7a1e3c9c10766270c2db87650f4a1e9c3ce87910bb6174430b81a10b2a2d8ca408fe716be0f1c32e868d09023f345ac869f160510a61c884290bc614f2214c4fb0506150c20187a90f4a0e2c1a3879d084219bc18f8cc7198655240e685fb0bbe1e44352820908523aec84687ef11863e941ee8917294603dc27c850d17311a963d487a5068e3ea4575880315d908b61168d508cdf0e442f185d1290a14f4a4643918cde178caa486a507222982352d5490cde13ec2f19251042645bc5b0466f87160eda31dc955032118e60ba816f14d518ce00a86e28a9b2b5c108820714a9152e13d80c1053e50a4a7e43c78b520f1a2a1c4fb0a861ea42e8948504122dc22a1c7a90ba2150ca428b70878f0f1c3a7878e8a8713ec10987a90bc62b84531853d888e3ff227dc4fb148e150c55b853d09f6291c55182830f522aa41fe879d084217441d98aa7063e3ea44019113156914f627d8a4715460a0c3d48aa90f3a10842f187e90a860ecc29e45438f521e941d983468a7b2a9c75d8ffd14f514ee9c894fc89f71744a4281b30bc649448b783b688bb05cc5594391a2de4942141c2830f3a2ae2141c45d088e1174141839088bb0e443ce85d108ba2eac889879d08ba20245d5445d8f3a0f261048aee878f19c43378938878b0814577439187221e7453843c384122eaa1c8c2130f3a55245d5406f80de2b440739142871f0ecc928430f9b820ada116c22d1e4d0b3686781c6857317ec0e690e10f790a0e2f18ffc847f4fc436f42339ace09b47bc422d84e63aba10fc1ad021a080a0f5c54729f105fe21d918680bf0d3c0bf823f04fa087c02f823310de2274866405f847e07ac62f822d18b61c0c614817f00be00f414182b9189e07a45454283843e05fc57b422d847e07ac614821f02fe017c01e822d0d1e30fc1418c4f03d21e2462f85db0b0e1fc46338a8d0e0e1f6c1878c5305d23062141c2b915ed087e11f827d02fe07ac02f803d052a0a941418c2918be087c1c782cd18a90e3e116868f187e15049398bd3026e4cfc02e887b11024124416808509164ac41b5801506fe312c2dd95a118c10b3633686bf18be150436d87cd0fa2319c6308707071d087e02f803d047e07ac1528283052a05fc06085d90b9a087c1c884ef05990e46152823f00be00f40f5817f043e315462f8c5b0e0630a42a0867518c20e3e2a78b1e859b1afc2c3857b0dc2284c3e6878e843f1afc62f82250bba176c2ec85450a8616142c385890cee197434d82e50a22306412e82e30ff2314c101821f160a2c742178ad4847f0dec11f817f03d6017c01e82cd056a2bda166c5850b0e0a54153903b186633946718679078e336c01b8703048a1a6c02382e517c2308409b91f8857b4254188423f847e017c01e90bf06f6176c2e692e6847f017c01e925f099e42fc1e3868f1b6a05fc0f585410f9a1f2411f8c7517c230cc6728ce9026e00c499f805d10f6220446d882d1ff60af211fc05f007a0ad40bf82a715ed05fe02f803d047e0cac11f817f04c6017c01e82cd189e0cbe15c82b6859b017c01e817f059a098c1348bd30a8249cc35f80c10bb2173427783f72a061e242ed85cd0f061f5211fc2a7052a05fc134826300be00f42a0830504fa30a41668bd305060dac1bf8c4b18c249cc33686bf018217642e68c55047e25043d884ef0dc10c1692486a482ff05fc182832f054e0dec63a432f860a017c01e832b856a0ada182c17f0a8230fc152827104de31fc5eb927318f60c142698c7c860b0d3c61f8c2b006e19ac11d887522163fec3c18c8482ff017c01e817f0d1e08b611285450a8608b211fc4d318ad087e27b8c5682ff087c197832b03d6017c01e834f08ba05fc1528305060e0b9462f8c5b18320dac1bf8c4b18c208fc0ae871f071e532445588ad120620941e18c550cee0e421c7c71f0b0a17642888c19179a317c03385dd0bb6161c2c4838b04c20b8c31f87f918a6080c1c78c03115622b44818825072231541e1c54f0e710e462a0804908e6501c24584cf0a76315a1c7c38f072214f42a084290786) (ReplayFast.packedGroup 6 0x177410146ef9f823b9c1338f248ddb1bb4377907899f31e8c3b183390e7128263038a0899ef046ca1f4ce583aa10ec8e74ce38236537a66cc5d92311334e22094ca8fdf02543c487ee99a31e242594ccf8342222c0fd85d303a21f5486782c3029d332e36a9292998f4fec9b34ca18cee12ca64fc14b240d32762238c9b23fa196c4af4c9b888e45e408d85930401325e5478f7e992b409436690a69927111c17f4c8f888e0bf2646c43f03aa0fd2644c01f033e4692642c76522ba4942454c6fb0cb622a2641cd8f23010d9e0ba873306cd31fe2e981fa98f716cc3c74c79821e50fa549c10f15251c6634f8718979714745e54c758d261e2c2ca40b98c1202e2639c52d0e2d31b64b487be98c31beca344c55820e01d2629c43f240d310e6078ba0835f06b410f810d035e54344974c418236404a61fc51723dd140638b894d129e23ec409900b0a0130e6a8690d8986f098c7734c35840a29aa3abc5b5012a1d5a616d3d302ad207e40f897a985737d46d881331c3103b600980ec984f173c3f44c258eca49c497f4c1f8bbe17841f74c1d8b9e306e2ef87d49833033c26e4c1788060a0a60ac7011ef12f6e04a93d697a72f4c1d98bda97af47f48c2820097a7303c5ed8bd716be2f4c10a8a292aba2e9c8fb83b516912f4ea4190f917a530462e885df09dd303e1048ae8981b02543574bd795662f5c5b74bff81be131c0ec810328b12f5e5eb82092aa62ba25fec79317e725ec5f8c8130f7d2fb6288865a97d3130c37d917128d12f9e3b287f897cb037c8924be18b22453a5edc21314d52f5e535821315652f4e5d2880317452f4604a87ee979f1e4c3b0819d085e21f44bd897d102622ec3dc91fb0f7d16fe8b385bf22d1119e37587930bee12f4a6d88f112d2119a5e6c42d2b052f2e2d180811e8909f62d8827c978f18d41404b5393c6100c4ce4b238c320d241a2945f0e4a546231cc2270442237a22ec63908ba291a58fcb3f169e100c5514b1d9b0a3bbc1398fcc9633055c0218154960b480c2618aa0960327644ce821313252bfe1d6923a95eb174c1f94af395363df414b8f5694ff39741b08ed294f3150490a942093ab275453f829d14f129fe53f8ee695ab2a849674aa5853a3cfa550c013003a03ca54fcd67053a356a54dc29d05460d747384a918f460fca4f6c45313d92a3e5478f59054e379a547c29b0532381a546c68f27f12a2e07d8843114129fe4ea82991d9929e67a882971eed232e9b888cb276a3dfa465c8cb05323b5253ac45108a6142432d4a59866e431a1a0c0b30681294e0598292949f15fca984a4593e212ba509c7450cb9280e2f890ba8e8b18143cf87450fa927be35a94c293db1144285865a93d727ac92c82a3054e37424f5ce071dde0a947bf46338c66008c00a8605244215a42d391a693a7009497e49b78c1a4ec21d6c023002e03ca1a0c04301e507061a083ac83730704a5481b89313007c009819492bf461490949418a52115c26d4937900248d22b4c6050ad124c60b481da92070a5c1528de691ab3b547a4829f1be9212e00b8169109523366e88ed505363b12462c0450319230e25e91c6915b18cca498f3c8edf1be43b794688b03160446048abaa4a0bcc10048a78ffa11d244ec02324ad224e4aa819490df14e463148498eca01bc3f948478c7e1924908483786721c9a414c6030b5224e2412c5af0c4911d6897840308e9208621388c4901f203c569481fa17a534a407ca5315011fbe2da88588fd3142428586e501ee401c3f244d58bc2174c072810f09de01240a8427d8342071a118d4cd22061c4a105d22d0481032e98580cb042e082c5754005816a0012065d30b14560834503408780925622041c595269a052426a827d01061fbc5fc40838292052c5e785410a8e1fa404195890196122c14a82c305b2301c5fe818f00ba09945fb81b506ba021a041c14902962f3c08f801900a62fdc0da8231010608e2118c14902962f3c0298bf7036a0064606811f08c6020c607849504e62962041c03305b21a845fe8c1100ba099404182312549032e0a4814b179e00cc08f958909160b641698bfd007a01741328085105221bc0658bf7036a531c6099587180e079414e8a448fd305240a58bcf181a17343128547038e014cac484b705b22ff41328789182a18744db920e84fb13542ca85410a8e1fa413e805301960ed40ca427d82961fbc0e3827c8fdf0b0481d427d85b209f23d3c66504e63fe213ec27d05a600f405484cf0296047c3d38bd3053e0354418904d253e0b845f847a78b9a0b4c01e86250296047c170827d0152133c82c87a70fde035440788311906413494f47ef853e1fbc61481b5149a293c2908a48901f017413e80a901aa20d4418882b209a4a7c62f8c3904ca06d404147ef8fde078c5e88c390f0e30aa3f4c5950b9a052426a814b0fd2014c0e386250fe3043492847ef83c630a23f4c541267a56223dec05d04ca02123d3cbe918ae34143c38c7c8e9f0a7c1508c4e8e7718fc97444d58296165439d8be919f61d3c0a485d90b9a13bc25884d516fa124c680814b17d205242ec85cd09de12c44708d0505b231f4169803d0f0e315c16090310c92094a3c3c0a904ca0a7c1f244d58296165439d8be919f61d3c2e684b10c4a1504abd878709aa2e0c2ec85410926115c68089ed0d42)))) (q (q (ReplayFast.packedGroup 6 0x1bac28e8503129a2c441838718a3770d9c8d28c5ca367130ca0190e2a31305ec7fe508d86ce2d2c536896b175646945759189174242344b4887f21663ff28c4c367064a0a542128b4b14da412c2348249101a46228d8cb990dd62ea28d2c36714da2d2c4b5919787662d848fb955316e14626777917184562c421b3c96b064a0d9c435829524fa1b7a8b1c3b315bd0d9e14a8a5f04b229ac4358a712386166c1b38a64a1ff299c2338a68a1df3bac701829f1ea942be83986dc92d72d441928bad052a21ac5d98259174e4dd4399817512e6445487f8b8906cf2ccc36f432586ce08141928367056e29b41d990ef215e2ea45a58ba1175a2d8436b8b8f162207bc0ba8c5d0ec210bc2fa81cb063225ac5c1809523ba2e64999851701ee140c0a78857280125ae3b0842f24523324294869f23ae115c5cc93a900ee04444b550afa1de07bc62e904f030e060c4ee89d90632483c85750ef975a2d2c5d591631ff92f460738154864b21ac19243858a820e12192c367064a297c5a78b5117a21e4c2fd8bf321652f461d98b3c864b2f441d990ef14e21e4c2fd81cb0c2229bc10389f304b229ac29f91c30e6615bc2cd832514ca25a443f8915299a12ec375911714d143be1d98a7297a346945e892a122e12f463c49171040e46245b28a2f175e2c54217876124fa2e4c12c8ba502ea43bc5c3809517a247945ce847722d943be5b2842f175e48a4294869f21de2e7423b88251fae173c8ea51898bf61e4c8b18a1f16c649f45ad87bf12d225cc47d887f222a465c0f88c3f16ba09645e89188a34b29cc9508a7317661e245d88207146249f48d2809523ca096425991df2231469693e8b95171214a412c8ba702ea154c2e191c6a32f42842b791c304b22d7a8c4cb5f16b2461e0ba8cc8987f1bac61f517194e229848b1c5fb179d31b61038a1e86cf31b41b381b310d62bac8b19523076d458e1b38c6d10d6547203ec07d14160204511407d80fa01ec584515d842228b28add47b16d944960b88e9298db0d9c6368aeb1696084451591252a462d82892cbad23ee285c5b845bf8a3a16fa636cc6d15ba2bbc57887930e9209645744c6d8b5e44945a78b510bf61e4c1088a1b264a24245a38b45169a145c37594db18d916fe2d187610b7d44962d781b302de09640c89125042228bc9928909173a2e4c5d785171d16285c2105125a24a1e4c3a4915b0422548c514515b8f261d245af91f716de084450b8a2888cf145c23351518236481a2dfc6eb08f216fa892cbb304b22e9c8b187330c6e25bc3dd436786ce21ac53682b715d63ff45d68b4b23ee533c5b84d11a3ee287a1b3c3671a2244928a0c7950f6944965a58a6d175a2dc48fb8ffd87662d82688c36715d62f5eaa98a6c86cf0d9c5eb8421076629c452f825914d6064422e91ed0f023a4a5ebd15106cf456c89285b122820d9c5eb82591a22109c7fe4d118f2617ec30781a11a222cf459f8b4922fa073429f897b12264f542e985ff03f62d1408d93ce9a2345745ab8d1116bd45768be91f712f62dbc409908d8e660c925ebcb7522ba2d3a1b3cb5117662d9c5bb831f17ae2e9c8dd896f11660d9a5ebcb6716a22ddc9d989e913ce06842fe935317ae109c84688bf12d23e7c93e8b94a2bb47dc5b243258bf60c928add15b226e2b7456f8aef15e21d843c9915d0fba1b9412c8ae92386166c5718aed13162b9c8b4d02708fe4bb28aec7930bf62fca8adca6114e2297c5398a550bf61e4c4dd811b14d209645358733064a25a443f898b14dd34468e191bb0ade34444b451518766139452a514195be2b8457891f715b93ff69958ffca24b298c52f8a6123ee29ca889c94b26d1440e0d684450ee24af2870c65b021e27b286fcd67024238ea0bfc1d502fd435e0129240a19b005426350c78f26535a85dc29b07990a064468280a1633f8c8c88e18a15f4f7c0ab44c7898e462283cc901203931268ad8c4882f71e6c83c403f807e05ea856ca7524313ae638092b4991b162475c48378f5232322c0c8070b011e9e01987a68f571eac41b47398ec61ce2855c147242d087e220821ea1370b0484850958bea53fa845c6652929412e2d5904a88f73994a1e444d889a11ea345c63f0d1541fea0491508a0b200428241c38386550a83dc66d29c941e6215933682f7199c0bd41df8a26077a4e8c59f13a1220e33288829ebb01dc7ae4e8d80ee54123a4c59d0e91135e74681e31c010e1605a84d684af095c1c28ad0a0eb04946984f31888e0f1a1bfc10d1cca546a1bec37d06fd062e0c58f3086ff0dfc0774bed8ee245e2166c1a111160b32229c45108a62fb21e3c3c7215d41b64058954a0cb20243b285af24e24192082c105201d331e1438cc6a097061c798504987d647a41f850258a82180c261882921c6480c22790d8a03f4c7c805c8a928d1401e23f866e97c310ec08d8be10a153e9e2d78b2d08c22b443a0877f28da3d127d2c5a90ea6544a7a4c76b11513d162a084690c06407ca684f3f8306061c8c24f3d8ece365480f91409da704348074ebb8a824fd483a45618e9618142a0861903aa1e8c75d87d5083241cc2b04ebb8c3207543d1951e9ce300ac1db4e658446089417b4e5da0e61b6a63fcc7f0c4912662cd85130931344643f90a09a1b01fc0004d058cb6483a13ec37d04f933f6306919699f7) (q (ReplayFast.packedGroup 6 0x28747038fc71b221d147e684b304ea1c3c227917b0b4e216425b8481062e284c50086bf151d0c5e6c8848b026e0a5451b88a1062d1d164a38a1d1efe1d1492f8a8e8e8b3f1c7bf87451b0a251c50e8e071b224acc831d03b1f7d1d166c28947143a381c7e38d911efe04dc018867904420a5415a8a9925663d644188fbf01524134227917b253e3f3c34492770e8a40026c8d0551f7e134c2478abc95330a5415a80d101523d62543c8e11f9d287697d8946942719e41108a130dc1280654b85151531251e7bf8d851dde09bc4a3811f1402122c7e38a1d1c0e27ac51b887521164a0c542d0631f9928766c2894714023f1c7778f7f143a3f34259870f009e2a1414a903511952a16332811f04de00cc6c84a1d9efe495c3368a1d052a232c35f86dc94832a1428a8a86943b122c777826f0066290415d8f59143a4a14831c6690f063f4250ec11f10da21d4826882d2b1a0214729800900ba4a7c90b4a019b0a3f1c7bf8eef04de2a0c13792570a4e2a124a3cf7f24ae3f1c29e89fb0a5a28024a2c29504891bce3328fc71ca600746778cf11f9e143438084f70de6251c4a2893d20c60fa494082670456026c40d8f2d0b6a06f49d78131075e2872940c6830d46122c6db51d19efe3d6446592809d57010c6778cf114661294256877d2a6a16525dcd1d110da41341f4933b1ca52cee7559234948319b47e386dd22e61af47e7919b0e122902519ca33167314bc5dc4a419672145459d4a3d948228f290ad2151ca54bd6068852f01b128de0189045105a28dc0685219806248649dd958c8f7b381c6c2867709164bcc3de81391f8d4bce777829f26223d623dece07241e3bbc01880d1106a20c4415904d25e6394c16c87bd1e594bce9888f591dde381ca5083e904ca3f3c976c2db1e594ba67bf8e071f8e46bc92f8c96a35f134c09f803b235e036c317866310623f348268db524fe3d62973c67905824bba95ec0a5257546be01d813f09a646bc06d52bb824e49e295ac03b29e2116a959c48b1b0a04dc01d8fc709a6036c41a883111ba413422d862f24fe497c7ac52b18582483c6c2845509163f1c259928920a2199c9c2874d1fa14a2609c84d325114a9e246845aa54b3d64054929e84773bbc335803b046e422c11d82631f9a3cb495c839b0f06405a949c0a9007604fc949927910623f34826928f253e3f3a949c13f24b2036a947c689206128de004957c946728cc2968a36a4f3123426986632511483e05480a5241e3d62519ca3d0a6628ca8b5c67722d5496e24a848f1f9a54e47df525989a654cc7df5257aa022ad2923c4f71595490636c9503194148b626989f11f7d48863be8ed6a433029409080d0a42f3f3c90ac2f31e5948463479030a41f0b4c729520d971e2e8422b8b82a3ff28ac5d4830b162147ee5d6842f16c147e60968fc6a3e7010c9c451eda84a2aea8f4c295063547965548abb08562a9a5ddd279177614a45e051df8a5228ea8ebcb8f0a6228aa8eac9f314ca01fc52b453d827e04cc0a2853ca39f22a416f84e0a38f491c77751bb853e381a8d8caa9085a2aea8d2c5f728c1465e03e89f2a3132bb45d8842d16e545c653d839f13f114f6729853d1c0d415e82b929ea28f4c642dd51258a3a451a882c5f90bf62e4a846d325227a2e745c9824f897a1bac28b824ea0571e6c4db897b17992d7ea918b5e9cc32db48ad8c6d8a2e536a5afcb8d08ea2d7a40fc1710a7e07342fd8f9f12d225cc48a885f222a07b426890948c7731b456f4325a25e10ac40f424f8c1e244c47e897b29b213f20b7c24f036605bc1928e610c760642730c32502de12fc1278e9302e22d2431dc95516950c9619284bf02de093c0d9863a82df40dc0b7880b169505be81b84bf049e06cc192829502de06442a0860524ea1d2c2d4902b00a6488ca498c4d0f8619dc846416f864a093c25f903702de202c14a90671cc142be1028aeca11b20548575037a11a40dc25f824f03662d2c4aa8191224a2d22846c325049e06cc25f90370c7705bc749863b02de3a4c14a8b1104562b3c7775037864a40dc4064e61a2e2398281bc5af1212409614a86de9ffb4fd472e496b8f261d2231bc2691d6d12fe12781b3064a0a5420e8637097e1c62458c0cf171d1c6627292508c6f441412744bf852a21ac212436782da48e2127c36712d60c945368b4b049e2e3c8dd871915d6072c25f8ba102ea48e442b885b10c621fc31b8cc917060ecc5b0819d085e1d840f987e301ee1b9480791b08e5f08ac18382ac897f2e3c0e584bf1756413c0b6923910ae217443f88f71ffa49d422a80cf0bf24efc43e4719a32e2d2a25fc5f90f26535c4b4887f097e2bac5e78ffc897f523ca91842722fa2d82127c367169629b44b591a515d6072c8128367064a25ac536908d234a2bac8dd87191742181c5a587a307662d845d484bf049e16443978b9909864fba397c9d713b61cba127c08f01ca16dc4eb89db038e2c44029824f231112fe5d08b4b13ba275c4ec89db097e2e64397c24f162112fe261811128ba46ca127c22b0ec210bc0ce81750bea14fc0e5860f0dd61f8c4bd897d13020cb445888bb07ba07b41b48365072e07cc06680c30e5e1cd4190824f00c240dc3cc84bf122546265048b988e33072c5a58719204b46245b8471993b245245c1874b20961e8c8128ba91732) (ReplayFast.packedGroup 6 0xdc77784511f9a1c3c19c89eb11960b9c17684eb1e5a394c7df848d11050ce67778f7f08a23f341388fc7006e133c19c44519dde0af435c803719de33c433686890a7a0a544f588cb28460bb427384ed165e08941f187a30a861f54285845107bd14f67bf8037057a18b479682631f8e133c29e8f59103a381c01c813f01b620d441886c9209a3fe43179322903b3dfc3168f2d04c6133c2758fbf2356122c470462d8d1219b435c8223103914f615e8fc71efe00dc267853d1c0e00e409f80db106a1b2483e82ed1ca60b9c79682630c5914f611286890cda1ae46778cf109ce13b459783e305da150c80988e0857b3f1c11d803714ea0af414a9249052a3f3c7bf84cf19de33c477789eb119613ac7df80410cd611947e68271091a116ca1c929c88cb13b42738b2f07c6119485582fe88cb19b4112806725720b9429e42bd9f8e3dfc7e78037099e0af443c8f5925f6381c09f80a908ca4a7a43ccfcf057a3f1c7bf8709056a2a72232c46511210af67e38f7f006e133c77782bd1f9a09c419cc3391c0e13ac413d4dd1f7d0af67778fc71efe3f3c38482bd1ca604cc4138e6b1e59209e77782bd0cda08ec95c909d0476019c1118fcf1efe394c7e381330e1229d401b84cf0a7a381c052909701ad14f60218b2f21b221e215ecfc71efe3f3c384823b006e133c29e8f2d04c60af470384eb104e3efc7ac91ab09162ee215ec039027e0af406d482785762bda29eca751f9e08ec01b84cf19de33c41728f59104e381c01c853c904f4ae434782230cda010c057933b1296129441c43718cf20dc229ec0a920ae0362232d04501ad0ce609f803912da422a18bc48b013508ee7bf8037099e361411d83171f8e051497d8e07151e0ce47e68275092a119472982e5046a3cb2232c031014a52849dd80d28673361401b8f7f04760c5c14a8fc725f6381c0188a8f028a133c19c8f2d00ba09a42328fcf28460bb47298153014a034c41a8831105620f4abe80fb0a3a146c4358a4288cb09a402e92fb1c0e4cfc440882d2afa123c83143398d7e19e4110868f104e4144a60903b14ea16ec171865d0672307c86a84ee862f08ec6c28f7f006e133c7e38145062e381c01880db106a20c483e882b209a119429e8fcd04ea1254abe921900ba485229ec03704763dfc6c283171c0e00c42678fc7028a036c41a907d10624134232853d1eb249fc31a88271e5a01741348254904f1a2435c86790442207617988e120261ef617885428a7b0cac11d44659c0e36147bf8fcf267e3cb49528fcf1efe36147e38145056a0b947298153287e13dc50c43179b0a3f1c01b84eb05923efc24792f909662a5211dcd851efe00dc2678eef006609bc11d8e0713d604dc06d88350d92422c542928484773dfc777826f0066133c2758fc71f7e0514335848f2356116c46588e3105e56340428e5300ba0b947964037862e00dc9738037062e0164703920f1dde3f1c11d881d104e3f34232829f1eb20b4c72992bb1f7e19dc8b987bc88cb20747e3823b09163bbc01b831700b2381c907925714022a5c29e847f0a5e48b47df89f708ca052c8b9850e904f3f1c11d848b1dde00dc18b80591c0e483c336926126223efc7ac829f0a7920767e3823b09163bbc18b803700b2381c01c920f24ae0a5415892f51eb220d441886c9123a14f47df92611f9a199494182671e5a0b6c7e786a39d720b64729453d8cd6134c95a423b862e00dc02c8e0724ae496455e8533158d0166162814d01e100de18b80590cf2011c12280590d460c5c11d848b25d23efc8bd85491c0e3dfc7e3853d008e19e415a9465069e4e8c1b68e931f5200dc0ae8a99103a05f211dc6a31c0e3f1c11d8fcd00b20c5c82a92591f7e123455e46a3a5f6016211dc0591efe0c5c6da92f124c23d6414a82c91f7e381c7e392e909164a4a02ccf7f062e3bbc7e380591c0e27ac01c823b1f7e4984a998fcd09161c3c8458271241621d443b8fcf208a247c57c8193242908ee77780390a7a0c5c26980db106a1b2411d40599efe3f1c29e8eef062e495c91780431ca601647e686650e1e09c4413848b0d4603c407984cb14811a8e14a82bb1eb202ac188889f113624f48268bc70d45209e7bf8fc71f9a1c3c18b95331f7e12345604059862e48bc7bf8059094a209c49a866d1efe3f1c18b922f24ae3aac02c84a5104e49dc34486b9095a022c6778cf1128e14b45574947934e269432e87a12696365439c81670b29209e7298fc71f9e143c38492468f7b403c7e784f71561016618b92571efe3f1c336922f1ca6010c29e8bbd09e201644e99173075a42b202cca871efe1c240218eef1efe0a5415d8f5923a253141318059013a3cb4227c3b3259d0c5e6c28317089e0b0497d8e071f8e364495890628e8b1ec48189051048a40ec245834f0e9a01447df8fd10e7a3a4a227c3171b0a3bbc7e387451c0e483c2278fcd104e122c3de8fbf0cd64a22227cd851f8e1d147038139062e483c7779279089e3efc33b92f2904f19b482e93111e5a3d643c38a868e8b3f1c6c28eef00660c5c16280f1023e0524729805b0e8a122c4a38fcd163a12cc042804f0cee209c0799173123a02cc7e78eb91eb1251e7298fc724ae24d47e7900f09ee2b0c2968aca8e8b3f1c6c2925724b62af42968ac0889f00cc95787a6862f361492b8f7f128e))) (q (ReplayFast.packedGroup 6 0x4baa5e3c31b145a2634515880328e232545174bb99e523f241338eea913f227c3649286976f004ca58423b84763b1c6b382731ef12be61d9826095ef548c1c74a8d87622a32565c437071d2b1e945957295871874450487980264c32343c68710f10c5618a933e855f0abc86142b381660acc81c48e5842629ba094c12911c92b06104821315da53dc537490d842627ca27fc90d1acd04a627f81291c750ea61d4952092c701944b14035806a3efa063c0c72a6a4762486c1351bd1026e3be878d2a6a243404d40eb852a03aa119c23304d609a46bf4a9d80d2207243dc19310f63b1a543c1e31d25226e44d8a8691b323646e94a998286347254bc20915d92a563b29598950f34746d4812d1bfd2a161da925094fb1fdc9db49a5934a277a520c44718b928de50c8a1d1427284c5894a1da3060b7c5984a1996262c444008b1694272c444018b1494034edc4fbc2db134f0b5c3fb491d923a35f24d2c9d91006278a4b6c537176d251e7948eeb04ca360249fd17f076d24f630c80ca927738941328e2c923b3b9c1328f2491bb23747de84951af52376246848f1afd236e72682671c4923666e282671c0122867e08ee704e635f244dc123026a34aa441c5b7076d08b6441822c908f1e9c16b884704c1220e441826704da34fa441cee91afe099479346e38a821b8a43dc2651acd21e686f8de890eb2adc41ecab51073200455d48359572200c55a483386da1daa418c6fb0cb6089417591b6905f0db439346a3803a005404e40db81b61a8a415c82b04c609ac774482b9d5e09c479348278c96543a40ec61922a5080e8728202902320740928810903b38041358dd2902339341358e2c81b7051409b8dfe81af011c968400381ae000c06d47a788864e0a3a2c05f180d1bce7958f230a9e39ba351cd1d027e2042343c6871a3a04946954687825604dc6d4409b8136027c2db94ee8cd709d41348f268abf15fc3c7453d99d2336c2a78c3289ff050427f43118d1e1e34910423b847634fc13a8ee8847709c41378d7e832755bc13782631aa1036630e8ba880c3122c23840378476018435c80d925ce0b0433c8d850db6064c7e6803704da4bb201bc23b00c2036416086790d721b6c0c98fcd25ce361401b84cf25f6381c907803105b63cb402e8fc70272125406993bb0109064e344874481b3018411d8037099e33bc6788eef01b20f9c6c282db1e5a099c7e6866d2a0e238424584ad09561df47df859503260104335845b1eb2238c41d84511c0e0a7c188445180860534a9a43e79dde099497640d99dde018411d8037099e03646c281931eb20af47038039053e0c4441a86c91ff208dc3328fbf1f9a12ac47042bd858a24ea06cceef00c200dc26780d91e5a01747e381931eb20af4703829f0622157c41a8fcd105619b4344957d0673122c35742bd80ba00cc26784eb1f7e19ac247845b11c620bc0a180848327018416a823a81b3018416d823a80c303647e6823b00c24b9c6c282c125f640ec7038fbf2976483c33192891f8d036611d80610cf20b047e78037099e4144122903b00a23efc749844b01b23d6410e86b503263cb4343909b06da3f447d486670579064e030823b058219e4122801320a20ec496740d980c208ec1608679048a005401b90bf0b76181c3d1909b0fa901867e7823b006e3bbc06c80611f9a0ce479683e71ca60b4c7ac829f1c0e13ac2288fc71f7e442c380848d127e064a1f3ceef00c23f3419c8f2d04ce3f3c11d8037099e4a6c43d883311b61144703920f00720f9a228c665099e13ac7e38fbf00824a9a19ccfcf00c23f34777866501b208ec01b84cf0a7a3d6414f8e0709d63f1c7df8041091a116c46c891d0d45018606c8eef08a23f3c11d8037099e0ce479680611eb20a7c70384eb1f8e3efc316893b1b0918b6335804104ca0174247949f2529018601b823b1dde114406c83391e5a3f3c26786bf05a6281472980610c5a381c90780390246034c418883d01f613dc7e3462d806e181c11d82d31ca63f3c6778cf109ce2cbc7e3943f24ce0f8c27b8fb903e229f219cc66d1f9e133c6778cf105b21a3c82e8e5309160b3c7ac829f0156381c2758fc71f7e13dc020866b08b6236441e81c51b0a541c95c91bf034a20e20e2c05b025a03ea06cceef006e133c0e28fcd0cca03647ac83391e5a099c3168e070622376c941462d899e13ac4138fc68673157c6c28fcf0d6a114411d8037099e0ce427382d90086053437980ea8abf00dc26787a710ea4114885831129163efc2758e068a7b0b3c11d41c59dde11447e7823b006e133c06c8f590d6a2bdc0e28f2d04ca361449d83399c0e483c19c41c58cda08ec7e78037099e0b6482e8e5309160fa4446889111ba41141888e0709d63efc020866b08b5036611d8eef1f9e00dc26782d31ca614f41678f2d00c20714703920f00720364418883d1f8e13dc09380fa8a7b3bbc228823b1b0a2bdc13282cf1e5911467e7823b006e133c14a82c50562381c7ac920f0d6a0ce6a7d83118072157a15ecffb0e3e470211dc23b0672011c33c89451efe3f1c2288fcd0e1e0ce415e823b006e133c97d8e07027e0dc47ac80a901ae20c4822904d1142235c188826b1e5a019c97082f107360e42228c339057a3f1c11d8f7f25e20a5416488e11c0e122c25591af1f7d0ce615e8fc71efe) (q (ReplayFast.packedGroup 6 0x4002379d2fb02a91bbe7bb870d1f8111465da8bba8747026c00d86b90cda1a2447086fd20820e8a14dc1291239026e2af8a1908ca026c41592fb0535026e232855f01364bec099409b80361ae434486fd11c2404c2328a190abe064c099887b08a2010c388809a8abf006c170855e8d47357414f8d3e8abf157c00d93b70d4619e4160917320ce181c16f874d076a1f542f181ff24a11a8e3518a19045a053446c86ef0632187415b82d517521c2c36ecf53053e3ba2351ca190636119416282c10601157e00d86b90cda1a2447082e10dfa50bc1d1c47f0db21e0c60e850a86030e8c09188d8826704cc180855e86e320ac06d8247808e091a14dc1331022157a0dcc29b1bfd04ce0998da8803706e400d87f705d20dc40dc918100de324c542455f9c76049c7bb4371803606e416887f6837306e42af8371003504ce6f481331bfd0dc650c882b06e2036a2afd3b700360ac40dc8a110abe2ee450c455f844a0b4c229925f2136157a27fcc2117511196a388a2a856b00748e441b9803606e423290bf0c0e42fc15a866d0d7e421c122910f262911960dc925f0035117e25580490d5e562492a868a860304fc0928e4a83730c049db81b90dae498400d82b10576286422f86f3186e21ec2698b9083730c04336801b0d7e0adc36e84ff0c9a1aac50c81b918ee1bfc23286810e0a16dc0de91d888cb31dc1128b2f0166119450b85471419131eaa98c5c8373006c33684ff0d1a1d9c35593b70d7e1b743038301044a0b4c18d943f029a0b44351808f076a1fc40dc84c7209e33623f8cce719c241bc61144c78b6e023c34687670d56193430381b923b2413c0cf84c7219d1a8e35185bb193e4942382c7f102a91bfe04f8db7037a16ec8798c5c8de737a46e982631b891a066278ca7054a301a180c30103262862335c65713c113fe9db86bf044a1b7450889e120050c0600d82250d7e0ac433686db14220b4c229865d0d1a3654129860706360b443c1878d0faa1e8cabd8293002a44ec92883b5076606eca5a88df2919032e065813b09fd032e64a8de8807f380437f401b860219e4110801b007e032c02393b72596185caa3876523024bfc2e885df0bc63974164866b295629d4277947d24e643ac04e466b8eca08ce0238ac681f3085ca9040cb807e006c1808679276e185caa3876523024bfc2e885e31cba4f5c01f93b72302006c17c93b700de0ed422380ca807f006c180803f01f24b2c10dc0470cf20884122939125161b341da9573013a3a946ca40f9807e460c00d8a1901b708cc3358f14807f0c0400d82fb01b600fca5583b50fe100fe8c18a19007e1b5c18082c9003619e49d18783209e45ec07c9483174103e69a08dfb0de609a469981e310e9036e00d82fb0602036c02394ab076a4e2206dd183007e0c04164801b186e036c5e3403f86024bc400d82fb060219e497d82452076419c02892750e9a0ed43f894f509fe4d04514401b8602393c9db8301007e4bec1608e4f14220adc9738679044209148338a1900361d34467855f036a36d201fc3010582393482883b50fe200fa061c60718361a9a02ece030e0a37fa01fc3010582393c82883b510ea4b5c18082c10cf2091402882bf20a21d347278e4d25ce284481d801b24ea2b0443a836d069e1ec408f82b7044200fc0da81e30186400c7378e731d1e34cc73f8e911d12388c340821b0d6a017438f8667089603e4421891a836b0adc6ed8875100222c201fcd1d1bfa36e47028df7036a00fa560cba929062b046fd4e4f858219e430b9547230646042e885e31cb9393618082c1063538ce3d087388dff3dec37f8f788e8b1d146534e018e0e1c347e4466b846619ac6a84dfb9b7237f42a78e0481b7036c27f4c958282347206cc2b713aa325406c4d919706144c5cc4c37986e325638287111ef530de7bb87071f85308638587051f91157e36586d1200636542af869a8e9f00f43a78c06978f51c45214a118e7e4342507d0d7200603c248eca11123a283a50acee91c020a7c7a9493b9dc63d3414f8dfa923b200450a43018602284c8c18a1886030c04a7e82fb015e31dc0c9882b0cda010c9658a75028e4cec9c484ad123a26949db93e3005a067c8ec8c82923b460c46dc193008621ec04d91ff29ea1c44a38852f0dae2e4204dc82b032631dc653809a90f73ddc61b8f24905720ac78a924b1ef1064e43d81931e291f6e3698c948a970f7c8a5430186020b7446d8a7d063628dc3ed86d70a961bba46dc31902920adc8778d9113451f6e16e903f146e0c6c36b854b0f623edc48e8fc31dce1f6ca7092610f062e54745904f1f763f141b18ba708ae1cf22a5ca75178e114429c91d688a32ea42978b908747236c7164301860228dc2a58e2d1c66393c712893b0d6a099c6958e4d0efa19b4a838c2118461e343c185951ca211440de83a30cd236a41db829f015200e41a7928c8a97152c5dccbb90dde364638280d8978f0c6c5e38a2d14561b4c4a3c803145d152e2a5811f06360b144a381231c05251e2a5811f06360b14336889b2a0e143c83781231bfd152e3368453178e36444a38eeb1eaa05342a58e029b23114c3368bc7063235fc15b906f1b21376e15b8b95019e21d2560cba9056e514c3c18db50c0e1f542f18ac1156d36d65c880cf156d364648e814d134535fe3369441201e) (ReplayFast.packedGroup 6 0x33c81d8034823b3f1c08e801b02924bec162832701e23bbc02784cf0c5a3efa08ece070f0e3bbc160824500a22a1a06cd0c504a9035e4f685b30d72404c23f850b22e649dc2588c1d08f61d2c83584e080bb1c2418a403f9eb22a3c157401b803600fc16c805d003600fc17280d729fa051c8f983b3028e47cc11193e3023a204206bc01b007e0bbc1798a7d00ba011c9c8801b007e01b4546821a80bb006c01f82f301ae1e9c9db80d70ed2006c01f82f30f4e097402e92fb0446286411d8be30cda1abc2d980d907360e9c3c1934d0dfe38cc50740d980ba4bec00d803f05e6035c3d38a19047619b43b4825d05ca088c088865b07361e0c37f80d881af017497d801b007e0bbc036822327f24b3c31f864d04760f1c50c405d807e017400d82f30f4e0b94a7e825d276e19e400d822301ae195c32989e081af19e400d822307360ec4719900120cd017601f801b05ca53f433c822305de4fe432683c702b20172065c8dd0abd01760658464807f006c111803f05b6114c06b8067108e01749db409b858a0c6a02ec03f0036035c16d845301360174111831b0dae1b4c3668d95025216cc880878f0d321d2c52241298036017401f80d705ae05ac04f40d7807e035c162805d0635035e00d803f05b60b5c02e87f71136119201fc03f0036017404d8129276e04cc03386172a8e1e9c3fb876505c608cca7e8811137100fe00d805d013604a4033803f008626e49ae928b0766003c13086970f1e1d2c83584ae807f006c02e809b0252035c099803f29fa0b8c4fa816b837a080462e40d781ae011c1da93908267019c17392e1076626e406b94fc825304a404d805d0266460c2328a190d0e4bec11d41298136017427f92fb047604a40b5829a82530174094833289ff006c17386b900ba1a1ca7e8679047e1192260d001141d04ce02e81291085026e336801b0d1e017411186af0b6604cc16d845306362804366809b200236542a585450736149a180ca3d148504ce00d868f0cda0174111830108a6320c23281330252019c95c83b313710c06347866d0d5e16cc11186b90d424a6417885430cd6365464688f480bb0174180814d25f6006c16d8a370982228456184fe8983017418082c500360b6c16b87f7276e28444f682230d1e400c57b8ad488f70f7c60e430180ba11ec180845300360c043d3800f2a8e4bec0b586170fee46043b28a13088e130411d806700864a2c2ca81bd24a11306111868f0cda51f43574301a5f605ac43a801b02d60c041d892e10f7a284a0b5c16b230511ee9db801b00ba1304351847b007e4bec30e447b80361a5435c86fd05e2017426082e70d464bec5088a190476019c02192e1251627b43b4927108f51a8e111868f0cda284435184530cba400c35f82fd07422b52351c68f0d72087c37e44c1a76e017415d92fb0036130422982fd0d4600fc30eca191752187437946a38d9a1b4c111868f0d5e40042a585b31b2a0e842a285278b963b5a260c6cd00ba038c97d801b0d2a1bf410f801b0d2a1b3436982230cd62864880823b00ce4a2a10fc6150d2a088c6468526836b0ecc408405d8d46006c0aa89a702aa1a8c00d82d7059e0c6415b805d036a43bc49d84c1142906d684d9067207a0ec41da801304c21a5c3a3878e80bb4edc0aa831914220adc00d82cf05ae1a8c22982230d1e19b4357878320061e8441887d50e9e20ac49d85d3243e0c4410f9189036a0172418c5b325ce419c122903b07622eda415cc5126063242408c0670b6e53b23a3c5830e8d1ef6033823a8e1b061440c46f39eee3b9c1388fc08d47006c16d801b05ce1a5435c822329fa19e4351823f276e19ac303854a8d470b9ca7e86790d2a1ae4111927722e60bc43868615191a149c3359101013616dc1cd836d076d149e47086a10efa1e3447a43a38d4634721b8cd910a4e14545bf430185e2212211fc69504461bec3de416b80360bc459840db832205aa04dcd9507be1bfa010c67919aa1bcc32e401b80360e8c50980db1086026c010831b058a0b0417083008137006c1d186b90d1219b406d89a5013622c443d40db8746284c408802101b64bec0a6822c81b7204401083a30136006c35c8a95063217442ef823e8043026c1d187651426269400d86b91056036c33c92fb217e08cc36d83710042018c37c82f7239e229441948118746006ca11831900360e8c43a9423013619b4408883105ee473c0a994fd29561e0c41943a381360e8c87c8c5c8747026c46c8a1d25f6236c41583a31625236e04d8a1d11b2006c344866d25f6026c87c880f0326303492848d991b2287404d48d981361d9446c932f18b9236600d809b10220552467c09524a120d641a8ab691631bec17a854290f719b44d2809b13da29048db48758d72540c0739422908728b44a38a2a90231bec37c82f505da1c34a7e46ef8dde04f454c47f1977a2efc5e2851317911d1e10092508e231d9463d470d8d72088433c85428e0b059c1a243a9a3f62baa07cc0f907511bce3a390d08ddf37fc09a8d7c8abf3f046be84931f75026e04d855f00364edc50c86ef0de6036c031821a8de74bec35c86890dfa044408c8465019652ac02383b5012d1bbe50c93b70d7220ac34482ed0dfa53f408888da8137026c50c43a38dde1c443858f7881370e8c04d855f0de620aa37fc7a10e4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc3fd83f70016291c3798aa9033220242d78795039e2aec8d88909155e46944b4886310fe07cc5e687e101ee2ac4372805a801708fc1cf8809047e4b241fb87fb047e108c14a8421069e44f41028a7114ce298c8d2896910c622fc43f800a89ff07bc56b423f90160ed421087fb0c360fdc3a3927d101212fc5518abb155e17dc27f8a7b09ca08fa27fcabb179e13fa3a3c7fb0c361d1c55c47498ff6186c3a3c80902dd1bce4058ab88d8b081c505462f8bfa43aa11fcaa7155e08fc3174489a3b2129424446c3839e40aa351c60f12e913c630d816f15e22bbc2788ae08d2f298c8978a608d0f072c570466b8cd63c5c694466b828204bc09d8d168caf298c2158a608c9b1ebc40a44df89be4a8c5b3463595de10bc5b2461d8a823ff226fd2bf09bd0476404861d157618d4523811d15461fec1fb880b157218ee3c9874904b22aca31ac11d0c3a1fec1fb880910162aec2108ab90b620ecc553862f12f6204c8d28909155d18be3b090a12166109c87a8a7a8c3b04743fd861b07ee15de40484be8abf132c889454b94ce095c532429ba3fa257a08ec7fb053620244058ab917662ebc08e83b504fa2bbc2a1d13d264a2e4c5ce86eb097a145c2538b750f36150c2b8857322cd129e89e84a68a8744f488281cd0f36423213ec20514e1047614d880b145e02144058ab904fa047226fd2a915bd0a6e89e829a874b0844537429b874a0a6a216c5c31656137a1d2c7fb10120e9421683b514cd10b61d2842d0a4f0ed4539442d87ee46944b4887f21660ec41f4c3b514c1002e8598793039610b45e694d321421f841e685770ebe07cca6283e9001642d227fc3b3154d0e961d28205155d0e9610283f715760cce8d2896910fe42cc1d88aa6864f0ed4537429b85360c9c3fd880906660e9422ec3b514a90e961fb827d264a29cc5338a690f26469437583a4866720243fd830d0666105422e8a5515e22b945708475076618ea22ec27d14e6299c4f98a6308ea408c530940f14d10c9e14d87fb07ee202419383e70bf611745788ae50f2646944b4897310fe23e42788ae1082a0adc06783b115be1d844c587dd15ce1b94088936b201e12ec571852909b913c6572847507622b7a22ec7b108ba129e20a86de88bb0ec42fd83f706fb0df45ca8b6b16b62ff4897437d87ee0df49d993250bf61efc4b4845d1cc22dda22ed3250bf6073422e8b9f174e11ee29f89b088bb183c40f8b5e87cf29ec5578abb264a46943c98ab123da0e966368968864f20243fd830d066610541d8832686671ec436f432784220c565188a25144211d450f430d90121fec1fb8a7b155e2aec8d2879312d221fc1d88aa7131644bc8be8ab11552109c8a8429b956e2bb413e8a6f05361fec4048bb1055f285c3c983b116c64c945cd8b9116e60734897897b136e09645af429ba2ba2ada13ac76f087a331a134c447021a08d473280e3242508ce119920684ab440c0d68445115509163758a48847f25ec40991a4846b0434a05423385da0dac41b421f874a1b1210dc5f10d8505ae96c8d6b027a346a099c085145d04a655c811d840e2bba042ca7104222ae202dc05b0a1d01761038ad280b714342bf85cf0c4900fe2c890f2806f016c4f74035806a36bc09c8e58806b04b40908e14806700cc6f0812d1b4900ce09081391c69008600d8d85004200cc1698f59006e3f3401f8fcf00ba0c6c16c81491e5a00d4703405d803600fc7e780371f9a00841608b1d16261c047e340378036008401982d31eb2361401b82d90cda3cb401f811d1f9d00fe01082e10067008400d8d851ca63f1c0428fcd092a00cc7e784f70e0200fa019c05d00360b6c16a8f2d1eb209b4019408580363f1c6c28e5300ba02147e784f7025228ac513900f288504a600d8fc71ca602147e784f70cda27b46c2802100ba016c01b83191afe2e6c4e78b990a5a506c5c581291e5a0b3c16b89f71eb23ee45cf89ef041210ac57381af16b904a600d8b0d004236141328eef2076426c9d18fbf1fa22b44749854f172d021600d8d850042394c02e808505820c641f38a0a81af14b451240858d12238435c9423126a50bc50e86fc80bb006c8fc403f970a403c5cd4033892a1a1402d801b205e08d44408e0725f620b477780330109008600d8d851efe050400d8f7f1b0a008401f8f2d05e63f3c02e8fcd04ea1c0c589405d8036008401f8f2d05e63f3c0368cf119de19b4172868f259e0bbc35787690f4e16cc646839b26b623d41c8915a807f006c6c28f7f04d2282c5888b1300423f1c29081111619008600d8f7f1b0a394c02d802100ba3f3413a8b130e063f3c35c82e70d2a00fc33c92fb047e381c54786fd09e204a202ec02100363dfc6c28cf119de19b434786af0b6601741378eef25f64e8c64683110f061df40a98e93094e0ecc1d8856708ba286a02ec01b1f8e00847bf8b1316221c242908fcf043e2c32010c01b1b0a3dfc7968269162600847e6870f1f8d008600d8d851efe3cb41348e53136626d402d866d00ba1ae434488e100420bac06b854281b3056462e405d80363dfc7298fcf1b0a04ac796805d1f8d00fe7778f7f02563d6446591cb061a18bc44f40218d121ae400d8f7f1eb200fc06c82951196508c110802081b3036431a91ca8253029454590c8806b09b400d8037241e1e1c1f28eef052a) (ReplayFast.packedGroup 6 0x244c91c81ed212a12ec5c780c108aa1a9a211c5990b42292a1f4c2330836105c1f4441590022bc21bfc00b150a002c1bf83b50e910dfe1bf8ab7076a08cc1bf8417148e1684a918aa7155243e455d91e510021e6c3b087df130224b491a8aaf082a2ab4a3a85a2882b1e6c40085a10b7e401455885b9152611dc351437f876a084c119837f07eb43e4539437f8426002c3a4952306fe29ba1f4d085209d0dfe1198a610ec2105c531879b0cae07342f7841b056e0fdc40081970d2e25ec4c0832d125a0dec2cc8a6b209e0d9c2a5437ba46a149a12bc8d512062332119c00b04ae2eac119800b04ae2eb41da863b076a095c0058ab50016095c5d48233276e0dec5b88415056e0dfc1d88b6086ff431c4b4887f0f2645f44c5842722a22e621bdc00b04ae08cc9db83b90846002ca909523021a0c645b0847517a22e3a12bc25715720ed4638425787620ed4119825700164edc928837b076a0dfc4728ab686ff1e4c2f683f706fe51844b4887f154e262c1f48aa919c62ac21f4c3f70bda51844b9892d12d221fc3c9898b0bda40145238aad156216846209235155d0dfe1da837f042629821bfc7930bda1d841bf82b7218e08544b4897310fe24b44c587dd200a084c53486e514ca3b4c4f9437f882a4fb21bdc37f07e9095e12b800b1509095e0058233276e095c1bd832684af0fdc2808795077217b41f491e5154e45f43b0897b1302065c409892d155a3e7c55782570b472acc89f853910590fa62d1821307d1168e3ca85ed0ec244bc215821308ea26040cb892d0b4616645e983b50a95168e2f68197076a149e533883114c9140655d82130a4d0fd6539955316ed0dfe1098aba86f7084c55b42778d3e020413b436b8b464e2a119c3b504650a3ea1689aa84d31d948058743203d09561048ae08467002c92882550c76002c1198b1114da27744ec8bab0eca0fdc1348b71082a545c21f8d35056e2ad45d487fb0dca0c1c2fd837f170645e41478b991456481c29280f70a010a3e2d987651a6a075421f87a90c2e43cc3b7810d0dea162476b88a5203e1ab41bd836b07ea0a3c16a82030122248a1bfcb110b46020434f88e922f22e62134c3b9001608cc2119521001609a41bf45779a5e132c2e78fa484d327744ec844706320a6c048826886ff2ad45d48b6114da2c440cd87651706548434f808113ba45e42238319021a2e6428e88eb02e207fc1008ba10ba6160c1bf423594e217b45379457060e0a0c2bb874728ce299c3df89f2846708cca2b823300161e1a119c00b24a208d43af823314c51fde29985210f7f207c53242338eca34d421f82328ebf1d7c2f685a1046a1d943d38415087e34d415b86e504262adc54087bf042e187c4fc8521240e043c55847bf860e24ac4a982170e2e27e4299852d0a422ab44158aae846b1fdc53787f7148e29c42f683b908461d941fb87bf14d616641418a67046a2044418c2150c3e27cc290881fa0e229a211ac5990506299c2f68a5714ca401434f8929225245e411a8a688f7f073453887950bda0fdc3a985a92266545456c8a670b9e1efc14189690ad6167c67e8a6514d2085469789f28fef1d7c3fb8213156e0fdc55987950eca207a416c9f90a4220ae8388ab090231e542f68810903f17b48bc8ab10a4244fc408cbf1124d1fde2d083f7226654541098ab705062aba3dec5ed263908d652b8a65226201dc03f919701ce08d23d7c08115591e9e1098aa88f0f084c41a475f84262ae23a4c0f9121a27e23a3c5ed28f2148463146f380162ad231dc00b24a115de2f6886f28f1150e2fb89b089ff033c28b84bd26ad13c61088a5e894f17e4067915f247111ee3ca81cd12290f9e572820514cd0e7e1088a6486fb1ff48d2421b8b36086a005c00b2a010cce83a8d26862b099c6ac430d88ae05c484a90192471073e0e78aa8856b049409f8e5a855f1ff455d423fa3da2ada0cccb95225e2d6a08ec69f11d1026697182fc80b706049a2400b8016016c4058bae80b7002c55b861b07ee1fec005880902de016c5d885af013229bc1088a2d12120aba04cc8090c360fdc3fd83b502dd016e00587fb0c360fdc4048ab702de016c00590ae80b70c9c005c05b0de61fec30d83f70aee202c02d811d0016026440487fb0a862eca08ec05b047e202c099409990162bba02dc7b1001608fc08e87fb07ee016c4ce89a1148e29ec4048abb061a0664551842112d62acc04c8aaf1892119c55883b70ed206b49b440998bfa16bc4b2854103aa184c2348fa71e7a0ad454e8098861b44f41f3419980b6002c89e830c80b71fec30d83f70aee1ec4253805b001606641d888090bf61ec43fd83f70b5e24241be84f08333016c3fd8211101216bc1d889090629016e005823f0ff629544048a730f26016c20a83b1056e2984a6b876112d221fc3ef898b084e4544534405b847e2024539800b14aa17ec3fd83f714c6073402d9325227a29a487f8a6708f62d7a02dc80914e604743fd83b114c6298423a8a671666027a005c80b047e1fec1fb800b0e8e1d245518a47101218ec55d400b8ff60fdc00586f310122aec89e8333155d002e0058809082a0adc11f87fb07ee081c27f913d04fa4b2488281cb0c221e4c863896912e625c442f8953040a299c91c816d14ae556c1838a6b264e14fc2a98a69122a299425d91168017)) (q (ReplayFast.packedGroup 6 0x106e10a832d0c362034a298199046a554c2108b7514422cfc204841a833306641dc82350c360ed434b90f90cfa06644f3880113bd19f610a81990cfa0cb430d83b921f21a5a33ec32d0332186c33e830d07f6515233ec61b03320ee41968697046a11941d9955503a20d1428085e30aea11943fd87d105961b4c366810d1396333a2bac3b9083a509c18644978a5a14844e791491715035e29c80d6838f3f6c1de8f66833306640e384968ae7148c5cd41c7838e0cb4037823503421d9410a898d1416111c64e82010ff22124049930f00a20bcc17085078f12248a0e3d443065a141c11a83b90bde186c10a895d145a287c511831f0b3e40144949129038e24cc2b988051f6515ce1fd9443077210847d041c78b6e06840e3807714161a7c88f8c9b144d125e0cc832d092e141e1d98234892f186c10a895d1a2228c2196c3b504690c66016895b18a906660cc955d0469066611a819913ce27048fb87f083331f7c11a81a111160ee430c85ef0c3616dc1da83b31022207c1fd95550ba617742f081d11646433c166867d033247dc18f8b17065a106c6bb8ee1083a09bc18c8f72865b1dec3c48595001e353c76e8ead04da34f20ccc5ef046a0ed41d9955503a2174c2f08b230a0220440d085dd103e0fec2db861916ce2d8c581819916b2141c6978b5d1e36400c25e8b5a83332d9c3cd8235039a17bc305859f200a14cc34f8925124e24a443f832d2252523caaa84270ba617742f181d1032e560c16685750ae62d740b68497122608cc0f684d10331207e59e8b4d16a244bc3b0842b0f3626040cb892d1686207c5a3882b821e55a240fcf1b0a4212f489f8b4528ea2d22408c9c313d247dc4df47f7a4ea06523efc2350772186c21087df0836557440647f1876a26f23dec69f0f791f7e20183fb0c9f0ed45a7441b8042025420d86470c9e277c4e489b30d5e1a7c7e6441b812a022404781a1111618642db81bf07660ed420d90cf27ba0d144df9317202d1f767cd8d9f04de3c323dfc1e71c3912e60d084b88cfb19f484080512479106e0d0861903a2411c0fd8347021e192c391841a8ee307940f38dbe897307ec9a184b88a0f1d9c59042358c3608d43a4431b91962cbc4f54235846a0c6c03785070ff639c2283c235076e1394109831b2b0213fc5318bed0c3206b418d87710f7e560453887951fce29ac37181cd046a01bc537899522c229a43ee8a67088a06b43b8940d22de08049ec85068f7f08d43df47dd8a8615ae2b582828f7f084c52f46df856e1074202830c8d2f10841868b1f081215de1fd8b748637084c18d456f8c0e2a4c2c290e2863708d452f8a730dbe548c53091f70636298a27fca63080629c211ac21304690fd65d2840316dd0dee4008b94846b186c11a86df015a0c343fd951714c6100c87c8a70846b0c6c10983b10f7e1d3411a85ef1326265453783f5042a0dec80289f30ada15bc2cc8a6514d6181493480572276109c27f8a7322da0c64534937b0aed0fd6492887f0d2e0fd23dfc213076229c45378993046a186c3a48319021a1efc5398b1919391efe5308a63114e2f44533437ba00a0dea3c3c5d320591b7e537880114e5195e4008b7686cf102c3c34235846a0c6e30d8a170e9108d611a82b70636084c53780ad0c36298c1ff830d039a29842f790f90e9a29cc32b879b0d2e1d844bd8981032e0cb4496837b0b3229ac827836724d113fe3ce88050a950c6e1099523297d08d663884ff088e514c21d82b70dbe0c0c11a831a8f0f0ffc5ba44ff98e20adc056861b0f0e102c36f8303063613fc11ac213046913fe8798c9f0b260084406946905aa542a11ac40b0bde182c5378a5714c64d840e68795046a519c4b9856b0b32299447c891714d612ec3a9932d24d213fc53446df84260adc0568a7114de295c2058215060e27cc36f87f71eed1e1e186840b056d11ee2fd847a8ebf145cab545518be215423a3c59b22351ce64f6921a8e0f27b490e4037825a00da228c4510fe11ade08f896c81f3047c07c44bf815a12fa351c5b328dd196e58288788b73051c8f945a38b1a32322a5c0ad211d0e260568388884b02b4212441d815a1072210c0ad0841149e275916a8a031e7c39c44f38016211226ad4a91159119e3b38c7488a7008c425444d88a646d220dc547191106be22081ae84631ff41184305860a419a20bc7fd08cd0ae620182b887d3046c32d9184879b16ec6e0437f900631ca00dc01b1efd0c363fd801a815b02b4005837f156908ce261920321c6074c0e884d5005902b61da800b0466494487c83b500160dfc5d48bad07622d84928952100160dfc53680ad07d22e82056c00b06fe08cc20b8b7108360adc086879b0c1e07341fb853f0bea05c40568b8f061a48e45c188570653245467e84bb27ed02b61fb823308360adc20b837f00162dc421587610bea05c428083290ff6167429f874d03361e6c30781cd13b227740568b830b6631045cc86eb0fca25ec4be897f122623bc4a984f30da21b2c6ca913486531e6c0e687070fca25ec19690bd217607b2056c4cf07ee002c119837f082e2dc40b8859d0bea14fc0cd876108561e6c30781cd13ae432c588832901021a7c0db884f10a2215445f891512221aa444383cd0d6e02b422693650cd209e2280c1710bea14fc3cd860f039a44bc4bd832d0d52) (q (ReplayFast.packedGroup 6 0x1fec3158b850b364c945cd847923ce2e4425e8ab70bea183c29f85af10d6189c5d785d30f26077c3ec8a172a4655545b98b6314de07340cd8918946b1fec55b92a1040a29ba23aca2d146a29bc5d48bb1156e11d45a6816f081228da23ac475146f21ac5d7447587622d8c23a913d172111d655b820515da285c23a8b72946b2ea44358baf156e0ed45004a338ffe4442073c0e7056d28a641189810fc5283e1868f588c8b1b4c3224a0d8bca41cc2664809941e186c4058809175e283455b4a13a8d645da507cba9156e08243ffcab70ffe2bb40508ba88fff2adc3ff8aed141e43dc5b94a0f8c36202c5d783b5141b1fec500c2cd16991ffe55b88090c361fec1da87ff169927f6a73802c93f700f44fd8299052e313a4fdcca7053a311a4fbc14d220d27ce4f982a7053234624facd851aca0a8469349f39a360a846ad481f81ca2652322c645103d0456322811493df1914a3f429b8c8a0a6a2afc6450abd1bfe32286fe8983191426047f58c8a1fd24f6c64523652076322881c8407191410149e98c8a320a4f3c6451e61278e322952a93c3191466749df8c8a332a4eec6451f49273e3228f448fb719143ed49cd8c8a30e20d7c645035d272e3228be4938f19146ca417f8c8a05fa1e3c645078d270e3229510938319149ec49bf8c8a43924dec645286526d6322907e93631914a7149a78c8a4ee24d2c64520bd1dce3228772934319149a5494b8c8a252a4cbc64521b12656322913a9327191490949918c8a45d23d0c6450f41229632288a4931f191486743df8c8a0f7a4c6c64521d125d632290a692db19146c7492f8c8a24ba4b2c6452005257e32290008cbb191432e402d8c8a00b24aec6391eb2379c1548ec4928f191c9f2491d833e165248dc2991a71245e53f8ec6831b06340c880532af1245600587cd1019243610488a0920f16442c184b091430d3c4504407880e2ae21e1c3c315dd240ea0d8b83173214745d44437965210dc93d47498e925482474c67528e52396540800b14b52386a219487145523766558907185d236e70f8e110a9e36fa46ccf6d1cf2153c7b048938c8a4fa436d86550d72320a3adcec30552379231cc639053a46ea31cceef05423742291cc5718b2179228cc1231b950c063ad8639060214642918bc486030c043adca3f0eb614842928a3a8eb728fc51c8539178118e65e48a3d0a5e2f0a147c639051e1966050899c851f0a3c31cc9d90c72202432c4639937a27640058225044e267431c89ab0cb21fec425840907f6278c4e281d5152119664de89550eb518e64ce89bd13b2002c01480190cb218e4449886b0ff60b344f1465993b2196446c89d9133a26f42fe874b13c654f416648d9933a08144c9475b801608840148019044e065432c88de89c34cd491f8e6c861f089411084e1061d196632c864710d61d6a46ac5b3277923363228225238922b64568b4a8217121c08593429163186ca4648ad81425232455c30d1f710fe61548ec082f70fe40bd48a1880a05ba1bfcb3b06fd194e3298c968c8b2734322489f90125402322c9dd0c8a438496f489b8b3e48ca322c645132d221e2468d8a8ca72a3ca248df48c8b221c2db898f1342191410a89dc8c8b194c322901a910f21ac4c8886b13ba02844d04881857640d243dc79d100a5592283c5070c6d125e24b8879971e145c5cc451f8a4a147c5c248759b3a099479b486f96960fec5b84855880a0fe45544851a94e3e6c7f8870f1fd9213e7468d9321f62cda425c0a102dd211e41882fc870f40ec1c348458b4249aa421c5170ebe1bac4a68712906f14a434f953e906b1d048bf483388c21a8a418c1111a091ade0e593e6820b29d40824333866628cc51a91df148514ae4fd80a114750cce59c86b7177e14ac5e241738e6605cc654412ba79a0ccc09581371b6120b62fd81750e66552a179d3c905e610da25fc3f7097d207e36690011b2a51da408c31f0ec2476c1ca47ff87f605ba3f8cfaf077e3d6a3efc4b90fbe2de41fd8b548fbf10242018b408fbb17842e982c909dd19f602991a68c870e04a0f46378cfa190c78f86368d2f517c17e82f70d2a4b8476b801f2a5919f63218d4904c63562321cd6f1e3e3b5228dc643069112e6186816e883706742178d9721650b362049036804f009c00e801500460b32196c5210a7227f218cc5f70f710b36a04937683331b5c0cc830c846b16643ff91c2846702b452c4199880a0ada050c215046a554c11980a1033243e45bb4233846a02840d081990466422420d4233944255745bb40a1833202844008233059a1fec2b08b72859b085405088010fae277c16640a1846a554c05040f1852a03c2119c7d70835028610a8199138a1f5c20d89c7046a06842f78a2104660cb44459275209e060c0c392632aaa420479f802d219e17840508b6d090e4eb425c40a18fae068444583b316ae1d844e289c724c6109c8278183219e061c0168b070a8216dc28d831901420bc416b947b0ef61f7228dc7d716d2167c28d947b11110b3611a819904662004aa98b72846708ccaa98234846708d42db832d033206842f789c714422dbc59f83b302ea55545ab85d30bba178c0e882cd032a19f4415823316d246345b5467d8ec216645b6867d16d254345b5937d124a523c43f842722b61f8a33ed26f124a23ec43f850516e5) (ReplayFast.packedGroup 6 0x2d9c5cc852514552d9e29c8521144d0cb62a287cd001610843c0878b0f121c9c1ec8815120612bc2c881fd173e0cb41048b690a4a2d9a196c32d15692dce0c881bb037e165483b869696ab1d0456844518f9a02b421088090f0224fa19ec7cd015a002c36a8b7308a20c0446a80950122022c2c883b7067a1082581d35f0a422e2a21ccba926be2e4219ec2cb058602b414789970872055419e88308e231bec0058b030daa19d4336871108a12c0e37d86b905960b0c056828f001625d44f383c705ea2de497f8b95173e2e8c5d4820f16aa2c0c5164ba397462da4292815516cd2e8e29c8521144e054c04a9304973f2bac573852115d92e5e04a83b6972b002c4814b7985960b0c00583a502aa0c025b9c6d50da649042284b6980162e625b3c00b14552d565d4820d14dd27fe00589fe95230e8417d4a11830600b24c3c7652339260617d83d105fd1efe00580ad0f7e2d2a3f0c92d10891efe05687e10f7e028455148399002148428189868fc307bc05688b08f7f02b456e44ff89fe291a27ac6790dad100655c8803156d0ddea188ab486cf17fc262432586ce1002101cab516e2100c5d541af96ce479c1bb93b703be20e40d780a1097e1efc101810f098634bc1108be116e2100c0108fc7008e4a3c3838fcd05be1c3c00d42038f7e06bc5b391e701422eb41bb93b7097e20e40ef8221173204341018b71080600840238993021a100c7298ced039a479c2f687930c1e17ec213844105d61f845b0897b064a244c18e84f52671080e3df810d035e02845b391e7173220e45d6879306ee4edc25f81df0442075421d8bff2aa6526c8a79499040629b45b085830dfa015402385bf0d1252e45c147bf96ce479c0ef81af01422eb42f68377276e12fc41c8fcf0816039c3df45ed8dca1bac63c8b98835f06bc3728c79047d06be0ef8b6723ce2ad40d785330a422ab48208ab0835f20e45b391e7156a17b455d81df06ee4edc11081af154e1d848ab8981125a4014422913f155a291c8a48ab2835f2d9c8f38377276e077c7f68221035e2ab4540928f0d3e3faa450c679160d20e65b391e706ee1ebe5aa8ab886ef2d9c8f38376886f53a406f80e5137d0dde41c87af156a0ddc5a588a107490dde3d78839156a12fc21b860716ce0ddc5b88679074a0ffc53f802086ef1e8c0ea8a9106ee1f523d7c8390f5e28cc1d247af874a02843d749f5a5f628223d7c0ad086e2d9c11083b51422291c4b2867912be2a0497d8a7f0d461ebc4fa483983be2da4050883896d3181c5b38ab516d22dcc1d2910f0aea2dc25b9c19916952da65b4841d07492da60568a33083110de1d28437142e107221bc3a5086e1e8c2dd801516bd10de5b38607021a0e948868241002a16ec3d181d508761f5421b83ee898b13bc33c84c50dad2d9e5b3804d008e04340a84b6796ce44f44064b6796be0e925b1c9bf03f52d7e33c894496bb2acc0508ba090df028443784b896b7271c3714b598d3619725aac0a117551006554840115712d0630c954f044200b44e5805509dd2cee0168b3987020db48234b2b861a33ba594d3ff15c92c86572800b27fe2e3a58ec20915c92a5e5d583c981420f224fbc5a91d751d8e3b1876708e91e7e55b832781422a5a0efcab7064e2bb43cf820903bd1e7e193891915d90c9e55b80a1064d0ade3cf82b6852b0a544fb4b19852a4242529c29514a52c1e14a90da91270a544494947852a251a582c29524850f3614a83cc870f0a541c34b0397b60ada105c2950415191632282b68fbb1f7415b4affa3d60ada2bac2950ae9009e01382b68dbf0a5436f4af7852a4fa256bc295220d09d613a82b68c3b0a5430e46ff8dfe0ada1a0c2950681284614a8a10926b0a5449a4ad5852a4552567c295228d29e614a8a78958f331c15b4ac3a8220ada4f0c9e1056d277e4ef82b695830a5472e4aa199ca0ada3edc7db056d2a7614a942095330a5457f43ad852a0eb24e9c29513a5196e14a865a952b0a54550473b852a1cea002c2950009094614a8250951f0a548554453852a114a469c29511a5281614a8a04860b0a5418245bb852a16ea546c295159d094e14a825295170a54a114a87852a45ca53fc29525dd104614a841094fb542415b4a75a24e0ada535c29520a1296ea6782b68d8f0a543634a59a95e0ada525c295228529269f082b6948b4db415b4a43a8260ada51fc29520d1113622682b68ee71dcc15b49a193420ada51ec29525e128ee14a92f894732fbc15b4a37a55a0ada51ac295233d28ce14a906694030a548f0495f852a40ea05ec29501791b8680882b68d9f1b3c15b46cd8d9a0ada163c2c7056d0b2616482b685830b0415b4249852a0922161c2c3056d0b2e16582b68833106415b42c5858a0ada15dc2bb056d03a607482b685630ac415b428b85160ada144c289056d038607082b684870a541214241852a090236dc2950dc103ce14a80f285270a5414946d58daa0ada369c6d3056d1b5e14a86da884b0a54212441d852a1072143c287056d037606e82b681c7038c15b428d851a0ada1d2c6d7056d0c9e5d481df064e2ebc55b83a5040e28cc57643a5874a2ada193c7b11752077c3ec8ab714020c9c1088ab69233081c55b479f8f3e1f1432247d98ff6540223ac95f056d077e5d484750ff628d45168bb103be25545d141df95da)))) (q (q (ReplayFast.packedGroup 6 0x2a621e3c99108910d163b289c328d10cbe87a83b6865b0ecc16342cb84d65512163c8830f1d0276245809c8587248c0df83b684eb3e3c2468f94846f4abc7fc402b80de00aa0f5c7bf015a07ac66b41f58af6561c3c741eb98ce0d6468a41698a522e0a06ac5b30c8902e606a80b90d9e1b541d2832d065e0b1c16582c3015a0a3c21083b902d207d44ba89bd00de402c3c0919482d3035405c86d5074a0cb416380ad051e1e244de878308c903560b480b90d9e1b541d284cf065a0cbc16382cb058602b4147800b08420ee41ec83cf07b607ac3c484bf078e277c9db81df0a8a342c7828e191ece3e5440a80390152235c7f1888d11221b248228237061603520f5c421077202b414781f5137a1e040f541f580164edc48a8f051c323d9c7ca8feb21160f8446b41eb88420f6c1e783d9015a0a3c30b8975137a1c44805878b0a8a0cfc40a882916e505a60f58789015a0a3c05c86d503d624541d2832f05861e040b481f5073609743b589de83eb110c056828f05f222a47a4833f084105a605c81eb0f161e04056828f0daa1b3c48a89750c2e133c196832f058e0b2c16187bf04ea1f9c45486f91e9215140b488151dae0d141dc8dbb1d660f540fa86651ff221b482684cd06c6385c7c988d71ec9133673a8dbd1cfa02a457d43d59b963afc7668e671dfe3c0c77d80a911ae19848268942868b02e41d2842084eb02e40f58915074a0b0c13a842083eb3fa41b18e9a83d702e436a80ad051e002c1d281eb276e26f42104169815a0f640b4834483d702e436786d5074a0cb419782c7058602b414787bf1e0a342c750836306ae3fbc7d994731ffe1c845ad89df07aa1a4c34c82f8824b0e6c1cc82f881b32a4417e40b9865a0b1c05c81eb01b219b4a8187890f0649dc35d918108c903660f580b9065a0b1c16582c3001603649db891508ca38647ca8feb1e0a19d4138908b0cca49dc43b8fed123e42e206cc1eb0172049419682c705960b0c3df800b099a07d492881bf01b113363c08785184911963df800b276e24546ee413b89c23b8409d8fb483d702b414780b90fa21f34232812500160e3c0f544658da63d243ed41eb8d9a1f3436984190fa20cbc16382c3015a0a3c3df84df089214044e3847508ca07ac25f878f0b5216dc0c844bf8d121a3c17c446588ca3bdc1ad8ed888cb0d8c1ab8fac83d73a0473183591d2d02e6092832d058e0b2c056828f0f7e02e40f584cd294a0d1449983470046005c0b4937f0e4a1f4c3e684bf03be137c224904f280e119474a87bf001614ac1b18dc71de2153c0f19483159914ae70581e310791336092800b071d12fe30b87db0df62832232cfdd1df20d8c74c40b9824a002c1c7841926fe0f6c1e783d9024a0cbc16180ad0016517c59a8349003e18ec9c685b7158e098435c927705ee19dc33a85670172185c9cc433daaa607e650b874883eb07d47818edb06b6399a0fac5731f620d5c74f412583ea0434092800b067a1d220fac1250a5504ee1b18e86824b1b4c056828f0f9a279c36684190fa61f1c3e8813b065a0b1c16582c303ea049408689e1076d04960568465014207e408d87bf001604920fcc0ad08ca02848f287bf001612fc0fc8125824a2a9c18f8aa883f3186408981f9099a14ba25fcfd91de60d647d544658c3207ac1a2802303a2489499041f58da602b414787cd13ce1b3420c87d1065e0b0c22081ad265211948fe811b104d04ee30c832d065e0b1c16582c3015a0a3c25f87d108321b4c3e686cd13ce1bcc086811b0226133434881f903a207d409d8465104f0d2c32586fd26b111963b986d310e21bfa09dc00b16e21efc0568b61068a0c7c7b78fb31bf204ec23246f3897e1b4c056828f0f9a279c005841916e21f1c3e8832d05960b0c3df932926422d841a2831f0de6278409246f380162d845b887bf0de629b48e68bac824b391c6fc8f6f1f66049423246918fa61f1c3e887bf015a44e40f5852e897f0cf425f852a8ae70d641b18e828a5f17942918ccd06b2341a295c9bb084112fe005810d0e910cf6aa98420865b002c196833d01af0dc406b88e086e30dc4515853117510dc6297852d1459035e1b884bf286a035c5c844bf96ce15cc516437197522e3ca1a8b66867b0cb4056828f00160fdc19e83710d222e3c36a86cf156a108438893b7206d0dc616582c3001612fc9bc8370897f0cf4196800b1752145c8c58b98867b0cb419e8421097e14aa388c97528d114ae0ef843d130d12fe19e8421065a0b2c16180ad001612fca2089030a5604343884727a79209d2388c00b1206233c0ac452b82a629145cb44bf867a108419682cb05862c0c9c6811102a6260452292b6867b0cb4056828f074a1f343ed81df0a5a14cc581833d0222403c55e433d81422c72196c711097e0cf419682cb0586077c29c853326f2002c511852b25ca281a295cc410a551c4625f832d015a002c1fb8691276e40dc379469180160e945c744bf867a0cb416582c300161a445d48531097e4de423244bf85960b0c25f937913fd1a46196852d03bd0cf6196833d03be002c228cb0310f10cf619686b90dfa002c1d2880d015a2e5434888330b66209a196c6b9015a0a3c30b86fb0e221f343f587ed0fce0cf4454927708a20cb45ca85b30f9a02b414784210f021e248bf8bff0e4e0d0c5cb956296cf) (q (ReplayFast.packedGroup 6 0x10cc5b884190333079c18640fb82ea06742fa853f039618440f683f706aa30741ca88b9117a23cc1ee88230d6e11dc07b842d229a26dc5cc40cd8ec2067430888570d4a2442018cbad07662d843b0819d0bea14fc0e58611076a2d2c0ba8cc9224650ac1038b8308aa215c1ed8911012a1a92008c2090fb24edc008874d16961f440cc40118fb24edc10285f50a92072c0f7865707ee02b43df828f02ea08245d68a6d076647ec5b0819d0ec2317400881ed018200c44578905019a0254998815102b2430450c8b710f460e944e6822b05a60b749e18364819b14fc3088b830b36448c22a8a0912062da423c86eb11de23fc4be84fd0b861f92018c6570f7e05d42fa83f7039607bc10482050fb229b43fd83b323f62d840ce8bad18ba00440f682070ec216dc4ed89d7015a0a3c9db853f10c622dc45f86b7225602945b887a3074a033436586d1138e1e3c1cb83951432093418e8321232a205c4b288410d5603ec5c1859b215100463ec8bad0ff60ecc5b087610b6e276c4eb86570f7e05d4056828f07ee4edc42b885b10ba22dc45f88b3110a225c4a9912b16e21e8c1d286cb0da2271c3c7869d072e0e5450c824d063a0c84191830704564654155827906d20ab44b2907b01521cd401886ab288200444818b690dda44d232bc7d9276e181c3fd830d0faa0e943d183ff0cae0dda1bdc7d906f62e3a512c3b51443089c00c80290f8d287e22b894121fa425249dca91127514f618483da87fb14f41fe49f9956e2abc28b8ab0931729146f6451f8a3e2e6c29b8b7e91bb227c1ed47f39ae61fcc35c897487b727941ed88dc822b04549b7802c91bb1534435861b13f205e451782cd076a286a1edc3db10d627e41ed898b145e02840bc82cd14360ec446e8a1e9317227c1ed48dda27a28945188a2d13f2229c510879309ca287c0bc8a311376554407b8a27187e424c4c548ab84560fba363c7a30d8d222e2f188d28ed73c141548e188227074c08981fa8c6b18d45d94745876a1532148c22505221c42136c26d1d511a06597844909be3be4455829d1eb515ce2b98f1304ca358a2b9c27304ce352a29ec53d1e5e09946c5453d84e61daa1fecef51d6209b46a043f5859e1a6a03ec09f00fa00021f7cf0b1d6e09b46a4432d851e271c19643578ae62c421a9ce8b1e4a392c7e28ee71cbe3f0a13dc27b06a630c41ae8c4a86a70d4c1a88c28860b294434082a70552311a13dccc5189e0d5c619421987fa102455441798fb22792017d2fb005e01e651982c0805f150402f90530bba176c1a780ad07020db41c182c100f200f41f9802f158e05e466d853d180e331461983050cce2c3c067815d1702020410c41798a820a841ff8c0b17ee153c5b740798cf20b044a280150bba176c2dd82d107dd00be33c8945005e17742a0805f20a6176c10e827b07e60fd466d853d180e3314619830508962afc54480a902ba01e4040817887eb15041508c0b17ee304c602854f077e2aaa02fc05f21020ed42a0805f111645ea02fcabd07022af41c192fb0b0a15ec2588abd25ce0fd457a88dd159e017c60943f5957a4b9c3a28a9f015a17742ed8541158e2b3c5c68afb15820cac94883f48e8b02b43a24afb957a4b9c0568ac7159e15042e685db0faa202c5ae8c42959f237402f8ace95eb15045594acf97ee153c6054ac18a82033c5d2840b180d2af655e8ac0959b02fc0164ac79876304c0f48ce8958315ec2c284b0957b16142bd94ab095d2a7e2ec85850b9a15ec27784b1095e28f4164488b8bba176c2ec85890b9a2ccc3a49251111607ec0838b408e33002c38c841c95330a745fc4a9195323af41548a9094a329443404a9992760a84548c93b1bbe0a746e34a5d98ce31ac2f24a5198020a8c5fc4a459eee0aa47664a2b861a3f42507c2a31b9106e67a881b91eed220e1b68a328eb743bc3ad82a1145518e631c88831d8a0aa45074a2b853a373a122c24514a1285646589d50e163d0a506c36f2735246e3e982a31235281e63382a3197d246e48d8d3a93ff00f414c8cae8e0b1e342ca839d0e0927961ed8c5c939f1c3c38089e5139e3dea4f0c9c120e62b0484f87c302b5273e14e8ed093831f2c2769024930312542478e0e92870c0480783328233121c08c850a923f0b4c9038ace922b1b1c2f248d781e203ac27680b1016a230e3e18ac087f328541fc82a1053a373236dc6bf0cf21b6a2bec6010afa2302441c6391bcd146e599902487f30fe46f142438482090c00b851a90f702cc56b487995ba081c551487795462c7c0b74871915a2a8a28ac51514b920ce35f909e86ff200c1bf44078a26230a1c3c405080d082e1c3820a8a5f088c297410b8112042a414c60510f516f62fe8ae8885b16f421646ff8da61bfa229c54708a5209e2e88af48fb70a1c17d47d3953e34ea3e3c18f07111dae1338d528e4b102c2028b4e8c8b19146b442cd869e0b3203ec07d23a91c861668adc8de7018c46646c9a68e00b2348c2a31df919161518d428c770a8c77d41c1816e0894466894b038115362a691708ae70284540452f815e01b4016452b932e0fca270cbdf17ba1792266ccad287512fe65a8cb70bc9119618483da88bf075420e444390662d544e089ce8843215459f83ff15450f561ea800487c32d840508aa687b728ac05089f887b319c422f43d58c0a) (ReplayFast.packedGroup 6 0x3adc3be838d072616541b28477122222ba221c5ef083a10643df8575045617b421980ad1092077c1838ed523d243d463587a30b6e0a3c302890d28ce2b8c2218a7924562c822f6c41d086616dc056828f001617b406691590eca460c1e7878f0a0241ea2f6c43319d6077a2e2c0c903bd0cb62db8433015a18fc32491d9065915d6005835711c9107620e80b88857479405083e1175a10ac5b840c9819220f2263c4c71de915be5a7880316950f261e4840087c70f8c6c48fd309263f5a1f1c3e31b0e12547ea43e3891e221a07fc3e3122903f607e800901fd158660f80bc8aaf3d041508dec8aab0c240b544fd946a264a27dc04d0cf2235a1bac375282d132e1b18e7a898f3cbc1318f82894f099479a44718b0a15145ac4465a7661e6c5ba445f8fd64f42219c7cd01f510b61c392d514a905a62968168884b1dec76b4415859e13ea1eed0f50e910f6e44f8b70870f291c0508a6c86f74e5c1b841cf839e073434341cf839e29ea1b8c18714210da63cf8ba886ab19c43ba432f92ea1fe2194d1fd24a10c8e5888a8106ae4aaa190cae527fe20945c742b7802205ba156c53f03c2093a155c7931085093639283871545090e1cd824283eb184c49e41ed89263faa0ccc0bb20510336066880100222aea0c8c4c70e9103ee21280b8819b2ad4008c0110fb2033457580fb276e03243a68b4b0dbe10143a58ba102ea1ca450c822b06d222d488a936517ad03ee06687d9276e03243a6801115d602e43e28aa110dd03263ec80cd00222bac9db819101920ed405c886f0f462a82064c19101921f6406689d9276e1fec0f68ba101f602e40cc41ed8b5249d4302904f03da014c238817981720adc3ea40fb819a1f64536819101920dec07d89d900222bac9db87fb03ea02e436686d301aa192c0bc89b1127d05e69db87fb183a14fc2fc8bad16e207343cd9575173234bc108817883eb03343ec8a6d01920dec5c1883714310646064837b0fb203340088aeb276e1fec2ba80cf16e215845d081910b6e16cc5368a1f170506463ec80cd0aea2dc40088aeb03221fec06481f50f1e164c87941f583aa19b484f843b293106463ec80cd0ff64edc0088aeb0aea2dc42b08ba101920dec06780fb07ee1efc0ba819111321cbc50c4191819e17e442f88f90b8a48e2064c0fb00221f640668aeb0c3227645d693b70ff6181c32b80ad0f7e03245c185b303221b7c22f86d10d96271c3c786ab12ca269450c8a330a8a130c1158b9920421bac78041918fb20e949db40c98cae02e432b87bf015a1f649db80fb00220334575861913b22eb43fd86df08be1e8c2b08ba10da21b2c0ba89c703ea05e423280c903221e3c34e824d129e084438a8a6d0dd6338c5cc424d82f203243ec8011019a2bac23287bf07ee225412682ac832315ec2db815b032236f20fac6570f7e1f6406693b700222bac36f87a308be03ec5d685ed0ade2e6423c81f5097613f447d894d14321a7c183871483eb00443ec80cd15d606bc5d685ed276e1b2c4ec86d1138e1efc36f87fb24ce07d43508c5f049b08ac50c40fb8fb203340088aeb276e03ec32b87bf049a240c47084c315260e942c292670dbd09364ec80b90ff616cc3df80ad0dbe1b4436589c70f1e1aac4b28501067e0f3c19740fb80221f640668aeb276e1fec1bd852906e2145c5c18b991a5e307426480b912c2427a066c01101421052008c2090022072c3ec93b70ff62eb45d0874b24ea1814827816d01f62e64375824d21d60ecc5a591fb16c206742198b710f461f5420c80cd040e0dec1ed8ad109d62e0c481847910d206fc830424d8fb24b5a0f6c67724e903ee3ec80fb040a29b207dc6150fb24edc0088ba124ea413c02989d9030603ec3aa847f040e0f6c2658105005a068c37b8b5a81f71f649db8011174218148758b4b24ea413c029854113b207bc01883a50dbe1e8c4f68c5c80631d2c8d4401183961f649db8549040a00441bd8209175a29b401887290e9a2d2c0ba80fb173207b45c1920d0a523324482890b121e22fc47b886128560ecc5b0912b16e2106418681e709b507b65a58175076617d42a491fb16c20934103886507b61aa404a855708aa401a07dc2090fb24edc018874d169605d4394820514da2eb4008837b0bea072c25e86eb0a2e03341d98b6108662dc420c830d03ce07b42b691d2819b145c25e8405094d00c610287d9041229b45d6801106f617d42a493b7076647ec5b0819d006215b42cd8b8301f60aac5cc86eb0a2e407447e80cd11fd0aae10287d9041229b4018859b170600441bd83b316c206748fd93b70a9217d45d6856d01f609344328867019b42f447988bb019903ee0f780cf03da2e6462e811101f509360f786b718ba03dc07d41ed897a1bac28b91a3203903ee04a8757200e013c0a840318fb208245d6820514da0ecc5b08761033a47ec2db801106f617d429f81cb0c2207bc9db8031120a242c43188b7117e244447b86b708ee317407b80cd019e25045c18095085a0ca2066c7fb07662d843b089d9076a2d2c8958b7108320c340f386cd0da625044e3832d072a2e0c355831d0dfd00c610287d9041229b401883b5169500c63fd87d9276e00441bd8209040a29b40188bad07662d843b091fb0b6e17d429f81750aaa33248918207170611541ed8095019a03ec8038b990dd6))) (q (ReplayFast.packedGroup 6 0x119e0058f1088a7002c7ab44438016357221dc00b1a5510de0058e3a8833002c703439d80163f1a1abc00b1f990cee0058fd0852b002c7bf418b81660a52066cf6705423862064c00b019a1d341d286070316443c3ea87870f3a077c19d84eb10d649d406488cb00160ed41d891e9144210dc340433b8016181c066874d03161f541d2895d10d6110a0c5c0cd0e9a1b4436583a50c0e1f0c405818b003e008c01480170a8e0e744ee89c70f160ed421d833b24a21974240881c8317002c1d283570e5e53f440281df10161f0c36580cd260e1e241da83b123d20fe420c818b087641044d187010eb60b7c37e869312761a8c9d08037102a022c4e6443b80160e94a7e91e9101610ec5048903134510ee005880b0da20e9423989a30092240c08881508317002c066880503be0ed41ab83a50f120fe420c94fd23d21e2c40587c30e9a1b44365951528ea062c1b78831232a268c32e834b8696240a20cc74d144226cca3a869f13910d5e066874d09d649d4512880b019a0e9420c8789076a1d2400580e51396196c48189d5029a494414d82d7109e0d5a20cc4eb0f1216cc1da84b3095e010c20c80df12b50e769838547073a278214ec00b1f823d8c14e8efe88532e0c0508aac87ab02845cc439da60e0584229838884a3002c0ea843b07e1033632380cd04a10d2e261848484a3191c0ef886b0016132c1d284b104a2268a19fc19f0059094600584cb096253f41288725074a1e243c583f90e020cfc2028ab50a6614845568ab110b2052c809433f80160e943ad84cb0f161e2414787c30f921cbca7e834b067e259416f83eb07e241242eb839d08cd0cfe00583a50eb6132c3e186cb0e5e53f41288647051e181c3258501067e1bf417084c307aa27b41db850b011e44621a5c00b074a0fe436886cb0e5e53f439286470c0e0d2c32585010dfa0b7c16d82e109864534504956d127600dc1d9922308e643340248931074608b4437849515050d2e00586cb051e1b444e3860712ca1a4c1a58c4d11be1654aa0815f08510d2e1a5834707660e6419444b180160944392828f074a1b443e487c309d612c462289fb13aa278438c89cb0cb6240c3c493548963191c27587c924ea139c3e186d104a21c9414783a50c0e05340a4853d09621854901924f1396161438c89e08963002c3e4828f09621cd44818ee71f8a18e41ac881f264252f47d0473589d63342258c4eb01be03941fb863912061a8c2d984b112ca256c1a185008c73002c773822b101d14f60a480df01ca101442a8ab515762acc1fb8a7b0a7a20e4558453d81ca493c2c289ec8997002c12887250c8e0e944ae88cb0292139c2ba81df23ce18e42028ab50a661484556914d1561094639a82510c8e0e9400580cd119509463928647074a181c3e487c30e6a0944265853d03bd132e005891715e62a6c265425180160944a7e4735a3d20e92397c00b007a1d3c1508a988e4b21ac4384647874a2874368886b100a191a38cc00b08a6058446f46478016232c1868647084118e6005830d0042053431c47158cb23172278c4f11545196632c89d88ddb2a8c0508b4a8dbf4c8416e91fc8743002c18883b107420e6c57f84a68d4b002c3528fc68d6f002c5038b2a8d4b513c7ca46a19ed60a8470d46879f2a0a647b344f78016492c7bc82631dd1064e0058192838b13dc0e246738ce64e8a121c36d0485195e44f863e864f0c9c5d44647801610f4a0489bc8bdb002c2f692448c7f0abc0ef437986f223a2066c1df10d603322f6c00b13160a8c1538dca8afb002c5008675009617b43e287cf0afa1cec84f85770d7e311454e457d8bda1f14500857d0bde2b52308cecd06a23dba128c00b188a27ec12845ef801602cc0588c4513f6056a2bec5ed0d961f143e48a010cea18441128a53137a002c0ef8611044a037c27385ef0a8e05840ad857d019a4c222f7c04b0bde20c44c781568c23002c2758c4513f6056c0b085ef00960ed43fb45efa1da152c9f945ed801628040f58675149631144fd902509da41cc2f68781112613f22f6c16124fa09649f94577801615144fd82250d7e1972238c58708e1148e00586bd0d7e1aec2918577193241ca2bbc00b288915d60058f051f8e0a747b344fd801620349db88ca894f0f3c58f4433801610cc1864443801604ec186879d0f5210ce1018401041210040508aed10062bba20ec99509f9106640d8ad6881f366c2538f0887ef26fc92943d58c0e1e8c1478a0900a652a44f643d385da0bac10042379752028455b41f9807208da05cc1f924a102b61be840f126d002e00580ad076e1c6405c43d18c36227c0b742af80220abc0088ab8879f08642bb8ab887273ddc60a8f7a871b191c32a86d886cb1e2478242578e4a0ada0f5c67501f71afc36b400b81f61f4400580fa83772ecc2178aee827703340ef40378856137a005d09908660ecc3df80ad083a0ee43d184190bda07ac2ba822b18d6002c1e783d1027606fc01b825707a60f5201bc7bf045610cc6a48ec505ba0b7c7148f0d006e3c12005c7bf083a10642ba822b0bda10cc1d980ad0016212477c90f5075206ec196cabb154e10bc53d41bb8412110c20e84190f7e15d411585ed086602b442490f51df231ac6348c65076607ac2db83f715d22bc456f859902ea1d8473681bb037e262419682611156) (q (ReplayFast.packedGroup 6 0x1b1642a8ae88c5f540418680ad097220a40108ba110aa0f0e04a8010815b18aca808a9708120f0c09d8327056e00844258209012a2bc457780110b3e02b21e1d50102760c9c31583c3004202540b4839c8787129c20490f7078518ae5a68aa3115a25545a4862f168a1b1450d862b00224a8452f8205223a2b749928b468d8b2a8c456861b169a081c2788add222244dc25382b70c5601f2317caa323ce22b22b0c59921e1144e259801087bf0f7c3ea43dd966600421edd02700f90e1e2a1851711ad0ab69a78c18846f130c0fed19b002106ae28e8513172101f644f802b9936240c223823721f20f6c1dc801100560ed4253884900ba1e2434f87be805700ac1f08c9b07aa240c22390f902761ebc11b838703360e1c008805d00fa1a7c0408bcb021a00044759129125208040ff926d0b0606ac2e98ab512ce05c45d0402b888e06b41d8806f005645843c5861704020ab40fe43d587aa2ac21edc56107b618bc44f83dc8c5f285c1ed856181422aa430d833c887f248462943dd887e0f72279c0a11551117e474839f8cf21b62191c2e105da50dc3a74011864600444358b86802300445328323073e1fec950439f8ac21ec455683230022299430d82cd076a2d0a008c323002209645c040118c5e2df419180111446117c571932516fe12f455684f3170e17ec29f856117121e4c5c2863f0a2e093c3af88f112d213740f0946080232ab42b0839f00222e121cfc5610646186c55684f3073e2e1a317d13d06450e7e1668b43076a0e7a2b0c89f064513ce435832288bf08145564429887a201c27986750ac10c8e5c184290f490ab62ee845e80bb0c8c54088b1141608445898a570c5e2ccc58585b100ba2c341568ad30342046c63f42ad950222c4362405d950222c4505805d1502224c3ec82ad2ac22c52317ca571502224c41285ff16162c243eb87d90c3621ac58a8793059a2bf43178553161d22c6435913d161609645878a8111262c4c3eb863f162a0ab4586932515a61e4c2d782050aa6295c80a87ef16110ab63c985fb097a145c3af841711e225a458784dd055a0df2449c89f162d215624584cf08ae4e9444948438f1200823e3c74f0a7a123c433475589ee1d5413888b883ab174c0ea88d28adf2ac42928ab68a971f941b18a0688670a1c253441f86c20d7c1ae8ea686c33c3c42183611cd910063c4840087932abc0508b8e8347068c85142c782762c644e488e90f9207aa09dc2c7079204ec87c8aeb156a0c343fd8ceb16e20fec1028b4b076a29b2163c13b079243e4163841f076a22c220fc13b079243e492840198f3a089c00c802904420a3c1da874d0a961f1a200c66d0f061aac3d087d487930f249db42c7869e0c3420084a710aa0e9416344018ff633aa163c4010ff61e741a7828f23061d94219925118ba0ecc2db8991058e19b4543841f181a1bfc67594b4886743e4200c30d14320d3c3fd84332a2e2bbc10484008867129c18643c9861a10cc1da856f07922eac2048ab4879310cc1e483b50ade0c3450cc409080110ce21987fb190915be2b78b4c942b4fd407d4a11819203c23f9c6411dbd021e04388148ac31ea43f9400b801615821c9c00b0725032e00580ca8eb7002c3ad4a07801628aa4e7c00b139d09ee005827a845b002c11647d380161f4a48dc00b12350c1600583049403002c50a49fb8016471a0dcc00b03710d4e005835287f3002c1fc495d801625721d1c00b0745209e00588268a57002c29549eb801627ea4eec00b154121be005886e8637002c18d43c180160f02414c00b10510c3e005830e879b002c1e6401b8016006a3efc00b0fbd276e0058afe804f002c01344b9801612e2186c00b0619008600580208dbb002c36e423b801608ea26bc00b09ad1bbe00586ee8187002c06149d7801637ea4eac00b2091194e00586529393002c4f548cb8016232a318c00b0c6114ee005853a937b002c8d0439180160e424dac00b13a926ce0058a749363002ca8549a3801626d246fc00b11bd26560058db29243002c4904993801629624c5c00b14912626005940892c3002c980493f80164c4a49ec00b26b524ee0058bfa926f002c65849318016311248bc00b237124560059308921f002c51b490d801635d2485c00b1e8523fe00589a291f3002c90f48ef8016405a474c00b29f923960058c4c91c3002c73448d78016337245ec00b1ba522e60058eae916b002c62848b380163022457c00b1e4d22ae0058ee89133002c79547d580161f5244bc00b1bf922560058e489127002c7df4887801635ea434c00b1e9d219e0058f7490cb002c791486180163eea42fc00b1c9521760058fc290b7002c6c0485980163f2242bc00b1e51210e0058eee907b002c7724837801634fa411c00b1985207e0058fa29037002c648481780163e82407c00b194d200e0058cde9003002c7db47f7801633c23f5c00b1c451f960058e928fa3002c69947cf801635c23e6c00b1d150fc600583f08f8b002c6bc47bf80163f023cfc00b1ef11e1e0058fca8efb002c7be47758016360a3abc00b1dd91d560058f148e9f002c7bb473580163c92397c00b1bfd1c960058d1c8e33002c7734693801635f2340c00b1c59191e0058d508c73002c6f4453d8016359a265c00b1ca112c60058e2487e7002c1f943eb80160faa242c00b1ea1) (ReplayFast.packedGroup 6 0x44813819705e2419423f809881b7051c1c692fb0086032c06e809b258a06d412c838d271a017441285af0b9a174c107802d06d24adc4a5839b0762036a1b4c789065313dc3aa88ae841f1dec4b141b5a4a232744064147a5f6010c065805d013601b40da886b24a2051c99086590e32268413180670e6906d63a7886b028f494432c932101ba010c4d089bf011601a40fd93631205032e44080f31382409449889eb0f8602d204dc06d00ba032c0a3825501360c2c48c87fe828f16c4309805d25f602540e8927d0c4a00442e686010d3e4e3446884f7036a22ba065c05d06d2032c04a80110a4e1e2434f83950f7e0c1c29480e70159032e02e806d04aa083c04dc43702621d3a036d2fb0196026c02e806d0b724cec547922f0b6a1b3c36a8b3318ba083c1b487150342203c3a789c711ea2d9a036c23b0326051c03692cf05de15343a488a31049083e12a91ff0616083c3ff41478476064c036844e81974bec0a381490652004429380cb11a21a3c1ed432986520f521edc19300b90f560a38cd0865305240a392fb20d6013c12c839f00ba064c03692cf0a5e0bbc1d98328873f4bec11d805c872b1d3c3cf848d10cd0dfe25980cb00210dee99089fc86270d7c1894343a5f60d0a1bac16d03ca153c564856917190d0e160895f25ce384c2598d2513020042193c49300210ab601e8cf5077a200a146d38f11d109fe23f801084ab23744f241f38b5a00420ecc2ed05c223a20e8c1df156e227c19341c983be0da42ff83db15da49f45378205156d065e2d684ae8217042c2fb9105155d05ee3e9891b106e0a5c221416992460172085c7931aae455a07ec4eb061d00c62d994ea8057150402f9052804f2a1402e8a7b18ba494405680310056009c8b1402b952e2bac62e9251015a1fec1b4880d0b6e05a43b2802b01fa1fbc630801115c2167c60b402b80ba1d9462e925102d22bac2fc87fb28ce00443f7802b15cd03f60568ae70eca185c54b8aeb18ba4944181810b00ba23ec05684bd152e2bac62e85f9060e03f426e88f311ee249c4b89237135e15b450981d081fb182c06081e702f603f4570417ba8d2262c37a839e821712f44d585f911e224944b48c190a2a137489f889b08aa03040f38ae9002255fc3dd9397012a1ca40a78b270ace264c0c3802c805712f45758c5d0bf200ac478894d12d2306438b89af28521b9439381d0805712f430588fb00561b94a348ae1080603f62b5847a80570dfc2b69176804f2014015886b02f64b1c43580ad02f617e41c5836902d220143fd802b01fa109c1d48037085e042c57384bd0dd61dec0138307055a1c5a013c6eb13a200443d189891486009c48786e10bba075c0cb913f15d20dec8274197921e0a1ca1484bd0b6e249449394b311e603dc4d98ac30d2e08f40d192d2821726243fd87ef00221a7c44d892b12a6506437081d7021505a60b4852d0a2e1fbc5cc40fd8ec2183c43580ad02f617e41b487fb005616dc07e84bd12f21bac8b6933300221f8c93284770ae203dc04a897b15d623cc0e58c19122650a43cd814f03a2038c14389b3076a52b207ec17b005621ac07e8ae704122e6207ec76110d602b40bd85f906d220143fd802b023e0ed4a4687ef23ee004434f81c903a21e8c0ec8aeb135226b40cb859f1136170c3cb87991112249c37286e911e611640889429050e40cc4d982fb1082223490880fd04fe38da0ecc28f0fde004434f8209033a12e40f2828703b2007c00b852b02c61e2474d41d9850e50a4088828f0c2a1d841c587fb0b6e042c1f9831d28be0d2439183950c9622ec76b897d2a4e0bea085d429022218542db85dd03b2263c3bd814f1342068c08541d184aa2dc20e1c02d132e070a0e4c0cf233250620e1c9a1051a02fa0bdc38b10d60da440287fb005602b43d8811f133e266c55a8abb14f60cb430585eb0a5a1d840ce817b124a249c4958863116e21fc28188f312a621f43f18ab10b8e17042e186b30dca1fbc0f980110d3e167c22c94191222070c89787970dd240cc31e847d15462aa44648959298a1d34143840d0e6e114a0e1c19d10222aa41cb824b022250a43ed417b8a5a1fec91b889b0ada00448b687ef156100ae43580ad0b6e18640d083b307c20ed414786ed00561fec40488050ef603543b08a1710de2aa4aaa842b156a1e6c2e981c90bba17840e885eb032e2c8c0bd8595002212043c086fe81ab2aec0508bac8057068443580ad00622ad42f5802b10562ac455b84bd156a0cf487c8aa91e362aea015c86b156a0ecc1f0801100562aec09d8ab71136249447d887f0a0a44bc1ea8ce3155102b65c783c9165100c63179501006202b426780d5015a18ac31783fb2a0200c45b887a303ce133c33e920d099e1e8c33e9501064e04ec0b490b081ab18ac1fd8b710f46101414785b5012a04ec33e80d50e7e11d435584812972070c835877081ab1e8c33e9331012a0ecc2da862b080a079c14787d501aa46542e585cd068654bc18889a100ba37643b88d2704ca0dd46e840318c5618bc1fd81e703ca02b42fc95010142082457087a300620254193813b0a5a1584574867d8c0a1d2c3ea4561a27e1584493845511e6401c57384bd09b900c609d8011099e46340188ae88c5f02b4a8084cf061a18bc05082090f4a004436292750cfa413a3d2c0950041))))) (q (q (q (ReplayFast.packedGroup 6 0x25942bb89310afa001406586010b8a232a076c0af01da23a402580e709d605ec2be8d3724fa063a076c6b911d2012c32a80af10621af4076902503860506965815681db02bc35c88e9009619544238125089203b409d814082f723a427e80e682872a54130414191d2012c09280af0d721954423844901da186441882fb03a213f440689a12596145411783b5249a15041d0885081db1ae432a80af10620bec474913d0b5e40944d080dd00e62d8c2e985dd073e189a057c1250d76194432a864911d213040a08143113a03b41218251069a227c31f817b050a012c057818f1a8a53da142c61b11d20a141c483b50f0609844dc8168850b518c46f887682f716940bd424391d204940a081430e8a227432a86510c92130412a86bb069221e444e854d0b6205eca31923b11bd05ee30985fd0709050e47482550d761b3c2f789b515ae050c0bd414191d21954328864909821aec35c81410d9e317427e844717cd050647486550ca2192426086bb0d7205044068a4117cd050609d82550d7205044a1812e828323a409282430caa04ec35d86b90c82051c17787f50282094462e414184aa00dc6c681411f09090e09d88e90d720bec0a3863700b904be72d812f1f29049635c88e9024a03640a3d22f151e1b3a092c2430d720364092893d0ca21924320865513de23a41d8805d045e00840c9814708ea0bbc31f839111de2cfa121c6b9127a0ec43c1805d045e08ea057c04b0ca2195432480af10622b544ef8ff6845f194432a8649084211d425341c5937e0f4a0bec4b3064d05769338c5c826f0824013410587c6144a067caef081629ea061c9830021026e7c384931f21008604d806d2a02008204dc0cf018605740e2809b096204840a8825481a70ee4506409b80ba05f435f81c502ba033c08280c31a4204dc132822f059e0b54116809b10ca215c12980a5099e034c39a417d82ba030c067805d04e6099436e829f1d0a16cc3c4817c838b030c09b82d3020a0dfc0e2878913f50576082815c81870414061815d86fe07143c484188187041414b80c302ba16cc3bf817d89ba00820aec105052e030c110817d099e0574812417d826e090c14b8105018629ac245834f151a47a40be90250f62114c142810d06410a1644a87eb0e7a132a0bec105052e05f41b3884282fb04dc14b91e914d60ed40be918310d606bc92840c394d619e43f9845909ea1d343c480c28487033c090906104a907163fd830d0b5e13720bec67904422c1c947815d88a61002069c48f107e0712067c1370e4a0f6c1d184430152033c3238a8d0fa20b6c42d86b505ae090c22187cf07820a14447905b1806426c3ba40cf8a0a0f6c22183a30e4a10e43e7843b019e2a343e840cf8eea1c7c08288870cce19e4225803b02ba0d6c069854f099e033c0be8a87109a216c35a957088770f6c1d1909b026d10e61ed88830745034e08288870eea047c054803b1ff6238c41d81e301a50f6e09b91e9026e0a5c35f8a0505aa094ca2082d10f8a216c169843b123e07c40e88ae7143a2b1214bc10506fd074e34984b510bd06360108b2d12aa414a082c52707b60414029904e820b14140e8867708d6427c1ed85410a4e114c14b846712be10e48398a87147e469c2d3844f0f922b640b0810520da074c0c6849711fd074e2d38541210649440e9895b0ef62072297c37b24a111ae293846707b619dc23589450191149e23383db052e19dc81286d708c211ac29389450745149e008895f0fe623fc24a83f88a2b20340104505a3d204da233c3db052e19dc09b82d301f64c44230801108ce09542828a1d03bd119e09b82d3052e05421edc2970cee04dc1ed905308da119c07d82cf00ba145411645058a6e1414349451590d6210a282c4b50a6e217a274c08100b9119e00888ff01920e8c24a8af70d5e0fe214fc467053e22f221cc8b310360a7c45a43db852e0f6c2828677087213a42278297026e054425682d30192409c583880d05ba2f9a282c6770872118c4a244b5825a048439744ad8bb617542f188c288730a5c33b8137150e409484f931122f6114c35e88ff233610e44358450887323fc8138438852f13ac293902508a601b42274137826e0a5c02784eb08f603c223ec4b500210a5e09b84ad026e11f41bf866d10d6409407d84ed052e13de813801088fb11f41bf44dda0122304812447b985a03ca14bc7c702f626d423d848f052e20f2120d307048112b6036802088fb28ec09b447b90d2123c24244598e761aba229c6010f960082124c6790d7e0a4c4698015260e0922227c623004104de0ac813704a910ae44f81de828b08b402e413f9276179209bc13f026e1d3c09c8638826f051409b872e827f14f4349813f0e4910561c1864287b71bbc12a43d58cea0a321cfc77b0f1620721b4c2e911d10af65f3880c829f053c15e42f1882a0b9415ec66b04a906d634282672401065e3368832828f4bec3c4823a81b706841bd409f937e0dea04dc43b0d0209942584099966609649a8406d8f120264036839e813301b416289c10f120dfc293906b09d629dc2d393810b161f0c53c406d857a01b497d809b013226e404f806500ce017419484ad0a9a31fc3a44099813601b497d80db01ce13ac02e81d1060e1e241c983290d2a4adc17380992652494204cc1d100ba0e4c1ca83290d72) (ReplayFast.packedGroup 6 0x1efc34f835284df020c0c682298d3e01720c6ceff0552384a0bdc1d518b9054626181310192257c4fa408382a244f4041413185aa0b4c28640838262004404182550a6e14d45d440838106054609881d110d605ea0a4c2d302a1020e368822f026204a404184ad0f4206340a4862906950636041826f182204a436884ad0f46177c098801103a2240c299822906ee4b9c0c6426f810604a436884ad23cd08a606482d526d5021eab684c328b9020e1148087004204c40e881c310d6240cab684c30af616242c385850106142a043c131029a090c30a8087141108a62f081310452032416a936b048721ac4814229a5f617844af86a68387184c30a9307045104c609881c30486120435186ab0ece257c06482d507e9070e098886b285e47a40e481c30042025497380c905a2247c92841c390d6070c67c8228848704c44b2822f84420894064422983da10145a38521169507b655885211569070e1bb852116da0ffc55841bba13e094c65041a788fe403c46a8a86831f0b4c16a900e826304c48f4417d8a4a14c45c541318252409c09481d108a204c48a6900f0bc20b7c0ff88cf229a17842ef85d908fe18540a884110cdd04c60e8811108a104a609886790c0e04a430085cf150e0744228919b02f504c609881290c0204ec30387cb1392232c078834103a2477422841318252180409d86070b9e1f2c09881d108a205ec8cd914d150e24d40a58ca082630954078895d05a604c409e8db082f70044a0e8529171d058633c8a7e825304a406086010276181c3e5839d0ed6497c06641298c0e04a4300813b0c0a058400891910f963f8c1ce817b0aea1a1c11482bf25ce07b459b417b8682497435f8d990d4a3c1416782531eba01720b0c7cb02c105be343839c82c304a40b0860125f604ec35241618c0e03c4300813b0c0a05343e5906b09660afc33693110ae904ce05081368253180409d87cb1c3102667068d2302fa384a042cab9152e2ebc04c8129010a2e72094c1290b5e04cc0b7817b02c240320bdc6f708fe044417682e12462117a0b7d169025105862e7902682672ccc094cab902de2e74094932515de09f40b78b9d02524c9404c8133076618d2099c16f173a04a49ea85cf002209645d2859b0a7e4c94577816101322ecc307811126d60ecc28586e516ca11dc3b0819d145104a655c825502de2e740b08099176604a4099940f2aa62d945ba91f70c9d05be5d780990109058604c863e82bf2cb400840999572227c54b408582c22ae43ec8bb3013209545b2852502be2dd423281cd225e25fc480816f0bfe4f54042416f8dd644145c9901d0ae2093a0b0cab90fb2186c0af8161094e05ba0b0c09904aa0ebc042415f81320954042809904aa44dc0944099957202645b2952315de0ecc13e409982be29c42d880990342043463f4099a4fa2e4c2d88bb30ec21f6457781bb24524ccc8b6801101ee11dc04a809902a1057e5d98ab902be285c1e2415f8fb22dd423281cd225e16fc4bd8011166609645c989b71749051e30690790af10016145800482870a9c1548eca828316742189122824b04ec1b0841f0a95041608f8c5c81df16d400840ed898e0b2c76440af876a02e2011c27100b9001635c800505f6192409292b7015e055c002c0230d761ae44748147000a05a41778be6800b190432486550046012c47480af021a051c328847513be00143c492ff2a02464c928404b91d2012c0a380af136a1ae401081090222008c09286510caa19240e889cf12164b3c17c843d064a25942c084508097190432485770046185c09286bb0d7223a417d82fd191e10f444f813b119627044f080b503b6007c1304023815e074401186bd0d72194432a86490c8223a402e804b027603b4357932d01de277c23a89a108a2203496580011f2a09bc78240ef89fa26d44b2845081db04ec35c86510caa1924428880d01de11d2025c1d10d72012c07680ef936a273c48540ed815e008c35c865511d2268408481408097008c00280af0d72194432a86490c8223a4357886b0b5e146c4ef89a101c64b2c241933d01de1dfc4aa4023800a1aec35e86510caa1924474801f002e151c0b0863f004614ac4cb8337009641cc309880d187a29743fb835d10e1012e00f8649024a1ae496688e909da1aec011801f002e19544cb83f10c9219440b0814705de05a43788609164e02e2011c8e90c9219543288161015e074400b8023024a1ae40af85d309da012c0a1844909be0bf408880ed0bfa41ac378810481db18fc0764143802e007c0d3814282bf151c09286bb0d7a057c224861923e9057e47486490caa19440b080af024a1ae417e8111021a137c0af416188ea25941d6415f83a218fc412817b01db20342288fda809719540a382fd16c61122002c6550c9223a400280ed003e012c35d81630a56057c05781250d72050c22493fc828704341bd40ed8c92195432888e9000a05842a386bb0c2e056c1d684750d7a179400f804b02c614ac44f8609030a1564117806d18490016474804b015e1ae432a86490c8220c442380050c2e10f464780ed01ce13b406f857703b641ca076c6490caa194435c812511d2012c057883105f600140769025134201cc038861700961d94371818f076a48ea076c8e908ea25940a1400591d2012c35d86510caa192432080ed08ea)) (q (ReplayFast.packedGroup 6 0x75440a8099091a00442d9803f095d031e01783330602046c0d3408780be002c043886b058d021e043802f0322021c3d181290faa017c0058017147a23a435f866d213e17b40178255100e02c60ef853707b9021e02f800b002e28f4474893b060a19b4187802f02520f344698015018e1e8202fc017005e21ec09880f4807b28f42c2805f007a4f8c2858011010e0a6428f8802810f17742ed8cab195e123425f4017802e202c00b8057825218a200bc057002e00bc005813b010e232c59786b701e2139c0ae408780ae005c017800b0252021c3d180b101e2133c11786d109d6139c02c80c901fe24dc94c80d681ff26944f0868f0d1253cc62384e1099a32bc637862d1971032600b8057005e021c07880c90f4617742eb817a8163015c01786cb01e1021e02b8017005e2cbc50840578016005c47486bf010e427c3368056810f002c00b86d111d200bc12a866b016e0f3417682910161005e00b8087005e095400580b18aaa077a03ec02f18b9005e0588087002e00bc00581290f3a201c16386cb18ba088433c897500fa017c07f843f049103fe03e805f044219e44ba8617004226c42108749034216d42ca8481105e1972058c087004200bc12a800b24be4b644f94087805e03c40268017004200bc12a800b01fe2c1498387c301d628d427d80b1010e017c4ff8011120614dc40381de802f00bc00b82b3002e21ac0178255001604a409d82c702561f5405b86c6802f002c97d80170ca503fe01782b281eb00bc07840f38d7e02dc46682e904660a4a065cd61091a12546af409b9ec63d7c2478d62810712cc00880830196026c6b540cb891a12546b440838966020c00840598966004401080cb00b203cc2478d6d0546351a079c6911f11032e25980110042032c07984950c76026a079c6450041032e24684930001026604c8143141e37aa04cc897107a0a9443340839f22020c6b64095813226046924083891e3e22017c02f001604a4065808300862a3c07980df0d9602542dd86c707ee4bec07f80f50a8e075c4f6815b0c2624dc467890281eb072406f8a8f0196002c4e5898f00ba196c0458067060e004434f83b7086a21ac07a82ff1206442402c874e81ff04a401780cb010603cc04a80df0d8e4bec2dd84e7001603fc4e5865b0116019c0a48789221d052602e82431d6503fe983854703ae03fc1194095812a03ca098d2fb019103ce0178083008603cc44092fb001604a449889eb016a1f0c46586290275020e0178083026249740598a950b761afc005909f0e7619b40b4886b15f202e2098c02f0196020c05986c70b76008400581c901ca055c41882e90a8e075c119815b2912070c49b40cb845e274a041c083012b02540644083802e032c0418011005e002c079804d11961e240e88021001608a479040cb805e002c00a80df012a032c00b88ca812b4bec0174083805e002c04184eb009e11ea041c129005e002c259866d0106089405986bf0b76055c172810925f601745ec819709ce1a8c4e689a4810712cc0178a3b019206ea02cceff05463e42028c9b5121612341ca8aa51d9500be0178679001629fc0ac402f80160c1449d88e9005e21ac19e800b10d60144928405785e205a2028c1590bda4de404a8902805f002c09488d30f860c6c00bc86b0275002e0a4800b01921b449738017005e47a44af894510d6241ca868a85021a45140d7402fa3d201440a4800b01924b9c97d802e80a3005c0a4800b01924a3c4359183035e2a12017c0110106257c09840178292002c03c80c88017016403c812900b200bc51f873b0cf21e840a892e70292020c0c78055001600444688130801701640c7805100aa005c00a8679213e00bc094930720e64b9c02b912d0376481498781d10042002c0418303143a02e409d837703b602842f484230c3e24ac4a9823f0e2d06ee51f81290801063e5af805882a3013466a93071539016604181e9029201640c787c3147e1cec09481510376148c2ee85d7153a013c20084b283d3020c0a488fe831f052409480830e76063c3118150831f04ec2ba415183a2017400888d10d3e0a720a4c14905a60b44435812918ba186490381ff1116162467d4149829201740e882d1059e020c435818f109e054434f891f119e00420c7c86b0276052402e81d105a20b3c04183030d3a1c6c4a888850316247c928827904560ed4438418b86ca09943c48f3282a306340c5884e82934bec973814882630084098809905423582005c00b10d607a2098c2850f7d002e8f4805d00160544041814d009a04c4167818f04a6213a098d1e900ba07440a880830e7604c446880110d3e09c20f4d1e902a21cec09888d123d2074402e826f0606020c09d81510262004434f871b12ae24b4088800b0f620fe41a19055008e014433c8021213e2a1c35082a1296e1f247af8d631cee44647b4849109d207a41ba9237149909be0a8925f02a247a408882d5201e094c0e8805d00221a7c041818c84a71fcc129418d831a1efa005c26f02a2002c13e42859c260a847b1427d8022020c0e8805d0d3e1cec468827116be0fe2138d2fb053909be0a891e9026304440d3400b85a60b542878151262219dc32f8131032e4e7c92f81290c2a177c2ec8a9d05a2002c05e82d305aa0b3c041858f090e11fc3fc89a30022077c0b18dbb04de) (q (ReplayFast.packedGroup 6 0x17ec1028aeb13b206cc09d80b9193a05045bd80d517e644ba0dbc769035a110430c89d90762278c3ef88490f16258a0cdc21103a20814575810d1376050499483e1002e02144ec813b03360f2445389af175a25a464d831b193a23ec5cc86e5231e02420cdc20515d6043414c817181ce055200bc20515d606cc09d822b028203e4086932907c20ddc06a912f12fa214c0b8837500ba01dc0cd810d2642002c4ec81b306d606dc048808b0b3a0a6c1bd802d174207dc14480dd2896005c93a4375840a2bac0d980f9021a0dd40ab4377840a43e4575417182da05c48278ba086eb002c1088298810f002c205808480fb021c03e437382ba00421b7c67901f60caa1b3c5830b2207021b2c68906710d8614c811102a90d6e2058ab486a713ac474434d82c2258c008416b82d605621a1c96301390d0602181a51296025c06e432782c606fc1b788c4862b19b419c430d83320aca183c1c1005e0042151c091011624ba0fdc4c3054505060a08b710f4e07ea137c27f0236070400880490e0d050618a85af02822dbc2fe862482830c1c43585af064e02440458141010a227c5bb842b138a0c34086913d06f62dac2c8873903822db434e826e861b07ec1868aa8828321ac1a080850be60d0c0fd845507622d5c0cd814102e22aa2193c327227a2daa193c86b0856021444f82af0856227c1938b76869701240e143418856227c5bb81fb06822cfa1a1c077062a0c1a1a0c085055e129c4b54325821a4ca218dc10d0596111c890431583f6084455441fb86362dc40fd889f16ed07ee18d8b7108560c6c5b8831514c60c6c5b885b112122dac0fd8325010a1ff4193c7930aa62aa2190c067023d07ee531831b16e20c9404281fb06422db4811927d16d50c86531831b16e20c9404287fd0b6207ec484827f27aa2dac2e685cf064214243728327299a25fc4a9871706670c2c02e432794c60c6c5b885b10c261d743b08595034a2d5a192c31b10d62dc2190ca6306362dc40fd853108550c6e5318aa9042a07ea18bc9630b2a047c0d7431584b22dba183caa903f6298c183830d840a2b82183c2cd053204340ab40bf851202fa182c0e702b107ee0fd8b71060a13cc570430583f64b02166c1ff0041086e0d082ca83f74f54300808525421fec2f385d3113e0ecc5bb8b5703f62b845e782cc83cf245c0f3821a860304041bd42f18d3e10aa177c2990212053a174c47715b609fa166c3b5167d07ee0d0810d03f50b2e223810d04010b1e13f81c0856705740e042ab84fe143a153c11b16490a964b18096854709fc285411f823e0c5a075c11f01d5025e08f8096853f047c1b94255823e47a20acc15904a905560aa825482af055c12a409181220952045c08b04a90a761e1825481cf039c12a4299a8520952072c0e504a905360a682548223044412a410d821a0952083c10704a904260848254821f043c12a41018202095206ec0dd04a9038e071825481bf037c12a408981120952047c08f04a9040e08182548297052c12a42978bee45920c5c18b1d190a4e3d88720852302f426241c5844a0712145c6110e9d0a160058a1484fb152442a40cd819a0e7213cc00b0dfd09c616782f084af002c12b426f8ffa0aaa129c7b10599093e36d832a83d7002c0f540fb801603ea126c00b1141092600584f4848f002c583424380161b82119c00b0dad08be005824c8457002c52d41ff80160c920fac00b204907a6005894683c3002c57b41df80162a2a0edc00b0da50756245846c8393122c23941c3891611ba008c4b70021070625780108377118400841b988c60042048c091002106be2518010834f128400841998d5600420cbc4a5002106463568010831f12ac008417b89520042045c08b0021023604680108127024c00841798b4e00420b0c48300210576240801082b716cc0084153851e19720a8c76d03810526005861c8287002c3b1413f801611d209ac3ef10ea09cc18a4131866e209a095ca69040a2b9a094c0a10dda0fec25c40ff876a21ba07ac517097a17e43c9824f0ebe0784aab40f1817a04da06bc40907a1033e4358084819304d43e740c78816008205dc00b017502f600583a48177033c01040b196c20f8427c4087810e347c0938d2c810f04b409c8daa80fb395470481211b11017e02a867f22f6353420a908080af054c12a402f809200bc86e867b209e4292017c01713e206fc2b24017802e012400586d313e254cc6a685a7005e015c312874880af21ac580808b10321d6438693070b4e150400589a1131a05e43e18199285223a2017d5330946012400586d31a9a27c43a5828f0b4e15040058ad9076e1dcc017855f00ae18cc40e9250805f0a3c005802f076d015e00586cd0c26188c3e184d4805f1dcc0fa90e70c66252a00bc0490cfe35348bd8415048d002e00b800b00be015c09d802f02c22722017c07d005e1afc14980bb002a02f4005805f02521f0c5af8305027d015e03e802f00be005c00581290c26015c3e188d302c20c1203ec05f001623a433c8a7f002d00be00b8161005d00fe0dc8557054e0a646f0402f810e002c02f830f005e0954474890d0d7e17b401f842900fa427c33b8675013234dc246801112ee05f40ef407d80be002c187803f085217b401780b104a900fe02f800b0bda01f40638087121a0c1449d87a311d2) (ReplayFast.packedGroup 6 0x4c44b09559005a0794a80808b002e017417885cf0232173407f80b10c261884078896303561de474d40ff80b6010c0468085002e4a849ea80890ba2174c0368087080603740a089610d91016e05881f5011a0214058801705320d840aa830f02b20424081805b03e613dc048829d202a00b402e87fb01fe0744078810f080605041438130821f021405f83e70a2e1cbc12781dd02620e1c0a040ff810a0014474828705ca050420195030651016e14c815900ee0554081810901ee0c3c1b080b1002e096405f861301fe043c2e685d3022616c4047802d00ba067c19a818100b64ebc1b689948227005c12c8113186a16f2089c113040a299c0f38a6882272b9c24c8ae4821f209400b40ff8696070c071815881e302fc09540df853204340aa40bf802e033c05f87b10162032400b85af053204341c6815518fe037407189be81ab18942e7810f0a16164463f40c9816207d205fc0b1076a084453383b114c207440508211002e29cc4358085114e408c0a0955114d102ee0a0822b010902c689e80168143227c00b408d90d6005a03ac6df0342044c14d802d07d20b5c046816100e9017e1438140804f046c0fd401989ca050200bc017076602c407f80270032021402f813b115a05d420489bd0f021f92013c0a10032021400b813b01fe22b405f80270412081c129829d0176035205fc019010a03fc456840900be1ccc147816d0716005c09d833d109605044998c9d04360ae418f80450191009e0508019010a005c5758027042a0a7405dc0c7017502b62a385d90bba02fc01640a180be166c00c8085002e04ec05080f7015a044406f8b99076a21c441687b5120a170c0e888fb2249037e05080ad0222043400c8085002e017c2fa813b04122b9c93789270d5220b409b40ad80be166c00c8085002e04ec10a820715d60cf40a09141026d028600b80df03a2028407880ad0032021400b813b023a2e6426186c104a604da08ec0a115d6081c02f859b0032021409d812906060a64063805d00ee0472094c0a115d6081c07880ad0032021409480c701ce053a094c4790a3a017c2cd8019010a01dc02e869f093a239c354882d115a03fe1da801681430064042801700be028410480ff15e208d409b40ff842a082407880ad03a2005c00c80850312028402f85f502764014492892711f6204c07f94d702e103fe2e18795028210f45f48987288e2b9a078c4cf0266133c00c801701e22eb41da80d481e3005c02f859b0032021409d91c3026d037e0d0833d0402050422380fe8033005c00c80f10252037c5754129825203c405e8b8f00322eb400b813b040e07440cb83b302922d8408892291731065e09480f1017a2e3c0e8852900be04ec03b802f00ba1a7c2a8871d0e5205b40f281e304fa01b44eb4149825203c405e8b8f03a214a40058207053207bc02f845700322eb400b85f502760ecc0a78b61075203043b093a9230e04de1da88ac825303c405e8b8f00322eb4005801700be17d409d812915d6081c14c829d076607445b083a90ec204dc5cc84510a061b0c25e933311e2050407b8287029e0b244d941378222055a094c0170032037a07fc3b5025102ee14c80ba81e3028407840bb853a0c1200cc79d0c2e005c02f85b7017a43e48c187c1100a2cc4ab38765076a0ecc09b8b8f0dea1be400c862b07be0f1c5cc878f04f205d42e684070e0a065ca5a40b98342451200bc0170859017e00b842d01762e8402f882900be0ed40378b4b0c2e16ac2a0808508120354825876508d203fca288183076602e487b843d15d6268c03589630346008414382f7040e0a6205ccb61169601bc042846901fe514420485fb13b204ec0a08933039a1e5418f8f4917ce109c22383cb15d622fc103896926c20a6405c40ff8bf6276409d8729068a1d044e18141134e2f9c0e6882116c10356042937f03ea2e3c3b283b300de03540a0843d050e275206acb6116961024037813b0772073418f8795135e0d1c4b48823117e150c1f68b99084e46b202fc3b501be2bac0e885ab0a82276409d8b4b056e095c12983fb010a05043d183b3040e0a6406a92750cfa413c0a18053005e017c0a480dd0f120dc402e82c317aa068a06fc33d01fd02ee05080bb0b56303a05dc0a1041204dc57480bd0176050405081370c0608244d58215010a100c0c480b900420224105819b0206037c0aa419b82760f341b8806d21a607ac46540b9a09604ec07381490112066c1b890d30f0202e20cdc0e7020605520a4cb2705de053c081802c8177150405081370c06412c10489ab042a02f40428189029210f449f819b01762c9c07382ef0059066e3018541087a24fc3d4876f0c2e412c044899713460dc4871819f0ac61d9498d86e2831304ec181829900ba074404380210f7a0a720a4c603209604ec06a8087004202241058997031201b448a81488313180c14288e881ab02f4825813b050e039c406853b031202e63b887e503c6106200bc21304220814575810d002e02140cd80c7053206dc1f089d9036602e40a7814101c6039c64e83c901aa229c0e841b7840a2bac0d980f90649066e00b8085040a2bac0d9819b06b607dc5b0844109ca334c8fe85dd062a06da0fbc017010a066c1ad81b303ee0c56022804301f2024402e81d10d3e135c0f0831483ef005c042819b06b6)))) (q (q (ReplayFast.packedGroup 6 0xa64181802f00ce4e349bf826113de0812032c677214a150448788f9132e1eb2018c2cf05ae0b64111829900fa00040298035028223e456c8345030100a600e81d10532004c027804900520b640188065000200d402e807b00fe06e4155889f10d6065c9c68af880cb14dc0dc82ab02f900c600e8299006200a2029c00101ea074a018c04f059e012416c82d700fa004c0e8805d006200040e9807b00fe00d401982ab077a050402992cf07664f240cb405382b60dcc56582608053012400e81d1053200ac014813b00ba014c018c5370a6214e40dc8b8e805321ac024801d03a20a6402e8029037214dc68640298056007414c802900ba01240e881e70062014e0c580008063074429b817d034e4e4c2844029803a074414c802b00ba012442785370a6214e40dc817d04fe00440f98b8e803b00ac02e801d005201241088922805300740fb802f0052184c30b813b101a0662014c01d0cee00ac0028053005208e407e8470805300ac00281f7005e019433b803112c600a2032c677138e03f41c640298052017400e802b00a60ca40fb802f0cee00c40c1859502ba018404e8353076a10ca014c02b003a014c0fb8677006200142c8859300ca06f434d8343012e0404014807102a6087c474815105fd00a60de8065076e478c0d8802902ce22941c44101821a369c080405383ee00bc33b80310056001411189c70436014c325825d02ca0d4c36c4165806206a403393af0056001411189c7005e0a2414382bb147220740cf816524a2227c326821280a719dc01881f70056001411189c70436019c32e82610a8a165402982091295086e2c885850d32060a0fbc677003a017401580050476248c111802520d629dc34c800f0cba20d41d8839b0a02129a0d4c02b0a8e150451c81f6805f02f4017419990a207420c1c595062e06bc98d8061022250fa0a9c02b003a01744918c810cee13ac83582bb00c20be40bc81af043d01c632e8153061e369c1d785b880a719dc852806102f200ac00282230cba151400e858d0b22164c0388ed700220eac1a081a911d21bcc226401d803a04ec015805d0cee014c0cc81830a0e19dc00e8053033200ac00280fd138e0d4c14480310276063c939854104361974063834312c60cfc34540c783a21e24063421b8c960ce20c1c02b000a03f41a9828900621a3c17182e50cba086c033818f24e600b404e81830e822faa10dc14f01ce0a6c082419980a619dc00e813b0056001485280610a82066410d8223138e07443c485a3018e0d5210dd261003a04ec02e802b0a0d014e00e813b00ba00ac02482110a0d007633b802b000a21ac10d8053003a06e436c401d842a007210dc677042a096485242158b5e1e248044213805e0a32108c04f00920092105c61302090826144835283db248c11683fd05aa0ef40f64207932e090a102c08503f30494098949d022507de83588e883db15cc69c826d1d8107561da8188839b3ad47188dd70cd2070a012c27111d1007633b81cd209e075200ac025002a007407c80db020907ae10680fe82c3058407f41e7913e0aba0e6c061009e0a320abc113024a105c09840d781ae0e4c387870910b1031e6858cc10e12344a015d081076a00ac33f805500c20884063815701f20404928415781f20a62083c8270281040606f810d01ba4c840ab808b0059031e015917b0bfa1052015c0550cfe00ac06381cc80570b041da925103ce039c02a867f044207ac0aa8101137e00ac98380e700aa19fc018810704420c0459d410792c6041c0a741eb8d9e271a0f3c3b501f1079624d856d093d07360e683dc83c74dcc41741cd839a07220eec063013907369b993a317d504fe29c8525173102ce05980ea81970a3c09f409b8a26032c04d41cb80ce025a00bc01725b5070e00b92dc836f005c0f641b3802e15ba0d5c01703f1068e00b832c8337005c4fc4197802e09120c4c0171545060600b823e82eb005c95e4171802e4ad20b6c01723c9058600b91b08293005c2094137802e2672099c0170819034600b80d08007005c0014131802e2ac2095c017156904a600b8aa6824b005c557411d802e2aca08dc017148d044e00b8aba821f005c4cf4109802e266a07fc01714f503d61de803281e33dbc1dd8f8081af0e4c3df870310b903563ad83f90e0223fa064c227044a26240a0839101920ef41dd8f4a8193089c112898902821fc41c840c783e616940e440bf8f121e34804812481631a7c29b8fea8143056c0e0408d802e2a8ca54827a810f03bc07c405b91c21e1c751835d1e11005e058801704b2016c00b81d1010e1ec404680c716922d1429f80bf094e02845a880f5168e16bc0648a5f09e2016c00b861b01aa081414940c980b62d443c98b49002e186c89b82930aa6005c2d7805b01920a1c309827f01ae2cf40d284350ed255ec2ca85dd07e1035e13f801703961e4c3b0819d085e309c41240bf80b61ec404680be818f021c3d8808d00b6035c00b40bf87a2005a046c657002d016e05f805b011a117202dc20700b50236108805a810f0234042405b8162005c046808500b6021c063829901ba038c0ab810901e2100c0a082870b5e18941c68131005903c60788016810f016c00b808701e301b4a804087802e2094043808d010a100c0a0828700b6037407f8043002e09642e885d3104e) (q (ReplayFast.packedGroup 6 0xee40e740ed87720862073c52b028103964ee814081bf0ee427f40db8772080a06ad551028103361798140818f276c0a040af93aa0502056c3b9094d02ae0bf8140813b554c0a0409ba8d2050204cc9b10281025e1dc94b4812b265c0a0409191f20502047c7a3028102260eb814080ff0fc40a0407d887a050203ac435028101c619b814080d70ee42244059820a007202bc9e7088e032202ad13d0275011e19e8104804b00940b4402187320eda00ec04700aa002c04280570606074402e801d029a44f4010813b06b61ef42758512803b0154023806b00ae01740e88055008e07a402c814b25ce44f4038801d01160d9c14e852e80e304ec181800b010a1a7c3de818d07f2147416a943f1731016660881d10042144c34f809505420aa404d82d305aa0b441b7943f1e0e2f9c0c0405780aa015c0ff822f00b213b441280ae80b30154023803f00b201ae33b824700d500fe2f6836f007d016602a81d100b20a4412685ff00e10166608805500ae08bc0238059121a23a404c848d003a022c079815480af074402a804701ae07a4123824d0cee015c03a890d03b20264387863902ea10da03ac04703a213b4412813b00da01ca02bc04701ae01544da85ed05da0bac072841d01fe217c0f8880080ab011c26780e7053202f40e8805501ae015c015832b227a04ec039880d0df606dc43087bf090a1cbc33180a9045205c2039c29506ae1c3c1ce40578532015c06b4055817a0214073829900e60054608805506561f7403a89dd07e21c9c1f984350c7e0c7403cc0ff0226106c094407580e6005402a80e7182202f414c830f0daa1b3c253913d00f20cbc2238a8480ab01cc89e80e70532005460880bd008e04ec0cc8055057901ce05e81d10532039c023807311d20a1c17582e7094e0ec402e80ed1d6605b444f86fb036d01ce89e80bd005601d4253823d01ce304414c830f0daa1b3c4e3807300f308f414c80e7061e1b5436789c7017a011c4069573076a056c0ac81dd02a901d6073832b00561f74608829907e20bd40aa407383c622a202bc1d902a901561b4815480970b840fd40478096039c14c804711d20a24187866d0d9e271c89e813b00ba015402b85b700e600943c4863680e70a74044833906ca00b434680c70a8e247202bc0550096039c14c804711d20a2489e830f0cda056492889bf00ae043417583650545015e02580e70532011c4748289061e015489e9251137e18640ac866d0d9e271c00a8cf7009a1e3402b84891039015602e8047227a012c07380bd00aa037c9284055853223a4143808f004a0ed42538192808f012c14c80e700aa011c0ac40558096039c195913d00561f7403982990cda01540ad85b706ca0564965809c80e7040ca25405581ce0c3c33686cf138e0cac29d93070056013402b802d076a2ce4928404d8b9a1764277404b8cda078419c83dd03be19b402581e1067208dc07d804d0f1204ec0e881b70ae9013609d866d01f607a40e881df017a4b9c03c82bf059a09a4038880d0199012e3368233017a012c51e82cd0442077c33686510d7e01cc2ff8075009a015414840758cda2512039c1d1027601c40b7880d0ef2402a038c12b0a6608dc0db404b8cda08cc07d804a80d7074433b895f01f60352032c2751f31015e4b1806b00ad00c60ad830c80533f947c5870f1fc1007604881b90a25005600e829900520054018803300ca0f740e8802b0a6e09640e4867100ba213c031811e80cb00cc0148259280d00ce00e803105ba00a414c8105026e0a6a018c01d053200c40198104806b3c1479982671fd500ce018801d03a20a64038801d053200a401980350062005401580538c3204ec0e8805d01f204dc06d80750d3e02c477f878b00a500d630c8671031e49cc19c829f0a820684345403380e600c400a801d03a20a6401582c5006614dc292853905562c6c01a8065027236841328da280cb04ec3c48d30806b04ec093812d0f12349a019c015003a0ac4162803102760a640158001006a00cc032818b00f901ce0188015003a0a6401582c5056201cc000884f006a00cc032807d87ca02ac0548dac80e70744038c5370a4a14e41558b9880630074162801d00ba00c43098015053201c403f80731c5e0994133800100fa395a03fcdd504ca099c0008e1300fb0f640c7926124e61e0c869829e80e70074091829880e3007401882990056146471340659c5e04846ea405380a63404107405384ce31f41074031803a074414c8537055600c200ac01d05b2074414c80150a6e0aac0d940318a6e0f740be4015803a0b1400e82d900520a6433b801500c250fc1908070802b0074167867705ae0b641118029053200c403f90a50a82156c2ae807300ca050402981cb06e2189400a405380a601f2032c20700c901ce16782d705b20a64033807304b601f400880530282243c188407f8cee088c0dd80bd09c61b3c03f807d00a605041f5837902c6025c12f865d0e461eac0ca4097932e2b3203fc1bf039500c600e82d9055619dc1118029053200c4367807100ce05ec0d780ad00fe1864105407f8396019c111807f04c219740d293ca80ff019c1118007033e49f400a802c80e31b3c16782d705b2088c14c807d0002014c01a81410e220602018c01d05b20aac33b8029214a05e4018801d0cee0b64155822303a2) (ReplayFast.packedGroup 6 0x319c1338053190e045c00e40239a1e2fd4139805c8037054433a80bf013e006c006828f0f021ca432489e905320c0c042805d007a01642fb8113000e1e4c26487b912e2254c028805303f9006e00687830f0219d405f8198801b195c09d40038012008c02e800901720dbc0a882b100061a7478082e71d6500260a8836f0562000c766815105760ac40018ded02a20ac434e8009010600ec00a400982a20aec1b782b1001205b4031800d10d6006a006c36f02a20aec158800902da1ec401c866500060034052814906de0544158835d005e390473e80450de500be14581631cf900360a882b106de0aec004806302da199400181ab002e014c133834f06a20a7478c869d076e1da41cd83a702b6032c6518ca50b29002633281510562000c00480a5038606ac1a7805304ce0a741db874f06be0d4478e839b1ee100260a882b100061d3c001815105621afc0178f87007219940208e4306be0c4c00b88730146002400683d7018a3884099804502a20ac411281b51c56019c171802d1c7a058c1dd8e38808300e40a882bb06de0ac411280b71f260d7c189801710da002400690b70081018e3e4816c8083018c0628e7d008a00b40b18f6f0e3e0cc41b480f0800701d404380b30006054415886bf06de0aec020802f1f1e3e2c6f58ecb027a19940b081c305da38fa0b0c86706be1e047c6404182a20aec158808702d500ee1b7815105620b9c0b44003891a198c043807502a20ac415d80031be2054415d808706de0ac4331848d0006370c0208639016605d40b087b10f9237cc1af8148800704f4269803b000505d66fa8ed5007204f4269800388b6410c001416182a20aec158848d08aa1a74176817502fe045c94b889f02c105d605980871bea05d4722417f8df609fc08f880c82bb057413f929682fb09fc08f402f805e19dc04f417b81c20144372869d002a047a0bcc05300b905c633b9393017e07f2065ca4f02ba1d3439f80ca80e701cc0e8402980520742003c1d1000e07e20abc00702ae0742030c00700c1035e06b81d082df001c183416d800e0f52085c0070215059e003828c82cb001c22f4161836e07420afc00707190566003819a82ab001c4fb4153907207420a8c00703e9053e13b81d082971d7c0e8414186fa074209fc74703a104e64a081d0825f08c40e8412d85060742092c0072a05048e91a81d08243529c0e84119800e4e9a08bc007271903ee003937e81d7001c9c340e9800e4e02072cf1b03a1038664581d08193001c97f40c7800e48ba05fc00724ed02f680281d081771b9c0e840b98e06074205ac30b03a102ce38581d081631ba40e8409f800e1b62049c52903a1021e38781d080eb1c040e840658a5a074202cc53103a1015e38981d080ab1c5c0e840538d3e0742028c71b03a1013600391bc80971e6c3c980ba80930ecc08d403f80ea031a01ec007024900d60f5812a804f001cac2401d801e4adc23e4007a27a01640e88007007a02fc05e801d004e00d4015801503b200fc16a82db05be017489e880d1936026409f81ed0092014a01fc007007a00d400a802b03b20d4c0a782890092071201ac027017a001c89e880d1822111c15e86f919361d940268619003a03e42db81a10b2a00d401f92c3022e01a40a7403f800e007489e8027007a074405e880d193604fc07c8035061e06842db8c11088e0af43b280e5009a186405f8513069a024c02e830b1f020c8c4974035a27a02f40038c11007a009c4068447057a0b8402580b8804f015401e8007006a0cac0158c1101f60b0401f815f004d00fe05f800703a201cc0cc801d0a6e019470c81c705ea04b2013c0bf007a00d41608199044200ac36a89e7003a009c94b8087056500d601e80bf003a015401a81d119ee1b5402e80570162057c09f81811fd900d602a8007017e00740ec805103a20b6c02e80b1006a00fc0af813e80a30154003803d003a074461588e9025a04e402f4007a27a074405e801d013e02d44068007020a0ccc0288f810192089401e80b281931d3ca1b8098800f02f405a880d000e007437d813e816b027c01e805501920164059c0e90535027e0038051017a015400e809b013e04fc17a812e813f00f4003805901c203a4261813705ea046404f409b8fda2032003c4ed003a001c67b90590afe18940824007817e014401e81d101ae02f402a8199024e1b3c15d86d5003a44f4406813f0eca026c08280f916a6068422385b7065e25b417c82ad000d014601e82c48097174c090403f809608da01ec01d04aa074401f801d061202fc2758083008602cc01f801d061202fc2758083008613b40f0803d1402014449889eb136a242c4e780eb04fe4a5c3f380b481d702fc050403d807e007418480bf09d6020c02184e709da07a41248241007a1aec05ac0b501d500fe00e803f0a6e048c12688e905da07ec0d94123803a14dc11b81b2817f02fc00e821501f102fe0e8805d00aa007418580bf07661e240a08d0b1f2a34246cc81230622062a05fc1bf076a1e0c0ea94ab017d050600e85390a6e057c0954139817a015400e8f95052a14e429b815f01b504b615a801c824f184c30b880c8247007412a82c08243178416284ee823f07cc0e04047808e0502081c3b902c104063e0814081fb1c9c0a040fb84a2050201bc3b9006d03d61dc83ce81e7))) (q (ReplayFast.packedGroup 6 0x174029815b0172045c042801d0046046c10b812b113e0b1c003402380ea054414c8eb2801f000403a8005001203ec0428733001e19dc012802d0e320d8c1ac87cd0046205a016c34f003600b2012c00f0cee0214004800500360464012402d815a04742d48d551272024408383992729008e193939507360512007c00100ea003c04f86bf0d620024042872d069e1a0c05c8661000a008c1af836306b20dfc3e68327102d008e0a88ecd1df63afc38c8a7d0896087405680a902ed003e00086e5001d00060008677017e003a00fc0590079003e0a88014800300041818005001a021400d800f007a0164070895711da007c0c481d5005a008c08d80f900ba04742ce889f0b5e01ec029800705d2070200fc01b010a0544004800f000200f402c82b10e66047469b85a9005d003e00f80008007003c01e4001800a002408b8151001a021400d80010576059c32f8677004a062401c8003007a003c2fb8e130f7e015c77f8cff1fbe340c00b87b3007f254c26880a70b9100e601e8059005a0ed41d8805d01f2014c75985af003900b61da83b101f204a444f81130ec204ba012c73302a20aec0168003023a34dc2d4856701f206fc012402d805a0d7c01e8dcd1dfe134c77e402d91c20dfc4558327004f0d6440f4021800a0034010400191d20004013808500121ccc002801b007a047409585a900ca00b4017c56712720014004802f06fe1c641938359102d00be1a7800d015a0d7c0488f0501363c02016c677017e035c1af8f00804f021400487330036227c08e81571a6e013c0138170804301b403940018312001408b803d004202fc33b8001001f024c032815902fa04aa000c3b50762017408d8eb3256e003c061808100010086042803d0bee23a40608151001a006c0108059005a00bc47989b3097612f40fe8130805f00f402c894f00aa02d402e402d807a016401688f3129e05e402b402d807a016409c84db023a1154011d55f1a6e03e2010c15f001a021400d802102a200f42fb80230262024c47480e301ba044417e8427005a23c4479887f124e516c9368113113e04aa016c03d0126009c47480c102a204e44d9811d0976045428881850afe159a011c093097a463c4a489b28043021401e85f7000a045c0a880130262056425e8015136623c447d91ef01ee0ec40ad801d05f5004e0fe827f27260282002c151024a004c07480eb0009004e09286bd0d721954336811702a2021419c878913d2004c181802f0531004e08b81250d7e1ae432a866d0f1227a4358800902a20034042801b02ce19cc0158d55023a042408781130e621cac26c88d911b602c481980a90501002602e803d00420544006801b0012049435f86b90f12387c19d8ff51eda02a494f8891208a004c787867305823a9c7ce80b5292d004e01c80d100b23fba004c0850bee00840a8800d001202d4009889f02261e4c3dc896902960d8409840138012008400d812b00ca004c7f4830302be02d407d811702a202e4029826b0006056c47481650cf200ac35c89ef003a3ce2009c12b00ca00344068fee80130544006801b002600fc004880d1fe63e7479d82c104ce3c3a004c01b007e004c020802d0086008c07c8008808703ec0a883b3076a02b402f806f00fa02ba016c01b007e004c02081511f2e0b041588023005a0752011c00d010a494404c802301b6037c4b980650fc100fe44f801b0026010401f8043031216bc1d880850bee054400681370252044c3b0879302161ee4372818112d225cc00a887f222a34dc8be811d084e068c501826e8087184c006808500360d3c07a811b113e044c3c98173023a489c2fe808902a900fe00d8013008202142fb889f07660ed401f81d4808305443be878711320b041338756807f003404280ad022604a45e7809d01fd00b602d81bf081d004e07d8117001a021400d802d0076184c12585f702a2227c2d78013007e0164003811b02261e4c3dc896f12e222144a9814f04fe05ea01fc151003e3e743be8cbb1f2e3dc43bd80031dae3d1c1df803e803f054414c40138b46088c18e839b04c2004c00f9537015601e2016c0fb022e003400d803b01f200b201dc5b707660ed40ea82610026007c9c8834911ca23bc0468424805b045c0a88299001a006c7ce877d197a32ec928880d0ef61e2c76b80cd076202b2010c00d003603a40758021124e00b4018c03d00ba045c0a8800d010a00140958125013e048c032889b227e211433b8597023a046c6aa83b32abe0074161402d807a003400d802d01263fbc3c4801b02f23fa2016c02d01d6054415d80e9022e001404f8677000a07cc309851306ce047c063858504fe01a444f86fd01b24ebc17d402d81d603a40a8802c804303a40af80eb02a20aec060881311e60214018802301c6037401e85f7052e00ec3dc809308aa1e440108513005b0014092402181160a74016809501ce01fc0388020807717dc9e04031807a016414b40238f2a0c6401e401b801a006c1c183b10f021e0c3bb93070f0a008c018805d026a045c76b40318046006c3a887530e860e0c3c087830eee0ed49838785009a00ec0218343054a05340af819900621ae432e403b82da054414c816d060602143a883b5053e032405f809f0d7a00be0fe80068047006c3a9838307621e043c1878518ce008c026805d1a1e) (q (ReplayFast.packedGroup 5 0x44a4004807700ba014c0f28457023a20a41da8085015a04b2004c0ff025604ec106811b0b6e001c0898765026e00041da91830012025c37c8278801703fc095820d023616dc0828007022604dc14e8011032200042db83b52306264404b8f48800f00f430787d7000e002c3cd811b000a04ec09585eb00ca003c098800d04fe004c07f810301e60ecc094806b0ec244bc0ce8cf312f64f1c3f44013807a002c002812b001e04c4006827f0c2a01942f5813b000204dc003811b0fae06840098129006e1d849048599023a050c3714013800e046c0d0800b000a04ac0078131001a09fc0778615054e1774aa6400d807a002c002813b025617ac05e892510fe44bc0068128801f00f42f584bd01c9002e01e8003001e02743eb80ff010a002c02f8013023a17c4002813b0256011c032913f02a6166414c892502620ecc45b81110252068c3b0819d11121b9417d824b072d004e0018085001e1f5c067808f03b616ac005904f24ea19f40c3803300c205743c4816e801f001c08d400d800e0122004c03d0e521d2c4c2811c800f00044358035007a001409d812b00ca168491b892510fe012c003814b0261001e09d940f01aa44bc1f04005819e000e3d88001800219e405f815100560b0400280090036035c00381890702355408e8003001a003c2a78e9b01723a72007c02901723f7a006d44d1cf9001e0a8800100560dbc00480fb010a1ccc016400182a200043728015000e00043728005022e0544006805d0026007c00782bb0242049c3c5880d0ef6005c00e818907622a1401080db007a019475993f9191d00863cf86311dae0ca200ec013003e003c0068005000204844068017010a03b4010401780021b940a880fc801f007c0a888e900be001c002800901f6021400788e101da034c01388aa801f007c02e8005022e0624007832904760ec495b400f831202143ca801f00ba004c0048005000e0074007811702a2003400d87b701b600f43058065002e00c4492887f00464c1c00380010dca001408b800d18b63c2c3c5880d0ef60ec454284471dae043417f402384c606241d88a850252043489781cd0226168c165401799663e247678def00a200fc00b401f82a2003c14c401d8cd2199c77e4013800e0004002801b1a6e1b9401e811d113e060400980032755003e0038001000a002407d811702a20034042801b007a007c084810f00ba02d4028894d129e255c43f8813125a003c69b889f023a044c398872b0e6602ec0588141031218f41d888c7025244bc099400f80ba007c09580f9227e16dc01d811d0ace06fc4274007801e062400086e5000a05441da83b1002a) (ReplayFast.packedGroup 3 0x203fc0028002800300f4002812b0002001c0898019088a54940d6820100121b9407b91f1193604c2001c1ef071e00060008003000e43e40894009807a04ac032813b000e044c47e88fb1026249489f8123023a1684414811b010a0ed40568f9e800700140018129001204c413f803d025617ac09d80bd125244a423b800702260174029813f023a20a40004009807a04ac032813b08ee03fc0ce8007022600044149183023a1b9429f85991332051a001c005000e044c004800302020212004c03d01fe04ec0958065041a046c2f580070226002c05e859f1252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38163 : (runProg 6 (evenMask 217) (s38163,get4 s38163 0) p38163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h92 h96 h104 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3272,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z775 u80 80),(R (R Z4764 u78 78) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1528,Z6054,Z1528,Z1528⟩,⟨(R u109 Z2358 109),Z7004,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z161,Z3505,Z161,Z161⟩,⟨(R Z1065 u23 23),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1818 107),Z6384,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z7240,Z2575,Z2575⟩⟩,⟨⟨Z328,Z3684,Z328,Z328⟩,⟨(R u87 Z1200 87),(R Z5346 u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2020,(R Z6654 u104 104),Z2020,Z2020⟩,⟨Z2846,(R Z7476 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z488,Z3885,Z488,Z488⟩,⟨(R u92 Z1347 92),(R (R Z5755 u32 32) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2229 107),Z6853,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7661 u104 104),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4849 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6134,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨Z2473,Z7041,Z2473,Z2473⟩⟩,⟨⟨(R Z193 u84 84),Z3550,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1103,(R Z5116 u78 78),Z1103,Z1103⟩,⟨Z1866,Z6446,Z1866,Z1866⟩,⟨(R Z2650 u60 60),(R Z7282 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z354,Z3739,Z354,Z354⟩,⟨Z1257,(R (R Z5433 u32 32) u96 96),Z1257,Z1257⟩,⟨Z2057,Z6724,Z2057,Z2057⟩,⟨(R u113 Z2928 113),Z7517,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1391 92),(R (R Z5774 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2249 43),Z6886,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3139 109),(R Z7699 u104 104),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z930 u84 84),(R Z4885 u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u87 Z1615 87),Z6296,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2507 113),(R Z7112 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3591,Z247,Z247⟩,⟨(R u118 Z1134 118),(R (R Z5161 u78 78) u120 120),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1913,Z6492,Z1913,Z1913⟩,⟨(R u113 Z2718 113),Z7418,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3800,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1296,Z5603,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6785,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2975 124),(R Z7572 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z606,(R (R Z4474 u32 32) u96 96),Z606,Z606⟩,⟨Z1477,Z5818,Z1477,Z1477⟩,⟨(R u45 Z2307 45),Z6933,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3184 u54 54),(R Z7782 u104 104),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),(R (R Z4992 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1768,Z6342,Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z7193,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3639,Z283,Z283⟩,⟨(R u87 Z1184 87),(R (R Z5258 u32 32) u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1969 u54 54),(R Z6580 u104 104),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 Z2785 118),Z7443,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1326,(R (R Z5667 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2202,(R Z6812 u104 104),Z2202,Z2202⟩,⟨(R u43 Z3018 43),Z7617,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z679,(R (R (R Z4576 u32 32) u96 96) u120 120),Z679,Z679⟩,⟨Z1504,Z5994,Z1504,Z1504⟩,⟨(R u109 Z2326 109),(R Z6965 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3235,(R Z7820 u104 104),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3296 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z781 16),(R Z4784 u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1538,Z6068,Z1538,Z1538⟩,⟨(R Z2381 u78 78),(R Z7010 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z172,Z3517,Z172,Z172⟩,⟨(R u87 Z1071 87),(R (R Z5082 u78 78) u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1833,Z6402,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z7258,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3710,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1217,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1217,Z1217⟩,⟨(R Z2043 u104 104),(R Z6670 u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2850,Z7481,Z2850,Z2850⟩⟩,⟨⟨Z501,(R Z3986 u84 84),Z501,Z501⟩,⟨Z1358,(R (R Z5760 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u107 Z2234 107),(R Z6857 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7668,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R (R Z4862 u32 32) u96 96),Z883,Z883⟩,⟨Z1584,Z6174,Z1584,Z1584⟩,⟨(R (R Z2485 u80 80) u104 104),Z7081,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3559,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1112,Z1112⟩,⟨Z1878,Z6460,Z1878,Z1878⟩,⟨(R Z2654 u60 60),Z7398,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u16 Z358 16),Z3760,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1267,(R (R Z5464 u32 32) u96 96),Z1267,Z1267⟩,⟨Z2061,Z6736,Z2061,Z2061⟩,⟨Z2946,Z7536,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4213 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1400,(R (R (R Z5779 u32 32) u96 96) u120 120),Z1400,Z1400⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6892,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3147 109),Z7704,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R Z4914 u78 78),Z934,Z934⟩,⟨(R Z1621 u96 96),Z6304,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2511 113),Z7138,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,Z3601,Z261,Z261⟩,⟨(R u118 Z1140 118),(R Z5170 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u109 Z1930 109),Z6500,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),Z7426,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z382,Z3823,Z382,Z382⟩,⟨Z1304,(R (R Z5611 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2155,Z6792,Z2155,Z2155⟩,⟨(R u124 Z2983 124),Z7577,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z618,(R (R Z4554 u32 32) u96 96),Z618,Z618⟩,⟨Z1484,(R Z5843 u120 120),Z1484,Z1484⟩,⟨(R u45 Z2312 45),Z6939,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u118 Z3195 118),Z7788,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,(R (R Z5014 u32 32) u96 96),Z995,Z995⟩,⟨Z1774,Z6347,Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z7197,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3654,Z292,Z292⟩,⟨(R u87 Z1188 87),(R (R Z5271 u32 32) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u118 Z1986 118),Z6594,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2792,Z7456,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1333 u28 28),(R (R Z5708 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2206,Z6822,Z2206,Z2206⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7625,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z688,(R (R Z4588 u32 32) u96 96),Z688,Z688⟩,⟨Z1510,(R Z6006 u104 104),Z1510,Z1510⟩,⟨(R u45 Z2330 45),Z6973,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3241,(R Z7835 u104 104),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z788 16),(R (R Z4795 u84 84) u120 120),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1544,Z6090,Z1544,Z1544⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7021,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z180,Z3524,Z180,Z180⟩,⟨(R u87 Z1083 87),(R Z5090 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1852,Z6416,Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z7263,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3716,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1224 u23 23),(R (R (R Z5377 u32 32) u84 84) u96 96),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2048,Z6702,Z2048,Z2048⟩,⟨Z2860,Z7492,Z2860,Z2860⟩⟩,⟨⟨(R Z508 u78 78),Z4032,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1373,(R (R (R Z5764 u32 32) u96 96) u120 120),Z1373,Z1373⟩,⟨(R u107 Z2239 107),Z6867,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,(R Z7673 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z898,(R (R Z4867 u32 32) u96 96),Z898,Z898⟩,⟨(R (R Z1593 u23 23) u32 32),Z6190,(R (R Z1593 u23 23) u32 32),(R (R Z1593 u23 23) u32 32)⟩,⟨(R u49 Z2492 49),Z7090,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3564,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1125 118),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1885 u104 104),(R Z6472 u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2681,Z7403,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z362 16),Z3765,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1279,(R (R Z5468 u32 32) u96 96),Z1279,Z1279⟩,⟨Z2065,Z6747,Z2065,Z2065⟩,⟨Z2963,(R Z7552 u104 104),Z2963,Z2963⟩⟩,⟨⟨Z559,Z4236,Z559,Z559⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R (R Z5785 u32 32) u96 96) u120 120),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2275 107),Z6900,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3158,(R Z7721 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z957 u23 23),(R Z4920 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6316,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),Z7143,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z268,Z3608,Z268,Z268⟩,⟨(R u87 Z1176 87),(R Z5195 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1950,Z6522,Z1950,Z1950⟩,⟨(R u118 Z2777 118),Z7431,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3828,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1312,(R (R Z5616 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2176,Z6797,Z2176,Z2176⟩,⟨(R u124 Z2987 124),(R Z7599 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4564 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1494,Z5962,Z1494,Z1494⟩,⟨(R u109 Z2316 109),Z6945,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u118 Z3202 118),Z7796,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1002,(R (R Z5019 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1780,Z6356,Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z7215,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3671,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1192 87),(R (R Z5276 u32 32) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1996,Z6600,Z1996,Z1996⟩,⟨(R Z2809 u23 23),Z7461,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,⟨(R u92 Z1337 92),(R (R Z5712 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2216 43),Z6830,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3044 107),Z7641,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4735 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1516,Z6018,Z1516,Z1516⟩,⟨(R u45 Z2334 45),Z6979,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,Z7847,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4806,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1554,Z6110,Z1554,Z1554⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7026 u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z189,Z3533,Z189,Z189⟩,⟨Z1097,(R Z5095 u78 78),Z1097,Z1097⟩,⟨Z1859,(R Z6428 u104 104),Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z7271,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3733,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1230 87),(R Z5384 u84 84),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2053,Z6718,Z2053,Z2053⟩,⟨Z2865,(R Z7506 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u43 Z519 43),(R Z4148 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1387 92),(R (R Z5769 u32 32) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2243 43),(R Z6873 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),Z7681,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4876,Z907,Z907⟩,⟨Z1611,Z6222,Z1611,Z1611⟩,⟨(R u49 Z2499 49),Z7107,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3574,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1130 118),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1889 u104 104),Z6482,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7411,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z366,Z3774,Z366,Z366⟩,⟨Z1287,(R Z5484 u120 120),Z1287,Z1287⟩,⟨Z2069,Z6780,Z2069,Z2069⟩,⟨(R Z2970 u60 60),Z7564,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z593,(R (R Z4330 u32 32) u96 96),Z593,Z593⟩,⟨Z1466,(R Z5792 u120 120),Z1466,Z1466⟩,⟨(R u45 Z2298 45),Z6908,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3179 u54 54),Z7775,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z88,Z88⟩,⟨(R Z962 u23 23),(R Z4943 u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1743,(R Z6328 u104 104),Z1743,Z1743⟩,⟨(R u113 Z2519 113),(R Z7160 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z272,Z3632,Z272,Z272⟩,⟨(R u87 Z1180 87),Z5209,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1965,Z6570,Z1965,Z1965⟩,⟨(R (R u118 Z2781 118) u120 120),Z7436,(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3842,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1316,(R (R Z5663 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2194,Z6805,Z2194,Z2194⟩,⟨Z2991,Z7604,Z2991,Z2991⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4570 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1498,Z5976,Z1498,Z1498⟩,⟨(R u109 Z2322 109),Z6958,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3216,(R Z7806 u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z151,Z3498,Z151,Z151⟩,⟨(R Z1015 u28 28),(R Z5058 u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u43 Z1789 43),Z6370,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7226,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z321 u23 23),Z3677,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1196 87),(R Z5321 u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2012,Z6622,Z2012,Z2012⟩,⟨(R u87 Z2831 87),Z7467,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,⟨Z1343,Z5745,Z1343,Z1343⟩,⟨(R u43 Z2225 43),Z6848,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3083 124),Z7655,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z764,(R (R (R Z4758 u32 32) u78 78) u96 96),Z764,Z764⟩,⟨Z1524,Z6042,Z1524,Z1524⟩,⟨(R u45 Z2338 45),(R Z6986 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3278,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z776,(R Z4768 u84 84),Z776,Z776⟩,⟨Z1529,Z6056,Z1529,Z1529⟩,⟨(R u109 Z2360 109),Z7006,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z162,Z3506,Z162,Z162⟩,⟨Z1067,(R (R Z5079 u78 78) u84 84),Z1067,Z1067⟩,⟨(R u107 Z1819 107),Z6390,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z7242 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3694,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1201,(R (R (R Z5353 u32 32) u84 84) u96 96),Z1201,Z1201⟩,⟨Z2021,(R Z6655 u104 104),Z2021,Z2021⟩,⟨Z2847,(R Z7477 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z489,Z3976,Z489,Z489⟩,⟨(R u92 Z1348 92),(R (R Z5756 u32 32) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2230 107),Z6854,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7662,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4859 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6136,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R Z2482 u104 104),Z7044,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z194,Z3553,Z194,Z194⟩,⟨Z1106,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1106,Z1106⟩,⟨Z1867,Z6450,Z1867,Z1867⟩,⟨Z2651,Z7285,Z2651,Z2651⟩⟩,⟨⟨(R u16 Z355 16),Z3756,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1258,Z5443,Z1258,Z1258⟩,⟨Z2058,(R Z6725 u104 104),Z2058,Z2058⟩,⟨(R u113 Z2934 113),Z7532,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4172 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1392 92),(R (R (R Z5775 u32 32) u96 96) u120 120),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2251 43),Z6887,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3141 109),Z7700,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z931 u84 84),(R Z4894 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u87 Z1616 87),Z6298,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2508 113),Z7116,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z3595,Z255,Z255⟩,⟨(R u118 Z1136 118),(R Z5165 u78 78),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u109 Z1918 109),Z6497,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),Z7420,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3818,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1299,(R (R Z5608 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6786,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2976 124),Z7573,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4476 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1478,(R Z5819 u120 120),Z1478,Z1478⟩,⟨(R u45 Z2309 45),Z6934,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u118 Z3186 118),(R Z7784 u104 104),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R (R Z5002 u32 32) u96 96),Z990,Z990⟩,⟨Z1770,Z6344,Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z7194,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3641,Z285,Z285⟩,⟨(R u87 Z1185 87),(R (R Z5268 u32 32) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u118 Z1975 118),Z6582,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R (R u118 Z2786 118) u120 120),Z7453,(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R (R (R Z5668 u32 32) u96 96) u120 120),Z1327,Z1327⟩,⟨Z2203,Z6813,Z2203,Z2203⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7618 u104 104),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4582 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1506,Z5996,Z1506,Z1506⟩,⟨(R u109 Z2327 109),Z6966,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3236,(R Z7822 u104 104),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3302 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z782 16),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1539,Z6074,Z1539,Z1539⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7014,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z174,Z3519,Z174,Z174⟩,⟨(R u87 Z1072 87),(R (R (R Z5084 u78 78) u84 84) u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1837,Z6404,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z7259 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3712,Z333,Z333⟩,⟨Z1220,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1220,Z1220⟩,⟨(R Z2044 u104 104),(R Z6672 u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2857,Z7482,Z2857,Z2857⟩⟩,⟨⟨Z505,Z4008,Z505,Z505⟩,⟨Z1360,(R (R Z5761 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z6858,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7670,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,(R (R Z4863 u32 32) u96 96),Z894,Z894⟩,⟨Z1585,Z6178,Z1585,Z1585⟩,⟨(R (R Z2486 u80 80) u104 104),Z7083,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3560,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1117 u54 54),(R Z5142 u78 78),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1879,Z6466,Z1879,Z1879⟩,⟨(R u124 Z2662 124),Z7399,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z359,Z3761,Z359,Z359⟩,⟨Z1275,(R (R Z5465 u32 32) u96 96),Z1275,Z1275⟩,⟨Z2062,Z6739,Z2062,Z2062⟩,⟨Z2952,Z7537,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4214 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,(R (R Z5781 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u107 Z2272 107),Z6893,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),(R Z7706 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R Z4915 u78 78),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6306,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7139 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,Z3602,Z262,Z262⟩,⟨(R u118 Z1141 118),(R (R Z5174 u78 78) u120 120),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u109 Z1931 109),Z6502,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u118 Z2768 118),Z7427,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z385,Z3825,Z385,Z385⟩,⟨Z1305,(R (R Z5612 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2171,Z6793,Z2171,Z2171⟩,⟨(R u124 Z2984 124),Z7587,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4556 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1489,Z5856,Z1489,Z1489⟩,⟨(R u109 Z2313 109),(R Z6940 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u118 Z3198 118),Z7789,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z996,(R (R Z5015 u32 32) u96 96),Z996,Z996⟩,⟨Z1775,Z6348,Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z7200,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3656,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1189 87),(R (R Z5272 u32 32) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u118 Z1988 118),Z6596,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2795,Z7458,Z2795,Z2795⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨(R u92 Z1334 92),(R (R Z5709 u32 32) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2210 43),(R Z6823 u104 104),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3037 107),Z7626,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z689,Z4630,Z689,Z689⟩,⟨Z1513,(R Z6008 u104 104),Z1513,Z1513⟩,⟨(R u45 Z2331 45),Z6975,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,(R Z7836 u104 104),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z790 16),(R Z4797 u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1545 u32 32),Z6094,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7022 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z182,Z3525,Z182,Z182⟩,⟨Z1093,(R (R (R Z5092 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1853,Z6418,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z7264,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3719,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1225 u23 23) u32 32),(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2050,Z6708,Z2050,Z2050⟩,⟨(R Z2861 u54 54),Z7496,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z509,(R (R Z4082 u32 32) u96 96),Z509,Z509⟩,⟨Z1377,(R (R Z5766 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u107 Z2240 107),(R Z6869 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),(R Z7676 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z4868,Z904,Z904⟩,⟨(R (R Z1596 u23 23) u32 32),Z6198,(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,⟨(R u49 Z2493 49),Z7098,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3566,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1127,Z1127⟩,⟨(R Z1886 u104 104),Z6473,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u49 Z2692 49),(R Z7405 u104 104),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z363,Z3767,Z363,Z363⟩,⟨Z1281,(R (R (R Z5469 u32 32) u96 96) u120 120),Z1281,Z1281⟩,⟨Z2066,Z6755,Z2066,Z2066⟩,⟨Z2965,(R Z7556 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z565,(R (R (R Z4274 u32 32) u84 84) u96 96),Z565,Z565⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5788 u32 32) u96 96),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6902,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3165,(R Z7722 u104 104),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z958 u23 23),(R Z4921 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6318,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),Z7144,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z269,Z3609,Z269,Z269⟩,⟨(R u87 Z1177 87),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1956,Z6526,Z1956,Z1956⟩,⟨(R u118 Z2778 118),Z7432,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z402 u104 104),Z3829,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1313,Z5626,Z1313,Z1313⟩,⟨Z2177,Z6798,Z2177,Z2177⟩,⟨(R u124 Z2988 124),Z7600,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4566 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1495,Z5970,Z1495,Z1495⟩,⟨(R u109 Z2317 109),Z6950,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u118 Z3204 118),(R Z7797 u104 104),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R (R Z5020 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1781,Z6358,Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z7218,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3672,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1193 87),Z5297,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1997,(R Z6605 u104 104),Z1997,Z1997⟩,⟨(R Z2810 u23 23),(R Z7462 u104 104),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨Z1339,(R (R (R Z5713 u32 32) u96 96) u120 120),Z1339,Z1339⟩,⟨(R u43 Z2217 43),(R Z6833 u104 104),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),Z7642,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z750,(R (R Z4741 u32 32) u96 96),Z750,Z750⟩,⟨Z1517,Z6022,Z1517,Z1517⟩,⟨(R u45 Z2335 45),Z6980,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3260,Z7848,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4828 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1563,Z6114,Z1563,Z1563⟩,⟨Z2435,Z7030,Z2435,Z2435⟩⟩,⟨⟨(R Z190 u84 84),Z3545,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,(R Z5096 u78 78),Z1098,Z1098⟩,⟨Z1860,Z6430,Z1860,Z1860⟩,⟨Z2626,(R Z7278 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z346 87),Z3735,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R Z5398 u84 84),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2054,Z6719,Z2054,Z2054⟩,⟨(R Z2866 u54 54),Z7507,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1388 92),(R (R (R Z5770 u32 32) u96 96) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2244 43),Z6876,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),Z7686,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4878,Z908,Z908⟩,⟨(R u87 Z1612 87),Z6226,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2500 49),Z7109,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3575,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1890,Z6486,Z1890,Z1890⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7414,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u16 Z367 16),Z3794,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1290,(R Z5490 u120 120),Z1290,Z1290⟩,⟨Z2072,Z6781,Z2072,Z2072⟩,⟨Z2971,Z7566,Z2971,Z2971⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4332 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1467,Z5797,Z1467,Z1467⟩,⟨(R u45 Z2299 45),Z6910,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u54 54),(R Z7776 u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z979 87),(R Z4947 u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1754,Z6330,Z1754,Z1754⟩,⟨(R u113 Z2520 113),(R Z7162 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z273,Z3633,Z273,Z273⟩,⟨(R u87 Z1181 87),(R (R Z5212 u32 32) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1966 u54 54),Z6574,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R (R u118 Z2782 118) u120 120),(R Z7438 u104 104),(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨Z1317,(R (R Z5664 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2196,Z6806,Z2196,Z2196⟩,⟨Z2997,Z7611,Z2997,Z2997⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4571 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1499,Z5978,Z1499,Z1499⟩,⟨(R u109 Z2323 109),Z6959,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3220,(R Z7807 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z158,Z3500,Z158,Z158⟩,⟨Z1042,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1042,Z1042⟩,⟨(R u43 Z1792 43),Z6374,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),Z7229,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3680,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1197 87),(R Z5341 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2015,(R Z6630 u104 104),Z2015,Z2015⟩,⟨(R u87 Z2833 87),(R Z7468 u104 104),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z483,Z3882,Z483,Z483⟩,⟨(R u92 Z1344 92),Z5746,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2226 107),Z6849,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7657,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4760 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1525,Z6044,Z1525,Z1525⟩,⟨(R u45 Z2339 45),Z7001,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3291 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z778 16),Z4769,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1536,Z6058,Z1536,Z1536⟩,⟨(R u109 Z2361 109),Z7007,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z164,Z3510,Z164,Z164⟩,⟨(R Z1068 u23 23),(R (R Z5080 u78 78) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1827 107),Z6394,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),Z7246,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3707,Z330,Z330⟩,⟨Z1213,(R Z5356 u84 84),Z1213,Z1213⟩,⟨Z2038,(R Z6662 u104 104),Z2038,Z2038⟩,⟨Z2848,(R Z7478 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z495,(R Z3980 u78 78),Z495,Z495⟩,⟨Z1352,(R (R (R Z5757 u32 32) u96 96) u120 120),Z1352,Z1352⟩,⟨(R u107 Z2232 107),Z6855,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7666,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4860 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6138,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7073,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3555,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R Z5127 u78 78),Z1107,Z1107⟩,⟨Z1873,Z6452,Z1873,Z1873⟩,⟨(R Z2652 u60 60),Z7291,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z356,Z3758,Z356,Z356⟩,⟨Z1260,(R (R Z5444 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2059,Z6726,Z2059,Z2059⟩,⟨(R u113 Z2937 113),(R Z7533 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4174 u78 78) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1393 92),(R (R Z5777 u32 32) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2269 107),Z6888,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),Z7702,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z932 u84 84),(R Z4906 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1617,Z6300,Z1617,Z1617⟩,⟨(R u113 Z2509 113),Z7117,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3596,Z256,Z256⟩,⟨(R u118 Z1137 118),(R Z5166 u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u109 Z1924 109),Z6498,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),Z7422,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,Z3820,Z372,Z372⟩,⟨Z1301,(R (R Z5609 u32 32) u96 96),Z1301,Z1301⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6787 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2978,Z7575,Z2978,Z2978⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4514 u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1479,(R Z5828 u120 120),Z1479,Z1479⟩,⟨(R u45 Z2310 45),Z6937,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u118 Z3189 118),(R Z7785 u104 104),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,(R (R Z5012 u32 32) u96 96),Z992,Z992⟩,⟨Z1771,Z6345,Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z7195,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z3652,Z286,Z286⟩,⟨(R u87 Z1186 87),(R (R Z5269 u32 32) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1976,Z6590,Z1976,Z1976⟩,⟨Z2787,Z7454,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1328 u28 28),(R (R Z5670 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2204,Z6817,Z2204,Z2204⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7621 u104 104),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4584 u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1507,Z5998,Z1507,Z1507⟩,⟨(R u109 Z2328 109),Z6968,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z7824,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3314 u96 96) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z784 16),(R Z4792 u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1540 u32 32),(R Z6078 u104 104),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7016 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z176,Z3521,Z176,Z176⟩,⟨Z1076,(R (R Z5087 u78 78) u84 84),Z1076,Z1076⟩,⟨Z1849,Z6406,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z7260,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3713,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R (R Z5375 u32 32) u84 84) u96 96),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨(R Z2046 u104 104),Z6682,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2858,Z7487,Z2858,Z2858⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4010 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1371,(R (R Z5762 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u107 Z2237 107),Z6862,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7671,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,(R (R (R Z4864 u32 32) u96 96) u120 120),Z895,Z895⟩,⟨Z1588,Z6182,Z1588,Z1588⟩,⟨(R u49 Z2490 49),Z7086,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3561,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1121 u54 54),(R (R (R Z5148 u32 32) u78 78) u96 96),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1883,Z6468,Z1883,Z1883⟩,⟨(R u124 Z2668 124),Z7400,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z360,Z3762,Z360,Z360⟩,⟨Z1276,(R (R Z5466 u32 32) u96 96),Z1276,Z1276⟩,⟨Z2063,Z6740,Z2063,Z2063⟩,⟨Z2953,Z7538,Z2953,Z2953⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4215 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,(R (R Z5782 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R Z6895 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),Z7710,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z944,(R Z4916 u78 78),Z944,Z944⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6308,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2513 113),Z7140,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z264,Z3603,Z264,Z264⟩,⟨Z1142,(R Z5178 u78 78),Z1142,Z1142⟩,⟨Z1939,(R Z6510 u104 104),Z1939,Z1939⟩,⟨(R u118 Z2769 118),(R Z7428 u104 104),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z391,Z3826,Z391,Z391⟩,⟨Z1306,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1306,Z1306⟩,⟨Z2174,Z6794,Z2174,Z2174⟩,⟨(R u124 Z2985 124),Z7597,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4560 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1490,Z5895,Z1490,Z1490⟩,⟨(R u109 Z2314 109),Z6941,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u118 Z3199 118),Z7790,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,(R (R Z5016 u32 32) u96 96),Z999,Z999⟩,⟨Z1778,Z6350,Z1778,Z1778⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7201,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z295 u78 78),Z3658,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1190 87),(R (R (R Z5273 u32 32) u96 96) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u118 Z1989 118),Z6597,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2801,Z7459,Z2801,Z2801⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u92 Z1335 92),(R (R Z5710 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2212 43),Z6824,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z7632,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z696,Z4674,Z696,Z696⟩,⟨Z1514,Z6010,Z1514,Z1514⟩,⟨(R u45 Z2332 45),(R Z6976 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3246,(R Z7841 u104 104),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z792 16),(R Z4798 u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1550,Z6098,Z1550,Z1550⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7024 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z185,Z3528,Z185,Z185⟩,⟨Z1095,(R Z5093 u78 78),Z1095,Z1095⟩,⟨Z1856,Z6422,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z7266 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3721,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R (R Z5380 u32 32) u84 84) u96 96),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2051,Z6710,Z2051,Z2051⟩,⟨(R Z2863 u54 54),Z7503,(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4084 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1383 u28 28),(R (R Z5767 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),(R Z6871 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3115 45),(R Z7677 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,Z4871,Z905,Z905⟩,⟨(R u87 Z1609 87),Z6202,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2495 49),(R Z7101 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3569,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1128 118),(R (R (R Z5152 u32 32) u78 78) u96 96),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1887,Z6474,Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z7406,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3769,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1283,(R (R Z5471 u32 32) u96 96),Z1283,Z1283⟩,⟨Z2067,(R Z6758 u104 104),Z2067,Z2067⟩,⟨Z2966,Z7559,Z2966,Z2966⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4276 u32 32) u84 84) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5789,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2277 107),Z6903,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3171,Z7732,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3436,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z959 u23 23),(R (R Z4927 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1731,Z6322,Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R Z7146 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z3613,Z270,Z270⟩,⟨(R u87 Z1178 87),(R Z5201 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1961,Z6528,Z1961,Z1961⟩,⟨(R u118 Z2779 118),Z7433,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3830,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1314,Z5645,Z1314,Z1314⟩,⟨Z2178,(R Z6800 u104 104),Z2178,Z2178⟩,⟨Z2989,Z7602,Z2989,Z2989⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4568 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1496,Z5972,Z1496,Z1496⟩,⟨(R u109 Z2320 109),(R Z6953 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,Z7798,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z139,Z3495,Z139,Z139⟩,⟨Z1008,Z5023,Z1008,Z1008⟩,⟨Z1782,Z6366,Z1782,Z1782⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7221 u104 104),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z299 u78 78),Z3674,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1194 87),Z5302,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2000,(R Z6606 u104 104),Z2000,Z2000⟩,⟨(R u87 Z2828 87),Z7463,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨Z1341,(R (R Z5715 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u43 Z2222 43),Z6834,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3080 124),Z7653,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z761,(R Z4747 u120 120),Z761,Z761⟩,⟨Z1518,Z6026,Z1518,Z1518⟩,⟨(R u45 Z2336 45),Z6981,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3261,Z7852,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4831,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6118,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u16 Z2455 16),Z7035,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z191 u84 84),Z3546,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1100,(R (R Z5098 u78 78) u120 120),Z1100,Z1100⟩,⟨Z1862,Z6438,Z1862,Z1862⟩,⟨Z2628,(R Z7280 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z348,Z3737,Z348,Z348⟩,⟨Z1254,(R Z5402 u84 84),Z1254,Z1254⟩,⟨Z2055,Z6722,Z2055,Z2055⟩,⟨Z2893,Z7510,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1389 92),(R (R Z5772 u32 32) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2246 43),Z6877,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3134 109),Z7687,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z4879 u120 120),Z926,Z926⟩,⟨(R u87 Z1613 87),Z6232,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),Z7110,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3578,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1132,(R Z5157 u78 78),Z1132,Z1132⟩,⟨(R u45 Z1892 45),Z6488,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7415,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u16 Z368 16),Z3795,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1292,(R (R Z5588 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2102,Z6782,Z2102,Z2102⟩,⟨(R Z2972 u60 60),Z7569,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4430 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1468,(R Z5798 u120 120),Z1468,Z1468⟩,⟨(R u45 Z2300 45),(R Z6911 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3181,Z7777,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z980 87),(R (R Z4956 u32 32) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1755,Z6332,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z7190,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨(R u87 Z1182 87),(R (R Z5237 u32 32) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1967 u54 54),(R Z6577 u104 104),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R (R u118 Z2783 118) u120 120),Z7439,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R (R Z5665 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2199,Z6809,Z2199,Z2199⟩,⟨Z2999,(R Z7612 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z673 16),(R (R Z4572 u32 32) u96 96),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1500,Z5982,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6962,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3232,Z7817,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z159,Z3501,Z159,Z159⟩,⟨(R Z1063 u23 23),(R Z5066 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z1793 43),(R Z6378 u104 104),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),(R Z7232 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3682,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1198 87),(R (R (R Z5342 u32 32) u84 84) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2017,Z6634,Z2017,Z2017⟩,⟨(R Z2834 u120 120),Z7469,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z484,Z3883,Z484,Z484⟩,⟨(R u92 Z1345 92),(R (R Z5753 u32 32) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2227 107),(R Z6850 u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7658,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4761 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1526,Z6046,Z1526,Z1526⟩,⟨(R u109 Z2356 109),Z7002,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3293,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z779 16),(R (R Z4774 u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1537,Z6066,Z1537,Z1537⟩,⟨(R u109 Z2363 109),Z7008,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z165,Z3512,Z165,Z165⟩,⟨(R u87 Z1070 87),(R (R Z5081 u78 78) u84 84),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1828 107),Z6398,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),Z7247,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3708,Z331,Z331⟩,⟨Z1214,(R (R (R Z5363 u32 32) u84 84) u96 96),Z1214,Z1214⟩,⟨Z2041,(R Z6666 u104 104),Z2041,Z2041⟩,⟨Z2849,Z7480,Z2849,Z2849⟩⟩,⟨⟨Z500,Z3984,Z500,Z500⟩,⟨Z1353,(R (R Z5759 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2233 107),Z6856,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3095 124),(R Z7667 u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4861 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1572,Z6150,Z1572,Z1572⟩,⟨(R Z2484 u80 80),(R Z7076 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z199 1),Z3557,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1109,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1109,Z1109⟩,⟨Z1877,Z6458,Z1877,Z1877⟩,⟨(R Z2653 u60 60),Z7292,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z357,Z3759,Z357,Z357⟩,⟨Z1266,(R (R Z5454 u32 32) u96 96),Z1266,Z1266⟩,⟨Z2060,Z6730,Z2060,Z2060⟩,⟨Z2942,Z7534,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4176 u78 78) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1394 92),(R (R Z5778 u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2270 107),Z6889,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z7703,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4911 u32 32) u78 78) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u87 Z1618 87),Z6302,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),(R Z7122 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z257,Z3598,Z257,Z257⟩,⟨(R u118 Z1139 118),(R (R Z5168 u78 78) u120 120),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u109 Z1925 109),Z6499,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),Z7425,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z380,Z3821,Z380,Z380⟩,⟨Z1302,(R (R Z5610 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6788,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2979,Z7576,Z2979,Z2979⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4516 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1483,Z5838,Z1483,Z1483⟩,⟨(R u45 Z2311 45),Z6938,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u118 Z3193 118),(R Z7786 u104 104),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,(R (R Z5013 u32 32) u96 96),Z993,Z993⟩,⟨Z1772,Z6346,Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R Z7196 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,Z3653,Z289,Z289⟩,⟨(R u87 Z1187 87),(R (R Z5270 u32 32) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u118 Z1979 118),Z6592,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2789,(R Z7455 u104 104),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u28 28),(R (R Z5671 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2205,Z6820,Z2205,Z2205⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7622 u104 104),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4586 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1509,Z6002,Z1509,Z1509⟩,⟨Z2329,Z6970,Z2329,Z2329⟩,⟨Z3239,Z7831,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 Z786 16),(R Z4794 u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1541 u32 32),Z6082,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7017,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z178,Z3522,Z178,Z178⟩,⟨(R u87 Z1082 87),(R Z5089 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1850,Z6414,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7262,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3715,Z335,Z335⟩,⟨(R (R Z1223 u23 23) u32 32),(R (R (R Z5376 u32 32) u84 84) u96 96),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R Z2047 u104 104),Z6686,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2859,Z7488,Z2859,Z2859⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4012 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1372,(R (R Z5763 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u107 Z2238 107),(R Z6863 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3099 124),Z7672,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z35,Z35⟩,⟨Z896,(R (R Z4866 u32 32) u96 96),Z896,Z896⟩,⟨Z1591,Z6186,Z1591,Z1591⟩,⟨(R u49 Z2491 49),(R Z7089 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3563,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨(R Z1884 u104 104),(R Z6470 u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7402,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z361 16),Z3763,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1278,(R (R Z5467 u32 32) u96 96),Z1278,Z1278⟩,⟨Z2064,(R Z6742 u104 104),Z2064,Z2064⟩,⟨Z2956,Z7541,Z2956,Z2956⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4216 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1442 92),(R (R (R Z5784 u32 32) u96 96) u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6898,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3153,Z7711,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z945,(R (R Z4917 u78 78) u120 120),Z945,Z945⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6314,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),Z7142,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,Z3606,Z267,Z267⟩,⟨(R u87 Z1175 87),(R (R Z5183 u78 78) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1943,Z6514,Z1943,Z1943⟩,⟨(R u118 Z2770 118),Z7429,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z400 u80 80),Z3827,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1307,(R (R Z5615 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2175,Z6795,Z2175,Z2175⟩,⟨(R u124 Z2986 124),Z7598,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4562 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1493,Z5954,Z1493,Z1493⟩,⟨(R u109 Z2315 109),Z6943,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u118 Z3201 118),Z7795,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1001,(R (R (R Z5017 u32 32) u96 96) u120 120),Z1001,Z1001⟩,⟨Z1779,Z6354,Z1779,Z1779⟩,⟨(R u113 Z2550 113),Z7206,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3665,Z296,Z296⟩,⟨(R u87 Z1191 87),(R (R Z5275 u32 32) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1991 u104 104),Z6598,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2804,Z7460,Z2804,Z2804⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨(R u92 Z1336 92),(R (R Z5711 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2213 43),Z6828,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R Z7637 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z724,(R Z4694 u120 120),Z724,Z724⟩,⟨Z1515,Z6012,Z1515,Z1515⟩,⟨(R u45 Z2333 45),Z6977,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3252,(R Z7842 u104 104),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z795 16),(R (R Z4803 u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1552,Z6102,Z1552,Z1552⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7025 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3531,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1096,(R Z5094 u78 78),Z1096,Z1096⟩,⟨Z1858,(R Z6426 u104 104),Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z7270,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3722,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1227 u32 32),(R (R (R Z5381 u32 32) u84 84) u96 96),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2052,Z6713,Z2052,Z2052⟩,⟨(R Z2864 u54 54),Z7504,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4124 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1385 u28 28),(R (R Z5768 u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2242,(R Z6872 u104 104),Z2242,Z2242⟩,⟨(R u45 Z3117 45),Z7680,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,(R Z4872 u120 120),Z906,Z906⟩,⟨Z1610,Z6214,Z1610,Z1610⟩,⟨(R u49 Z2496 49),Z7102,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),Z1129,Z1129⟩,⟨(R Z1888 u104 104),Z6476,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u49 Z2700 49),Z7410,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z365,Z3773,Z365,Z365⟩,⟨Z1286,(R (R Z5472 u32 32) u96 96),Z1286,Z1286⟩,⟨Z2068,Z6779,Z2068,Z2068⟩,⟨(R Z2968 u60 60),Z7560,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4294 u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z5791,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6905,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3177,(R Z7770 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z87,Z3451,Z87,Z87⟩,⟨Z960,(R (R (R Z4942 u32 32) u84 84) u96 96),Z960,Z960⟩,⟨Z1742,(R Z6326 u104 104),Z1742,Z1742⟩,⟨(R u113 Z2518 113),(R Z7158 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z271,Z3620,Z271,Z271⟩,⟨(R u87 Z1179 87),(R Z5203 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1964 u54 54),Z6530,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 Z2780 118),Z7435,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3831,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1315,(R (R Z5653 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2180,Z6801,Z2180,Z2180⟩,⟨Z2990,Z7603,Z2990,Z2990⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4569 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1497,Z5974,Z1497,Z1497⟩,⟨(R u109 Z2321 109),Z6954,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R Z7803 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z141,Z141⟩,⟨(R Z1014 u28 28),(R Z5047 u120 120),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,Z6368,Z1784,Z1784⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7222,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z300,Z3675,Z300,Z300⟩,⟨(R u87 Z1195 87),(R (R (R Z5317 u32 32) u84 84) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2006,Z6610,Z2006,Z2006⟩,⟨(R u87 Z2829 87),Z7466,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,⟨Z1342,(R (R Z5716 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u43 Z2224 43),Z6838,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7654 u104 104),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z762,(R Z4753 u78 78),Z762,Z762⟩,⟨Z1519,Z6034,Z1519,Z1519⟩,⟨(R u45 Z2337 45),Z6983,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4839 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1567 u96 96),Z6126,(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨Z2456,Z7036,Z2456,Z2456⟩⟩,⟨⟨(R Z192 u84 84),Z3547,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1101,(R Z5101 u78 78),Z1101,Z1101⟩,⟨Z1863,Z6442,Z1863,Z1863⟩,⟨Z2647,(R Z7281 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z353,Z3738,Z353,Z353⟩,⟨Z1255,(R (R Z5404 u84 84) u120 120),Z1255,Z1255⟩,⟨Z2056,Z6723,Z2056,Z2056⟩,⟨(R u49 Z2902 49),Z7511,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4151 u32 32) u78 78) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1390 92),(R (R Z5773 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2247 43),Z6882,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3137 109),Z7697,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z4884,Z927,Z927⟩,⟨Z1614,Z6294,Z1614,Z1614⟩,⟨(R u113 Z2506 113),Z7111,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3589,Z244,Z244⟩,⟨Z1133,(R Z5159 u78 78),Z1133,Z1133⟩,⟨(R u45 Z1904 45),Z6490,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7417 u104 104),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z369,Z3799,Z369,Z369⟩,⟨Z1293,(R (R Z5598 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6784,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2973 124),Z7571,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4432 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1471,(R Z5807 u120 120),Z1471,Z1471⟩,⟨(R u45 Z2306 45),Z6916,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3182 u54 54),Z7781,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u87 Z981 87),(R (R Z4981 u32 32) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1756,Z6338,Z1756,Z1756⟩,⟨Z2522,Z7191,Z2522,Z2522⟩⟩,⟨⟨Z277,Z3637,Z277,Z277⟩,⟨(R u87 Z1183 87),(R (R Z5248 u32 32) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1968 u54 54),(R Z6578 u104 104),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R (R u118 Z2784 118) u120 120),Z7442,(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3849,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1325,(R (R Z5666 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2201,Z6811,Z2201,Z2201⟩,⟨(R u43 Z3011 43),Z7613,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z676,(R (R (R Z4574 u32 32) u96 96) u120 120),Z676,Z676⟩,⟨Z1501,Z5984,Z1501,Z1501⟩,⟨(R u109 Z2325 109),Z6963,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3234,(R Z7818 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z160,Z3503,Z160,Z160⟩,⟨(R Z1064 u23 23),(R (R Z5075 u78 78) u84 84),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1815 107),Z6382,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z7239,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3683,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1199 87),(R Z5343 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2018,(R Z6653 u104 104),Z2018,Z2018⟩,⟨Z2845,(R Z7474 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z485,Z3884,Z485,Z485⟩,⟨(R u92 Z1346 92),(R (R Z5754 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2228 107),Z6851,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3089 124),Z7659,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4763 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1527,Z6050,Z1527,Z1527⟩,⟨(R u109 Z2357 109),(R Z7003 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3267⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38163 ok38163)
