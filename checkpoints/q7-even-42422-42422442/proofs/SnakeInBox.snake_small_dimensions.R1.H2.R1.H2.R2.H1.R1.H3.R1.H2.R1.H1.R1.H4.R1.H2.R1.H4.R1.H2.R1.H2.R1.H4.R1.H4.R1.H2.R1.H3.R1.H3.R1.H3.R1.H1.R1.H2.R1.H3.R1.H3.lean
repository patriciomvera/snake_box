import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s13817 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1144009971320225838) (lf 1106053) (lf 1106053)) (lf 34638307647519) (lf 1957999) (lf 1134986279256293392)) (node (node (lf 6420178585566483398790) (lf 1153055654153191432) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12249124504285802504260) (lf 1693419988264484952) (lf 918833285130780696)) (node (node (lf 4362313745) (lf 1098982770468175920) (lf 4362313745) (lf 4362313745)) (lf 729171) (lf 3211601) (lf 864777994168942620)) (node (lf 131403384938639) (lf 106994141370981130044981282) (lf 138549404860440) (lf 1135019264605519900))) (node (node (node (lf 10000343173) (lf 864791190456238134) (lf 10000343173) (lf 10000343173)) (lf 17114325167) (lf 8855513644349823500462) (lf 94560953008152)) (node (node (lf 46731190542357) (lf 1153025968144105492) (lf 46731190542357) (lf 46731190542357)) (lf 131405666967695) (lf 1711436585663037532) (lf 1144014369366392856)) (node (node (lf 6641602578041397330052) (lf 1153051262549065832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630359) (lf 3162467) (lf 864785690750451740)) (node (lf 8929043885775664726162) (lf 7852564517) (lf 756694358199435294) (lf 1144046255204073500))) (node (node (node (lf 92918464454789) (lf 954875277631717452) (lf 92918464454789) (lf 92918464454789)) (lf 97926681079912863791333380) (lf 1153054011731837160) (lf 819741997224149016)) (node (node (lf 12282224791) (lf 855774093315014692) (lf 12282224791) (lf 12282224791)) (lf 62128917192781) (lf 141304359002353) (lf 954875276826345496)) (node (lf 57727112241161) (lf 761931) (lf 3506553) (lf 819754091852234780)) (node (lf 1499191) (lf 1908841) (lf 107215269396544) (lf 8855301933377975222302))) (node (node (node (lf 13758734481) (lf 140752455024682) (lf 13758734481) (lf 13758734481)) (lf 57729796874309) (lf 1135041812513849524) (lf 94564442800152)) (node (node (lf 999903581552459918) (lf 1153055656166457382) (lf 999903581552459918) (lf 999903581552459918)) (lf 1745107) (lf 3244337) (lf 1144030862041055256)) (node (lf 59926672416811) (lf 6241820701) (lf 107212047581200) (lf 1135007169977434140)) (node (lf 1466539) (lf 16040943787) (lf 927820693310210064) (lf 1144006672785342504)))) (node (node (node (node (lf 1597573) (lf 9371765743541136310324) (lf 1597573) (lf 1597573)) (lf 12953575599) (lf 69826438094895) (lf 6641584550441164013584)) (node (node (lf 5436219409) (lf 8707601874500905631764) (lf 5436219409) (lf 5436219409)) (lf 14027432133) (lf 17114833147) (lf 1080962874132037656)) (node (node (lf 6509764625) (lf 140753326932016) (lf 6509764625) (lf 6509764625)) (lf 974919) (lf 3490133) (lf 954849988058529820)) (node (lf 1071961176664227982) (lf 1876163) (lf 95668450738204) (lf 1135020364117164060))) (node (node (node (lf 1351813) (lf 1080963973644025910) (lf 1351813) (lf 1351813)) (lf 140200551833759) (lf 1974385) (lf 105557411463192)) (node (node (lf 117110136283269) (lf 1153055654958497812) (lf 117110136283269) (lf 117110136283269)) (lf 8781650092566125297806) (lf 16980484317) (lf 954868679756480536)) (node (lf 8412526040113556504708) (lf 6510288981) (lf 3375473) (lf 94564442800156)) (node (lf 64324987412501) (lf 15638241445) (lf 89620801650718) (lf 756691605259616286))) (node (node (node (lf 900812293645844612) (lf 1080980466318442580) (lf 900812293645844612) (lf 900812293645844612)) (lf 125908377247941) (lf 1153054011597586640) (lf 927828389891653656)) (node (node (lf 10330573011789929414664) (lf 8707664933691781955620) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 53331750363153) (lf 141304291885248) (lf 1135019264605519896)) (node (lf 57727649128457) (lf 104576584825608356753915930) (lf 3375485) (lf 954862082686615580)) (node (lf 12282388647) (lf 108807456308923179341512744) (lf 13087211616) (lf 8855355976573503766558))) (node (node (node (lf 112161729937540) (lf 140753864646772) (lf 112161729937540) (lf 112161729937540)) (lf 7969930299079227113608) (lf 8523817079) (lf 819750793317302296)) (node (node (lf 2080612369) (lf 140748897255466) (lf 2080612369) (lf 2080612369)) (lf 1744981) (lf 3424567) (lf 139646433230872)) (node (lf 1417387) (lf 14832804045) (lf 89620801110040) (lf 954868679756480540)) (node (lf 1126004372394033306) (lf 68727060930637) (lf 79172890460176) (lf 819749696624312364)))) (node (node (node (node (lf 1335435) (lf 918833286473154612) (lf 1335435) (lf 1335435)) (lf 140200686117047) (lf 132507192058063) (lf 864770299735310352)) (node (node (lf 3422724115) (lf 8707628896098669903892) (lf 3422724115) (lf 3422724115)) (lf 15906480325) (lf 2089211) (lf 864791188308672536)) (node (node (lf 417827) (lf 1153051258925187122) (lf 417827) (lf 417827)) (lf 1827033) (lf 3490135) (lf 1134993975837704220)) (node (lf 62126769446959) (lf 1892547) (lf 107215269134364) (lf 1135023662652096540))) (node (node (node (lf 13221798021) (lf 918839883542921280) (lf 13221798021) (lf 13221798021)) (lf 1581247) (lf 62129722499121) (lf 6442680344)) (node (node (lf 116560313360516) (lf 8707610890496253411364) (lf 116560313360516) (lf 116560313360516)) (lf 44535523156041) (lf 14093884496544902398014) (lf 1135012667535654936)) (node (lf 8486322021408760414342) (lf 8120967257) (lf 3482023) (lf 1144008871808172060)) (node (lf 12148170917) (lf 16443547845) (lf 819754091852234787) (lf 7527082316872943042590))) (node (node (node (lf 1663115) (lf 1135039055815114848) (lf 1663115) (lf 1663115)) (lf 5302198343) (lf 16443662515) (lf 86869471903768)) (node (node (lf 1302683) (lf 1153035864822644772) (lf 1302683) (lf 1302683)) (lf 132505178595533) (lf 3547567) (lf 1080977167783411736)) (node (lf 11342749833) (lf 1663131) (lf 3506557) (lf 1135006070465789980)) (node (lf 12953510057) (lf 1080992019110461640) (lf 139651063988320) (lf 86869472444446))) (node (node (node (lf 87420906365063) (lf 8560027915313891016712) (lf 87420906365063) (lf 87420906365063)) (lf 5302231115) (lf 17114783987) (lf 95663954444312)) (node (node (lf 4362330137) (lf 1153029268155433002) (lf 4362330137) (lf 4362330137)) (lf 102762974708232082422267924) (lf 3522881) (lf 138546787581976)) (node (lf 1941677) (lf 794719) (lf 100066497314840) (lf 1135012667535654940)) (node (lf 1482925) (lf 68726792233005) (lf 774698303697944592) (lf 94566053838892)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080962874132398132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12819292335) (lf 132507191861423) (lf 1134986279256850448)) (node (node (lf 12013723795) (lf 1098959680723877908) (lf 12013723795) (lf 12013723795)) (lf 100949364644900102929465414) (lf 14020088513050675347548) (lf 100062001020952)) (node (node (lf 1466531) (lf 1153052359242137662) (lf 1466531) (lf 1466531)) (lf 2023635) (lf 3440993) (lf 92365419511836)) (node (lf 91882494649641645491159056) (lf 1990851) (lf 10939531292) (lf 138546787385372))) (node (node (node (lf 1122313) (lf 105561170116672) (lf 1122313) (lf 1122313)) (lf 1630403) (lf 13577312604388730732592) (lf 139646432673816)) (node (node (lf 3691241495) (lf 7010528450110397169700) (lf 3691241495) (lf 3691241495)) (lf 53331750412361) (lf 9445881521099733975230) (lf 1080973869248479256)) (node (lf 22542605918217) (lf 8120901657) (lf 3408249) (lf 954858784151683100)) (node (lf 2007221) (lf 7047274535) (lf 107214598307894) (lf 7527136360068471586846))) (node (node (node (lf 11611021451) (lf 140751649538068) (lf 11611021451) (lf 11611021451)) (lf 44535120453701) (lf 68727597867061) (lf 783720896249823256)) (node (node (lf 4228112399) (lf 855775192826642470) (lf 4228112399) (lf 4228112399)) (lf 114912724066449) (lf 3359007) (lf 116554675683352)) (node (lf 11745468587) (lf 6510321741) (lf 3441023) (lf 927841584031383580)) (node (lf 12886393000) (lf 15906726091) (lf 819734300642705424) (lf 7527082322370501181480))) (node (node (node (lf 113811198713999) (lf 1153012773199069192) (lf 113811198713999) (lf 113811198713999)) (lf 15772278987) (lf 13872496543863466164312) (lf 1144009971319816216)) (node (node (lf 6510092319) (lf 855781789896425520) (lf 6510092319) (lf 6510092319)) (lf 8117540287063797563540) (lf 3490125) (lf 774706000279355420)) (node (lf 61026049777679) (lf 1827023) (lf 116561319460888) (lf 1135017065582231580)) (node (lf 1564735) (lf 9298240007368016167084) (lf 954842291477118992) (lf 864786792409727022))))) (node (node (node (node (node (lf 1138821) (lf 7527091336166825705524) (lf 1138821) (lf 1138821)) (lf 69823216672815) (lf 69826572574799) (lf 1143993478645252112)) (node (node (lf 7600770206283894702214) (lf 1153051256509267982) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 14027432139) (lf 1693419988130267224) (lf 927840484519739416)) (node (node (lf 6509797393) (lf 140750239547440) (lf 6509797393) (lf 6509797393)) (lf 778329) (lf 3375445) (lf 900806791724777500)) (node (lf 855780147877691534) (lf 1892581) (lf 139648916504600) (lf 1144026463994478620))) (node (node (node (lf 11074084997) (lf 864791192066850870) (lf 11074084997) (lf 11074084997)) (lf 17114325151) (lf 9372026984762365821102) (lf 95660598853656)) (node (node (lf 46730922074117) (lf 1153035863748902932) (lf 46730922074117) (lf 46730922074117)) (lf 131405532717199) (lf 16980599021) (lf 900825483422728216)) (node (node (lf 8412526040113757855906) (lf 1153055660595642472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 2023575) (lf 3178857) (lf 900814488306286620)) (node (lf 1482805) (lf 15906709733) (lf 783715955963707422) (lf 138546787581980))) (node (node (node (lf 110510650499205) (lf 1080976068271931468) (lf 110510650499205) (lf 110510650499205)) (lf 117111747322053) (lf 1085498367919587536) (lf 864777994168942616)) (node (node (lf 12282159239) (lf 1044925280483147812) (lf 12282159239) (lf 12282159239)) (lf 53331750395921) (lf 141304359002305) (lf 112156629106712)) (node (lf 26940786647049) (lf 1007709) (lf 3539321) (lf 900818886352863260)) (node (lf 34638307680295) (lf 66528037642313) (lf 109964249792584) (lf 864777997927317534))) (node (node (node (lf 94567664795780) (lf 17181696048) (lf 94567664795780) (lf 94567664795780)) (lf 44535120437257) (lf 1135041811574325428) (lf 1135001672419213336)) (node (node (lf 999903581552427150) (lf 801734195516145706) (lf 999903581552427150) (lf 999903581552427150)) (lf 1728707) (lf 3162419) (lf 131948912312344)) (node (lf 59926403964965) (lf 8389369933) (lf 107212047613968) (lf 1144014369366392860)) (node (lf 1466523) (lf 15772246187) (lf 954842291477086224) (lf 7527082324569524437036)))) (node (node (node (node (lf 1138823) (lf 864790090944610356) (lf 1138823) (lf 1138823)) (lf 12953575583) (lf 140203907735787) (lf 6715425569931664982032)) (node (node (lf 9731956873) (lf 1153011674492731412) (lf 9731956873) (lf 9731956873)) (lf 14832771277) (lf 2072827) (lf 98964099989528)) (node (node (lf 6510092313) (lf 140753863868464) (lf 6510092313) (lf 6510092313)) (lf 974871) (lf 3539285) (lf 86867861291036)) (node (lf 26941189365801) (lf 1876131) (lf 98966985670684) (lf 116554675683356))) (node (node (node (lf 1613957) (lf 100063611977782) (lf 1613957) (lf 1613957)) (lf 140200551768223) (lf 62129856946281) (lf 109955994845208)) (node (node (lf 98966046916740) (lf 6272640672762163413028) (lf 98966046916740) (lf 98966046916740)) (lf 8781650092566125265038) (lf 9445872513900345131228) (lf 105559559241752)) (node (lf 30239724216359) (lf 8120901717) (lf 3408241) (lf 1080958476085461020)) (node (lf 64324987297813) (lf 16443613413) (lf 107212987695134) (lf 774706003769131038))) (node (node (node (lf 1171595) (lf 116556286394452) (lf 1171595) (lf 1171595)) (lf 117111747289221) (lf 7852679219) (lf 954849988058529816)) (node (node (lf 2080612379) (lf 1153019372147982372) (lf 2080612379) (lf 2080612379)) (lf 62128917192721) (lf 141304291786944) (lf 1144026463994478616)) (node (lf 10920940892388331929608) (lf 1810635) (lf 3391869) (lf 98962489376796)) (node (lf 12282388631) (lf 132506789404841) (lf 138549404860512) (lf 9371864810638310735902))) (node (node (node (lf 1171471) (lf 140753864745076) (lf 1171471) (lf 1171471)) (lf 8560226109437932765320) (lf 8121147495) (lf 864786790262095896)) (node (node (lf 4362330141) (lf 8707664936990316838954) (lf 4362330141) (lf 4362330141)) (lf 64327135043605) (lf 3522871) (lf 131949449314328)) (node (lf 15906218155) (lf 16980353237) (lf 107212987154456) (lf 105559559241756)) (node (lf 1581237) (lf 68727060930605) (lf 1134986279256260624) (lf 864785692898099244)))) (node (node (node (node (lf 1597579) (lf 9298077846437966217268) (lf 1597579) (lf 1597579)) (lf 106115691307167) (lf 132507192058031) (lf 954842292282884112)) (node (node (lf 10134659219) (lf 1153014973027663892) (lf 10134659219) (lf 10134659219)) (lf 15906611405) (lf 2056435) (lf 918834384642424856)) (node (node (lf 1351843) (lf 1153055656971763762) (lf 1351843) (lf 1351843)) (lf 1777863) (lf 3359067) (lf 1144001175226662940)) (node (lf 62125695672361) (lf 1990891) (lf 113262784528412) (lf 1144030862041055260))) (node (node (node (lf 2617319431) (lf 927847082797678656) (lf 2617319431) (lf 2617319431)) (lf 2105537) (lf 62129454063665) (lf 131948911755288)) (node (node (lf 1237015) (lf 1153012775078117412) (lf 1237015) (lf 1237015)) (lf 53331750412365) (lf 14093884494345342271550) (lf 1144019866924613656)) (node (lf 8486322024707295297670) (lf 6510288921) (lf 3506545) (lf 810743593928343580)) (node (lf 16443154611) (lf 16443547813) (lf 819754092724666420) (lf 810734800788160542))) (node (node (node (lf 11476787339) (lf 138546787582048) (lf 11476787339) (lf 11476787339)) (lf 13893181639) (lf 16846315699) (lf 1134993975837704216)) (node (node (lf 1269907) (lf 9003074047650059616292) (lf 1269907) (lf 1269907)) (lf 114912858316945) (lf 3227913) (lf 113257751363608)) (node (lf 15637749925) (lf 2056347) (lf 3359103) (lf 1144013269854748700)) (node (lf 12953493673) (lf 1049465172316979368) (lf 79166716444688) (lf 1134993975838244894))) (node (node (node (lf 113809185431687) (lf 1153011673687425032) (lf 113809185431687) (lf 113809185431687)) (lf 13893214411) (lf 16577880247) (lf 1080959575597105176)) (node (node (lf 6509813785) (lf 9003074050948594499626) (lf 6509813785) (lf 6509813785)) (lf 134704738771093) (lf 3547567) (lf 139646433427480)) (node (lf 34637904994343) (lf 778319) (lf 107215269134360) (lf 1144019866924613660)) (node (lf 2072757) (lf 132507057823949) (lf 810727101253779472) (lf 1135001672419639340)))) (node (node (node (node (lf 1089541) (lf 98964100350004) (lf 1089541) (lf 1089541)) (lf 12819292319) (lf 140203773485231) (lf 1143993478645809168)) (node (node (lf 7748434236364146507923) (lf 140747420860436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100948774286038799349235726) (lf 1711436586065756268) (lf 1080963973643681816)) (node (node (lf 29140078370853) (lf 1153055657777070142) (lf 29140078370853) (lf 29140078370853)) (lf 1728663) (lf 3473761) (lf 783720896249823260)) (node (lf 1466419) (lf 1990819) (lf 13087014940) (lf 139646433230876))) (node (node (node (lf 40134926082057) (lf 1135012667535917120) (lf 40134926082057) (lf 40134926082057)) (lf 1663171) (lf 132507192107241) (lf 756691601501437976)) (node (node (lf 10671546515) (lf 9002776810074652622884) (lf 10671546515) (lf 10671546515)) (lf 62128917192783) (lf 9445881521099197104318) (lf 109959216431128)) (node (lf 57727112241189) (lf 14564368585) (lf 3424633) (lf 95663954444316)) (node (lf 12148056213) (lf 16040927463) (lf 100066497855542) (lf 7600923336363444011038))) (node (node (node (lf 13758505099) (lf 140752454844436) (lf 13758505099) (lf 13758505099)) (lf 57729259987013) (lf 66528305913909) (lf 810742494416699416)) (node (node (lf 86441664369572064459407374) (lf 1044926379994775590) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 132505178579089) (lf 3178789) (lf 1080980466318344216)) (node (lf 8633859947400709554314) (lf 8389402717) (lf 3473791) (lf 954863182198259740)) (node (lf 12886376616) (lf 15906726059) (lf 864770297587499024) (lf 810740298346299432))) (node (node (node (lf 96217938911371) (lf 1044909887320358920) (lf 96217938911371) (lf 96217938911371)) (lf 8634004080183119200394) (lf 1693419988264583272) (lf 819754091852234776)) (node (node (lf 1946361873) (lf 1062947375842476080) (lf 1946361873) (lf 1946361873)) (lf 9003002018649834406036) (lf 3359055) (lf 783713199668314140)) (node (lf 96218744414351) (lf 2089183) (lf 10939531288) (lf 954875276826345500)) (node (lf 35738356211759) (lf 9298240007368015970476) (lf 79171279880208) (lf 918829987938271278))))) (node (node (node (node (node (lf 1204357) (lf 819754094670823476) (lf 1204357) (lf 1204357)) (lf 69823216672799) (lf 69826572574767) (lf 7084261372214724771856)) (node (node (lf 7600842263877932630150) (lf 6272631656766815633428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 13758980293) (lf 8523849851) (lf 954862082686615576)) (node (node (lf 6510092317) (lf 140751447654448) (lf 6510092317) (lf 6510092317)) (lf 729159) (lf 3391829) (lf 918821190502694940)) (node (lf 1071961176664260774) (lf 1925349) (lf 107212987154460) (lf 954876376337989660))) (node (node (node (lf 13221568645) (lf 918834385984782390) (lf 13221568645) (lf 13221568645)) (lf 105015642808479) (lf 9372026984762097385646) (lf 98959536390168)) (node (node (lf 46732801155093) (lf 1153051256911921172) (lf 46732801155093) (lf 46732801155093)) (lf 8781650092566125297862) (lf 17249050861) (lf 918839882200645656)) (node (node (lf 8412490009117514285188) (lf 1153055660864077932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9076798002143725928598) (lf 3211625) (lf 918828887084204060)) (node (lf 29140480991253) (lf 16443580645) (lf 810737553727979550) (lf 1144052852273938460))) (node (node (node (lf 110512261111941) (lf 1135019264605683788) (lf 110512261111941) (lf 110512261111941)) (lf 112713432342661) (lf 1153054011731837136) (lf 900806791724777496)) (node (node (lf 1677910037) (lf 1098968476816900132) (lf 1677910037) (lf 1677910037)) (lf 62127843418129) (lf 141304358904001) (lf 1080976068271767576)) (node (lf 57727649128485) (lf 1007691) (lf 3187075) (lf 918833285130780700)) (node (lf 11437512784544503578646) (lf 66528037642281) (lf 113262784675918) (lf 9371810767442782191646))) (node (node (node (lf 112161729937546) (lf 140752455090226) (lf 112161729937546) (lf 112161729937546)) (lf 57729259970569) (lf 2023543) (lf 1144008871808172056)) (node (node (lf 8191210140077751713934) (lf 855777391849898026) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1990867) (lf 3391797) (lf 8053850136)) (node (lf 59926672416805) (lf 6241755165) (lf 10938974232) (lf 918839882200645660)) (node (lf 1400987) (lf 1941613) (lf 79171279847440) (lf 810742497369554988)))) (node (node (node (node (lf 1204359) (lf 7527172400960118521908) (lf 1204359) (lf 1204359)) (lf 17114341567) (lf 132507192090799) (lf 7527082309176361648144)) (node (node (lf 14026940559) (lf 9002758786880050085908) (lf 14026940559) (lf 14026940559)) (lf 15906513101) (lf 17114816755) (lf 1135006070465789976)) (node (node (lf 6510092305) (lf 1153025970157371442) (lf 6510092305) (lf 6510092305)) (lf 103367511432038938879508502) (lf 3359063) (lf 1080950779503951900)) (node (lf 35737416622125) (lf 1925351) (lf 107214463729692) (lf 1080980466318344220))) (node (node (node (lf 11074183301) (lf 1135007169977778230) (lf 11074183301) (lf 11074183301)) (lf 1581121) (lf 62129856913489) (lf 112155286536216)) (node (node (lf 116560313360530) (lf 747687701318516772) (lf 116560313360530) (lf 116560313360530)) (lf 8781650092016033906830) (lf 2089087) (lf 1080969471201902616)) (node (lf 100617059377319) (lf 5973385241) (lf 3441009) (lf 94566053412892)) (node (lf 1387172460461703188) (lf 15906676933) (lf 92369916264488) (lf 7084333437505344225310))) (node (node (node (lf 1269899) (lf 1135023662652194900) (lf 1269899) (lf 1269899)) (lf 125908377182341) (lf 16577896691) (lf 86867861291032)) (node (node (lf 10671579283) (lf 8707718976887310499876) (lf 10671579283) (lf 10671579283)) (lf 101553901283135817486237712) (lf 141304157569216) (lf 954876376337989656)) (node (lf 11342766217) (lf 2056413) (lf 3416479) (lf 1080962874132037660)) (node (lf 9076653868811560468630) (lf 132506789388457) (lf 138551552344160) (lf 954849988864278558))) (node (node (node (lf 43433863553039) (lf 6125057697579801018376) (lf 43433863553039) (lf 43433863553039)) (lf 8560262138234951729288) (lf 8121147447) (lf 927837185984806936)) (node (node (lf 6509813789) (lf 1153019372550635562) (lf 6509813789) (lf 6509813789)) (lf 102762974726248130400632900) (lf 3350935) (lf 1135039055815114776)) (node (lf 1417381) (lf 16980353229) (lf 98966985670680) (lf 1080969471201902620)) (node (lf 1581229) (lf 62129722466349) (lf 1143993478645219344) (lf 918828888426643500)))) (node (node (node (node (lf 1335443) (lf 927840485727911988) (lf 1335443) (lf 1335443)) (lf 140200686117039) (lf 140203907735759) (lf 1080943082923098128)) (node (node (lf 10403094675) (lf 855765297221992468) (lf 10403094675) (lf 10403094675)) (lf 8707854109071898132676) (lf 2056427) (lf 927841584031383576)) (node (node (lf 1368227) (lf 1153049060707205182) (lf 1368227) (lf 1368227)) (lf 2023641) (lf 3375457) (lf 918826688060915740)) (node (lf 62126769446957) (lf 1925315) (lf 116559171977244) (lf 131948912312348))) (node (node (node (lf 10134610055) (lf 954868680561950784) (lf 10134610055) (lf 10134610055)) (lf 565315) (lf 13577312605488510992432) (lf 8053293080)) (node (node (lf 2080579607) (lf 765702099828031524) (lf 2080579607) (lf 2080579607)) (lf 62127843434573) (lf 141304358887615) (lf 927851479636181016)) (node (lf 1384489) (lf 8120901705) (lf 3252619) (lf 864786790262095900)) (node (lf 1482917) (lf 15369543845) (lf 98966986031156) (lf 8855247890182446678046))) (node (node (node (lf 13624270987) (lf 139646433427552) (lf 13624270987) (lf 13624270987)) (lf 15503843527) (lf 2007157) (lf 1144001175226662936)) (node (node (lf 1269899) (lf 1153051257985663012) (lf 1269899) (lf 1269899)) (lf 132505178595473) (lf 3375385) (lf 1135020364117164056)) (node (lf 15637749897) (lf 9224371956932425629850) (lf 3383707) (lf 864791188308672540)) (node (lf 12886393012) (lf 16040960235) (lf 711647907975200784) (lf 1144001175227203614))) (node (node (node (lf 96217938927759) (lf 747672308155727880) (lf 96217938927759) (lf 96217938927759)) (lf 15772262603) (lf 17114783975) (lf 95665565057048)) (node (node (lf 4362330129) (lf 1153051258388316202) (lf 4362330129) (lf 4362330129)) (lf 134705007206549) (lf 3195205) (lf 1144052852273938456)) (node (lf 61027123601455) (lf 1040479) (lf 113262784528408) (lf 954873077803057180)) (node (lf 2072749) (lf 132507057823917) (lf 819734300642738192) (lf 1144008871808598060)))) (node (node (node (node (lf 2483200005) (lf 1135006070466150452) (lf 2483200005) (lf 2483200005)) (lf 17114325175) (lf 140203773452463) (lf 86863432089624)) (node (node (lf 1220629) (lf 1153019371074240532) (lf 1220629) (lf 1220629)) (lf 100949364644900102929465358) (lf 1711436586065756252) (lf 100063611633688)) (node (node (lf 88255274414891845003001860) (lf 1153051260938453072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 2023647) (lf 3490145) (lf 810742494416699420)) (node (lf 11289920812058490978322) (lf 8929278100447367282850) (lf 13087211548) (lf 131949449314332))) (node (node (node (lf 79790579942186610048679940) (lf 1144019866924875840) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1613893) (lf 141303419363561) (lf 774706000279355416)) (node (node (lf 12282159251) (lf 1153014974101405732) (lf 12282159251) (lf 12282159251)) (lf 53331750412305) (lf 9445881518900173848766) (lf 1135017065582231576)) (node (lf 26940786663433) (lf 778333) (lf 3449251) (lf 95665565057052)) (node (lf 16443154581) (lf 15638257831) (lf 1135007172595253302) (lf 7822284265248361283614))) (node (node (node (lf 11611021445) (lf 140751649669156) (lf 11611021445) (lf 11611021445)) (lf 40136939708425) (lf 68727329169461) (lf 819749693805658136)) (node (node (lf 999886538786652302) (lf 140748628820006) (lf 999886538786652302) (lf 999886538786652302)) (lf 132505178546321) (lf 3326245) (lf 116556286296088)) (node (lf 1417261) (lf 6510321693) (lf 3506559) (lf 100062001020956)) (node (lf 1564851) (lf 16846282987) (lf 900799095143333904) (lf 9297969753449839362088))) (node (node (node (lf 96217938911367) (lf 140746615554056) (lf 96217938911367) (lf 96217938911367)) (lf 1679437) (lf 1693419988264583256) (lf 864790088797028376)) (node (node (lf 4362313753) (lf 140749434142768) (lf 4362313753) (lf 4362313753)) (lf 9002984002601856041108) (lf 3457359) (lf 810734797835190300)) (node (lf 131403384971431) (lf 1826975) (lf 13087014936) (lf 112156629106716)) (node (lf 69823350956087) (lf 9298226494919463764140) (lf 1080943082922541072) (lf 95665565466670))))) (node (node (node (node (node (lf 1335429) (lf 8855256909476329340980) (lf 1335429) (lf 1335429)) (lf 69823216607263) (lf 62129856700463) (lf 711647912404434960)) (node (node (lf 1187857) (lf 738671705970737172) (lf 1187857) (lf 1187857)) (lf 15906480331) (lf 8389615723) (lf 98962489376792)) (node (node (lf 4362280977) (lf 1099008059235991600) (lf 4362280977) (lf 4362280977)) (lf 974937) (lf 3424597) (lf 927828389891653660)) (node (lf 1071961176664260750) (lf 1990885) (lf 92369915805724) (lf 113256140750876))) (node (node (node (lf 1220741) (lf 954863183003811894) (lf 1220741) (lf 1220741)) (lf 140200551833775) (lf 9372022478413690945710) (lf 100059182235672)) (node (node (lf 46732801187861) (lf 9003083046053221351444) (lf 46732801187861) (lf 46732801187861)) (lf 8191291231262545068174) (lf 16980549869) (lf 927847081589604376)) (node (node (lf 8412526037914533249156) (lf 1153055660998295662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1777753) (lf 3342697) (lf 927836086473162780)) (node (lf 64324987412517) (lf 15638241477) (lf 864780749256523806) (lf 6641584558137745408030))) (node (node (node (lf 110512261177481) (lf 1144026463994642508) (lf 110512261177481) (lf 110512261177481)) (lf 117111478853765) (lf 1153054011731804368) (lf 918821190502694936)) (node (node (lf 1677893641) (lf 140748494602276) (lf 1677893641) (lf 1677893641)) (lf 62128917192777) (lf 141304291885296) (lf 112158239719448)) (node (lf 57727112224777) (lf 1007643) (lf 3219847) (lf 927840484519739420)) (node (lf 11437512784544503480342) (lf 66527500509225) (lf 116561319559252) (lf 918821191845249054))) (node (node (node (lf 112161729888388) (lf 140753327874156) (lf 112161729888388) (lf 112161729888388)) (lf 128107132035269) (lf 8121147507) (lf 810743593928343576)) (node (node (lf 2080612377) (lf 1098971775351783466) (lf 2080612377) (lf 2080612377)) (lf 1728659) (lf 3359031) (lf 138546787385368)) (node (lf 11611234469) (lf 8389369885) (lf 13086457880) (lf 927847081589604380)) (node (lf 2056363) (lf 68726792478797) (lf 1080943082922508304) (lf 9297969755648862617644)))) (node (node (node (node (lf 1204363) (lf 7600977391653600460852) (lf 1204363) (lf 1204363)) (lf 106115691372703) (lf 140203907735783) (lf 810727104206766096)) (node (node (lf 114358941237384) (lf 765693303735009300) (lf 114358941237384) (lf 114358941237384)) (lf 14832738501) (lf 17114816747) (lf 1144013269854748696)) (node (node (lf 303139) (lf 1153035865762168882) (lf 303139) (lf 303139)) (lf 1777875) (lf 3424599) (lf 86869471903772)) (node (lf 62125695688749) (lf 1990887) (lf 105564055535644) (lf 116556286296092))) (node (node (node (lf 13221666949) (lf 1144014369366736950) (lf 13221666949) (lf 13221666949)) (lf 175926223028272) (lf 62129856913457) (lf 116553869918232)) (node (node (lf 954862087049461892) (lf 8560036937906308562980) (lf 954862087049461892) (lf 954862087049461892)) (lf 1712209) (lf 14093884496544902529118) (lf 105561169854488)) (node (lf 8486285992611741450374) (lf 6510288969) (lf 3457393) (lf 1135001672419213340)) (node (lf 1482931) (lf 15906676901) (lf 95668451147822) (lf 7084360459103108497438))) (node (node (node (lf 1400971) (lf 1144030862041153620) (lf 1400971) (lf 1400971)) (lf 8412634141899923931268) (lf 16846332147) (lf 1080950779503951896)) (node (node (lf 10671579275) (lf 1153025969217847332) (lf 10671579275) (lf 10671579275)) (lf 114912858317001) (lf 3514795) (lf 113256140750872)) (node (lf 15637749927) (lf 1810587) (lf 3441021) (lf 98964099989532)) (node (lf 12953510069) (lf 132506789159081) (lf 139648916504672) (lf 1080950779504492574))) (node (node (node (lf 87420906365067) (lf 738665108900970504) (lf 87420906365067) (lf 87420906365067)) (lf 8560262142083443753096) (lf 8523800631) (lf 954858784151683096)) (node (node (lf 2080579601) (lf 8707718980185845383210) (lf 2080579601) (lf 2080579601)) (lf 102762974726248130400632852) (lf 3375425) (lf 1144046255204073496)) (node (lf 15906218149) (lf 138553297895628) (lf 107214463729688) (lf 105561169854492)) (node (lf 2072769) (lf 68726792429613) (lf 711647907975233552) (lf 1080958476085887020)))) (node (node (node (node (lf 1597587) (lf 954862083492184116) (lf 1597587) (lf 1597587)) (lf 140200686117023) (lf 140203907735727) (lf 79172891050000)) (node (node (lf 12013707411) (lf 1062930883168043028) (lf 12013707411) (lf 12013707411)) (lf 61028331806791) (lf 2072701) (lf 954863182198259736)) (node (node (lf 1400995) (lf 1153051259730493502) (lf 1400995) (lf 1400995)) (lf 1777815) (lf 3408225) (lf 954855485616750620)) (node (lf 62125695672337) (lf 1925283) (lf 116561319460892) (lf 8053850140))) (node (node (node (lf 11208351879) (lf 1080969471202164800) (lf 11208351879) (lf 11208351879)) (lf 1614019) (lf 13577312605488510795824) (lf 138546786828312)) (node (node (lf 3691192343) (lf 6567806592340562624548) (lf 3691192343) (lf 3691192343)) (lf 44535523155985) (lf 9445881521099734106334) (lf 109957605818392)) (node (lf 26940786663461) (lf 5973286937) (lf 3375481) (lf 918829986595848220)) (node (lf 1482901) (lf 9003074085041038983332) (lf 107214464090164) (lf 7084369466302363254814))) (node (node (node (lf 13624500363) (lf 1144052852273938528) (lf 13624500363) (lf 13624500363)) (lf 13893165191) (lf 68727597867093) (lf 92365419511832)) (node (node (lf 1302559) (lf 1153055656032239652) (lf 1302559) (lf 1302559)) (lf 132505178579145) (lf 3522841) (lf 1144027563506122776)) (node (lf 1044928033423917192) (lf 6510321749) (lf 3408255) (lf 918834384642424860)) (node (lf 12215287976) (lf 16846266603) (lf 810727101253746704) (lf 6641611585233067819048))) (node (node (node (lf 113810124972175) (lf 8560036922513145774088) (lf 113810124972175) (lf 113810124972175)) (lf 13758980235) (lf 17114783927) (lf 1135002771930857496)) (node (node (lf 6509813777) (lf 1153055656434892842) (lf 6509813777) (lf 6509813777)) (lf 9003002018649834406084) (lf 3391821) (lf 756691601501437980)) (node (lf 34637770743847) (lf 778271) (lf 116559171977240) (lf 109957605818396)) (node (lf 138551351476396) (lf 132507057627309) (lf 864770297587531792) (lf 810743596881182766)))) (node (node (node (node (lf 1122437) (lf 1144013269855109172) (lf 1122437) (lf 1122437)) (lf 12819226783) (lf 9372026984762366017710) (lf 92361661317144)) (node (node (lf 29139004497941) (lf 9002866873271107174420) (lf 29139004497941) (lf 29139004497941)) (lf 100949364644900102929432590) (lf 1711436586065690716) (lf 1135007169977434136)) (node (node (lf 99517145063557) (lf 1153055658985029712) (lf 99517145063557) (lf 99517145063557)) (lf 2023623) (lf 3514795) (lf 819749693805658140)) (node (lf 12282405043) (lf 7047258181) (lf 139648916504604) (lf 1135039055815114780))) (node (node (node (lf 92918464454791) (lf 1144024264971386952) (lf 92918464454791) (lf 92918464454791)) (lf 46734412161093) (lf 132507192074449) (lf 810734797835190296)) (node (node (lf 10671546503) (lf 801730896981262372) (lf 10671546503) (lf 10671546503)) (lf 53331750395977) (lf 9408965512754617893054) (lf 927853678659469336)) (node (lf 57727649128487) (lf 761939) (lf 3473785) (lf 1135002771930857500)) (node (lf 12148056213) (lf 16040911015) (lf 105564055797824) (lf 864777996316704798))) (node (node (node (lf 13758505093) (lf 140752454975524) (lf 13758505093) (lf 13758505093)) (lf 57729259986953) (lf 1135041812513980596) (lf 864785690750451736)) (node (node (lf 999903581552459926) (lf 1153025969352065062) (lf 999903581552459926) (lf 999903581552459926)) (lf 696403) (lf 3457321) (lf 1135023662652096536)) (node (lf 26941055131685) (lf 8389369941) (lf 3539327) (lf 1080963973643681820)) (node (lf 1564843) (lf 16040943819) (lf 918813493921251344) (lf 918826689403387944))) (node (node (node (lf 113811198828687) (lf 1153025967338799112) (lf 113811198828687) (lf 113811198828687)) (lf 12249124504285802504266) (lf 13872496543863466164312) (lf 900818886352863256)) (node (node (lf 6509797401) (lf 1062953972912341040) (lf 6509797401) (lf 6509797401)) (lf 9003002017000365523092) (lf 3490127) (lf 819741997224149020)) (node (lf 131403384971407) (lf 12986944728738600517712) (lf 13087211544) (lf 1080976068271767580)) (node (lf 69823350956079) (lf 9298240007367613317292) (lf 79172890492944) (lf 1135002771931267118))))))
set_option maxRecDepth 524288 in
private def p13817 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1014259449d890a12724ddc3e102fa056a4dcc04f02b526de11d8354936b105c1bd425b84b611fa4d9c25100da0a724d8c415054926be19180e4896f257425b41cb88f2072c2a049ad871e117a227c44f08bd26ae02580629353124425f434984e20d224d3c2db089101f6128851e80f701ec03e8018934b0f1c4c849a380ee023a29dc46f0a75262e27e851a9307260c177424f8056093a4c0c32301bd00e601c826c92731214234893892cb088c4a0400d801a02aa4a0c491097124e6201829e848b09141344933804e018a496c345053d0116022824704d1151e19c896a861b11a4242830d039615642a785410a8d1fae242872188d20a7a32fc00f0155133e26785508aab11a41bb42a392620a8c13d454d87560fe2061c04b00cd02f606180bc8a8f0a7c23c849908020f041f28442819f0c5c06745458176006229ec4690a7712141bb446381a20372230c463070e1182282c35708ae0dfc28282ee8a6b1fac32f8720813702ec04d453188ee12e2293c3a7049d148622b833c876b00c41da81288a3f09c414c4513868a127a288c273054d0096202820309650086010802505f102f605e801889630d6c4a044af88de262a155c379055512560b88938848304f424a419d822a24b2088c111033908d611a824085e30b7c178429b86e60a6a177c2df05dd0bb616f82ec86ff0dc41bf437786ea12c206dc37701b50a7e1ba84ae853b0dcc14f429986e60a6208ec3730539043e087811c8397147c0e544d38a6a134a27ac54709e9137e29884de861b14f4186450f8a7a14ea27bc54d09ed13962a684e4869315541a444ed89da149a1c0c5450a420e021a4c51306910c36287830c8397144418641b386e2259204cc1b308a202640e581a085ef0cec1b482f689670dd4259433d88da0cf2212c11512650dee1bd84248253044c09441278226049a04dc2e70135049608981248243044c0904131822a04c2099c115026504be08a812e85ff0b8417f42f985c20be217ec2e105f909ee11d827a849f08dc12742a786f20a9a0adc11702b50aa61bc82a8854b0de415242ad86f20ab225fc37b097d12de1bd84b689770dec25d41a182320682071c37d01c503761be80dc81bf0df406f44b986f612e225ec37b0979086e10d8980925f0df449740e586fa03924d0c2c107d224724cfc07501a2087c070c37d01c126764b9847c85b30b64134499b86b612142348940819f0df4067449d88ba127227cc51f09f1127616f83670939141e2848550893b1274053850693330ce422b897b12ee11fa4cbc06f00e200624bdc33906ce25ea4a0c33112812656236847c92d711a4242836708b225064c3849c8a9711a4242832b08ae11f429c854d0a9625aa091c113024513c6278822e8983250411744898782111a115c489045613024c9c4810a6e154e2aa83750aa612c24c8c46d0901263e02f801892770dec49d45098a3e142227dc55509f5254e08b89529317080c4c544c186f613024c6c2df0656029c22d836105dd0bde17082f6927b0b8449e44c18982105c25d452f8a6214ba255c36d095524a61be8928931704ac0e34989820a03f4330465f81fe197a4c3c47d12df25bc2a5498586720d9c16f80a108ae0bbc4c1c97708f925ee16f80a112f526061be80c101a203924bfc417099925be2a6853889870dec261896e92fb0b7c4bdc45705dd25261be89489277087449d4979836e076a4bbc4ff0a7125d62348946929b12144a644e78aaa139a20dc41b09e525ce4a8853692e30944286c5550a1a0c32279c47108ea0e72278c4f309e113f629884fc92df122425c496d88b211f24b5c36708ae12724b4c37d044624a24b3c335078612024b2c32f058e0dfa4b1c07704a50aae16a82aa82470ea4091496186fa258218ec31d06462586105892889d314f427449419282154a4afc37b042e12e41a980de92bb123c246839c92b7009c055800f00cd25661bd8491044612fa17dc2e105f50bde12182f692af0b8417b451d8a3e147220ec41b083a0e724aac40b081e0e72067c0cf00de0372275c4f309d5254e1ed815a92a315542a9494f86ea11bc0fe84b0929b0dd423782050961252e2a6854a8a0f153c177853d0a0d252610d80c11251251e1ba8485127e12c44a2c54b0a9a155a4a1c51d0a3e15024a0c55509dd24fe242849c927b0da412182f89277124423b84b892730a4c03344db804e019a26bc4d709b50a160b8828480d3129c1d583fc80cb0194001806887630ec422f4081810200d419244a3820618a2142c02700ce128c0fb404d86aa01341428066926f0a1c1498354926b1bf431280f30e95138e04b80d5804e02aa069c0d501a60062251c4a90946013226bc54509c5134626884d682db06d4089802902da0482499c037025d0f66089815d005204821ebc3d707b20d52495c113005204a21ffc11300620ed409243fb87f60e141ff44d98aaa1362493c3bb125521c649189250856249a24ac13f026e21c2249c3e108410c4e24a8493073909be067801884d709bc189826a92630f7c1ee83548a0b145c27fc54d0a09133e26784fe84a70de41298273059e0a9a0c3c159030d109624884ba884710941c684228a0313d42a38500925f02ec06680e4925b0604099492b874a0f42494c0d101bd0cf619c847c86070b7c181833d05dd0136026805106a9) (ReplayFast.packedGroup 6 0x2072137c9710a86130c17c82fb091a093422f4263833a038c07080bf04dd09862048918847f13cc25e403f808200fc00c40b98052275a042c7b301ce1d2a023c0b903a6011c131881b102e074440281ef047e2072025c04b010908fe23689850e95011e13181d30172011c1224201882a09cc22382a507960f3418f84b6829b12e420d84ba808f098c0f780b903a60c2c1008357029a098c05c81d303a203fc02385190a1e14843a0404784c6042407980ff066602e40e9837f03660abc16082bb008e1d1c3a182530dfa01dc2f940478f62183440780471019080605c81d30401053605c81d3029a08061008262829b098c19981d303de118405c81d1026a0d5c0a685170a3213fc4a5850f06e2115c290847d05da0bbc24185b10b66201c233846b08d2028c40484c5070208fc1308803123e0b6c084860a87030e7c1e485230a4a0e0427a8487046a0f9c24c437184c607bc05c81d3061703fc3a8414d84c607bc05c81d301fe1d4413180ff0172074c0a6874c808f011c4d1414d88ae098c199835701fe074c05c81d1029a0bb427f8539067a1d020a6c45703a607bc2308953029a271c454830b06e1053622b826306660d5c1bf81d303de118405c813501460314063837113c222041cf8261029a054447088d70772043c1e484ed09b90dc622b826302120ccc1ab837f01fe0b7c1b880b903a6131411e82af0ea617cc135830d04b21d0a131c1d303de118405c81d10d161a1c342867b0d1a09741ab846d08ae11f429c854109fe1474176837f08ca18fc1e7868904c613142a5862484c708f448580890bae09ac33f826104c6277c49143cf83660b0416582bb0cfe1a041e785d688cb074c218c0ed0c490f3e4b18682868f040c2eb42bf855e0acc15f86830cfe10541e7844684db03440704257862e0c84136424581fe1d3a100c0ff0e9101ce12b8073054d071e0b288b882f303cc37e417581fe1d0205cc1d10dba26d40ba825d048a02e40bc81c702ea097412289b502f202e436e845b014a0424079873d03a208043b086ff0ec617d428280d101c227cc26280770ebe0aec3ac420186ae0bbc27f85390679071e22d8357014a0bbc27f85390e7a0cf44ea846509861d8a0bcc0b9136a09141ab817508b6097436e81d303a207bc230823302f2189c31b891b08fa150428e837f1216266c4158639086227cc31982010c3905e623289411399036e07b85d2817326d4122817508b6097436e820b041a02e405280f30e7a1c4a05cc20d02ea091422d825d0dba07444e68627041a18e423e853712a2139c26c8209041607e42598377068e187431180b901b605e40e3426b808e09aa39ec46913a909164da86dd048a18bc079820b0e1109160f789b50e7a05d412e86dd03a20d6c22c875b0b2e165431780f302120cf438485f90a8203440ce80df01c201dc037851d062e0c8405f878500320dfc15c8041055e0acc3ba82450ef51cf636e879082eb05d436e878e82eb1b740ba81ef0f45067606680bb01bd05d636e863503a227a44da895303a6125c22e846101e6042438785ff113203444b0820b017e038444f80750e7a05cc0ba888d114e0efc0ce49b58dba1e5c36e89b50f1526fe1f8882a936b1b740e8875d03de11b44da80a50dba271c3cc409b819a026a4dac6dd0c6125be05d8960905711f44b784a08dbb07bc4da882b04ba1b740e880e70db21a644e28361014e274a4dac0ed0db920ae36e80ed0dba1ff607386e48dbb254c0e981d1136a27a436e8233046226fc3e8882b03de212c230885308ba03ec44f86170ffa27cc42a49bf81fe1b723fec20313ce1ff236ec9b503a6254c11989e90dba07bc23086f108ba22a24dac233136a08344da820b03a226d44df89e301fe1f324f1c1d1136a27ac4dfc25d041a2734105864d0c960d744df49b584ba254c0e989b508b60d8405389ed13ea278c4da49f583a2074c4a989b5014e116c1b0825d13da27aa4f9c491063a12e24f5c0a708b603fc4e589ea936b27cc4da81ef01fe213c2a3884c936b09740f789b493e7124425c831d0f9a03fc32549f1819a0d524f7c271023927b64c188a908ca130c23049eb84ba0d844c1461381fe184a4dac6df12d61b82100c201136a188a4f4c9e90f1e029431a49e9813e029c36e4545817e15124f3c0d113cb01d407049e3814e0d84195845b03a227344c149e19246031c4efc15511012776109807501c5266618a831712bd25c61a7834d042e26042a1c217097114361b989708a0711b44cc44d588820f9424f447f80fe0382181c3f1093d09ae1e782dd04d50bc622c8457102d09961d9812884bf101448c425d866227720e5c2df0396140c28584ff0a1a134429c80c904be11fa12dc46f0d39072e16f830305e2072c06484d509a214342a1825a8397097413281ca93bb0cac19c86d893b70d5c17749d98dba0ccc425497792ee0bba058c0b106fd275e1d7816f025127561ab898293a711b44c145078a0e24fa4cec459090a26741bb49d188fa273e4a1837e939b11a423686a0939711a4236882e93931ff4101882a905b1ffc101882c92a7074c056416b82d6254a275c4eb0abd271e195845706be260a4e2c45b08b21b7a2a5c54b0d1e202423689849387105c25e4553882e12ea058c5530a2902b605880050159270622b847c937f029c22d8982937b)) (q (ReplayFast.packedGroup 6 0xe141c683d28443088424d897f135111ee23d8307090512ee10f8928820f041c08585fa879311a41e444b781d612da012c46f004911d605d80dc887309744ec441f890a253a0a4c04f02910a8e0d982c70a3614bc21c429988ea11c44ae89550975094615c8251053101561aa805505450ab62348987127d090620f82ac827704ec2a58241115e050c43b44a1894203cc07685668ae70b5411d82391361152e09d887b118604e446d45418ae603fc2c844a18afa039c2cd449b84422502207c49b068612821f0c05307c2103a292c7ab0a4719840738728882703fc3d5440d81e6188207bc0f70c2203bc35540f781e603dc2ed439d882610341ce45218f8203b43b645058baa040c30e40db81da03cc06d416b809e05aa1bbc02906ed13de42f886102be218a225c0fd020a1932088c44b022113d607886f889db03b42fb44dd8fa6039c3734131877a04c226cc0f30c6513563b884c381fe1ac225ec62301e61bea25bc0ed01ce1aaa235c7bf01fe190a233c1050202181a228c70b021a17ba07ac0f501d603e42fd444f82061efa217c7c5107a03b43b9442d8f5203fc31d442b8c3e03b432b44118e321bdc079861e881f05fc0ad440b8426279214dc25105720a6a1f3c407057604721e8c45103410a9639780ff0cc50956208825505490b461b4827305a20fcc1248294879f0cbc15c837e87730cbc1cfc35b06fd0c1635182f70d4900de01b844684df0aec2018167053e0c1c184837f13160a620b3c55b0aba13f428e8299060a0dfa0a4c1670052019a0a3c71301fe19520a2c0ff0c9d05060a087d10ffa1e5a0a0c26f0e1e03fc328413b8276051409f814910d904ee0a08147027621d20a0c14110dd0e5e38f87e901fe19721bbc3af02490d1e02381d685af00bc0eb42cf9176234c0b088c48587069c45442bf939e1202140c161115505060a088ac84df03b4079863484b723f44658165122108f611e825b11f6057c464425b82c2058c45f423d91d6238c0b288b684031c6c07f8658826712b44e6825a810b021416182cb0d8902162f382c10bbd00be119802e80db040c312402f83a600bc1f3863f059e1a3c4b883e703a600bc31f82cf0d1e085c04281ef0d1a0d6c34581d10cf611b4198856f0ada011c11e868902660f34100837f0a2a146427d850f08fa115403683ad1332255a036c4410892100420a84170d06199c036868105b60b5c2eb89b30cfd01b64f7827100da0a642eb825105ba19fa100c201057d08f61ad833104de145c28c84f70a1e11f44b384550cfe0cec17b89570d0208f416083e905010b3e0e9802f0d1602140f7868d03a219ec236833107ce18fc24283470a2a14644a8850f053e0ddc240840103f2080c33383970d1224e44b3842d085e10ac341867f120a2424167807f030e0fea1cbc1d3005e074433d868b08da02140f7868d090a0d1c28a895106621464287848107820a7c200851712960d6c26a4347805e074c0f7868d090a02141ad868b03a219ec236833107ce18fc2b7856d008e09bc1bf8689055e082c1cb83770406199c31283b9068d0e5e2ab85591296143c24f848107ca0f04224426f879e0dfa099c133097612f423a895c8267102c20784f312ba150a017c085021204cc017424d86b20dfa122c217063d05d61ac82c106fd04ce07f8084808b115417b402f83a600bc2f9404185ee1d12017c08507ce074c01780ff0df900be0ba8085008e074c0e88217033a11ac18b8321064602fc2618045048a121c2338041073e00c40ab8133088e0e0c22782fb005e255a018c02d00620be2122c31706420c8c02280bf02ea085c04281d3069a0d3c4b884bf01c2131403a8077049a09bc122831e84df0e441ca8420849b07442238464808b05d410b8047049a0d341a78971097e038426283bb00ea01dc2108385072e0e541e8831f011a0112126c175042e130c0ce8085008e074c243846704de0e94126895684df011c0e98027042e130c17d82f904de117c12384c5071e0f42243c38b000e0e6c055845f05f511ae0ba8217010a011c0e9846b090e091423344878056009c10b80df06a60d3c17f82f9062a0cec4af84bf098a249a235c1d102ea085c4ee80df06a6038c0388447010a074c122846508cf0c7c07f858c888f04cc23a83bf097d091607f858a82eb02140e981d102ea02140e98245010a0ccc0e9846d01fe111c3a94465808200a40ab4447888e157428e81d30b1a162c1f386fd010a011c105896101a207bc18f8317064203843a8807706b61d1c1bf82af057201143a1444783a616342c583e70dfa011c10581ef07721d44399848504060dda15fc2bf0d0108062b6856f04021a0c15c82bd0cfe175c135c24304d5080616882008837106c1f583e90fc5106e40983ed0fcd0f9e04281d301e610c21edc3ab08bd0f2e4ab82fb005e02aa1e4c48508fa25cc14f43b9873e0c7a1b8c33b12790c2e0ad83e107b61112042c1d30d0e02141b8860f0616017c408430b83a6011c042868706e2183c3a580e70f660744402881b06720c2a1cfc21300ea27741cf80e086171d2c1b2846d004e017401587e506160c5c4b0439f862e0d3c1c0c02700560be2042c1d30d0e0dc4307808503a61a1c2db85b50e96039c3d9831f833a0c7a042c20b01090dc607d874a863f265c131430b85fa0be422a836b137e) (q (ReplayFast.packedGroup 6 0x3fc07387ce8b7311640a043978aaa0e5a0c2c115022e06122d5c48d091e255411f400d800200322d2c0e70b2703b407485e48aff039c07686868aeb18fc07f87b28ae703ec303456b81da1692001c0030cbd0eb607687c281df03bc2fd43a781e61c421d2c3ad08820e9c1d289568a9b03b43294541820617aa28dc1fd098214ea280c4a70a9911360f8853487ab06e42304363836e0c3e01380ae859b0c3c3054235846a1404166410d820e1aac30880fb0ed5041e08381010c6204342e9427186c609c2144c2170511076e0dc81da812306a4048426787aa099a1bbc44d0e890906120801682df05bc1bb405780ae146a285c573002d04a61b481288a070ce44b641bf837e00b405544d1803e26aa1a0c341021203ec3cc427f84fe185437180fb0f2909fe13f85e7020618ca13fc10904fd11ae39f87ff01fe19da1a0c61901fe1802036c06d0c1e11ac2eb406d80da0d043a5406d80da11ae08480ff0be5112e0d281a911ad0b8e1b486dc85870b0c44542c5810a179437182c50d850ade08b80030026014c131427f8c2a03fc2fe4271856e09fa11bc1ab1215072e11988d4819312dc06487010c3a042c38540c9889611aa01cc20b00ee09b200bc4a105c615f42cd854103de0b8c2cd857d04e215fc2ba83730b9a005c2e380a108ae25ec28584d101fa170419c8237047225244b085b9062e02cc2368503039603241e080390b85005e171859b0afa005c2a0c0fd0b81005e00b82708713115c1e442e384e20c8c4a4801703d60d1a00bc961062e0b8c0f582370012005c055838905f90b8e1b582e286b310240ff84b2864715042f181050a81088611180d113020882183c30712b10c264b28307864625a2138c56b0b2616aa0b3c35904e2059c184829f0a2a0c1c1bf426f86b209c4242826e8b93100c237829e8b3b03fc2b5457f8b3a172407f857e8beb040c12745e38216159a03ec175131601f22e2c4a10b55164e07f858485c7122c1be80d105c515d62c985c501fe15d22efc949068d0fee0f781ed07f5126639e84988ab70e4c0d04555838207ac0eb44fd83de14d2269c203095f267c38d443b8406177a206c9490e3d067e10d80d1043a12441f0819f03ed0a961a8829484cb0a943f94031806209921dec2e713e102de05b84ae86a70d4c1de43a3821618821a9c0ed08190a2607180e106460d4c2a14267874610ec1fc403d89a600f2088c28904cd0136015804c81230244088434387260ff21a0c0fb0d0d0c962a2832484ff09c413f429b86620ae41a0829b09f613f428a855b06fe0d0c2aa4341866211a41a2834101610c0e1b3830284a30f3c204851509f62544496825088cf1a6c233875e8a3f0e0418f446781fe20a2228c0d106a9113e23484b2884b0da412182948827116c31a43bd8c7a104c37c43a18232045c0f4430989f6254428f8309053d0bee1b386fc849f178c30985f8833f067c0f4417b8182037a087c5f505fe0bec148833b049d03de0bd83bd084903d608780f501ed043e0878467089e1812087c4510e0100761d081ab003a043a23fc21308fd1d1e11881d482031d1c2f281010d551d1e08181050bb504e609c814311b91d161d2845e857f0cc415f447788b211b423b465588b219523a1c45908ed11e619883c30366250c23c473d8a9e04fe28782b0824f240c46f813f027a04dc48a887f119e008c1d48126815f0b9c17080ae888f01544d740e5888e00dc05f80e4853b13ec4a8829c825f002c09741db8466076a10cc2090432075204ac09501551cce0ff89bc85af0b5c0ea429d853a0474184892c8df70c8406e455388320b4a1e9c3a507220f4a28dc3e302b50d1e1a381d4856b0ad428d410781fa041a243c2150aa511d619489da86eb0ca437d4337819a11d2186c3750619072e19b81ca84930054243412984ca0924094472f890a127a172c2e705ca06822a9c4c50aa51bf61f5849e844f124411342e385c626da169c07905a609cc15446fb86ae0bb236ec24b05f11ac6076858e8bbf0d642ef425586620d5c22d82548d0b0f144c8467f800e00540554299853212e21bcc24b05fd061e10c8186862711a44c942d1805a048212ac3c512ee11ea069c83501da1da2039c37904e60b4412a831306aa01cc0694655872a14e44a5805c896f12dc32a80eb0c510eb61d683ab12ad198e22c89948cab03cc07386548cb30dc40de82f68cab03ac3b5451185a61442328c5510a3a06ca306c3351349092612482fe85630cac4e040f987d6103a03ec2b100f903c61af860c81d703c407c80eb0c610e661cc854e8c87034c1aa447786b60cc44e84227882e089a1d8c2f907620bea178c64305e2207210ec477043a26a2327c90d11420694467464383460bc422d884c897f106415443998a1e0e561e2847a844f11dc11384be87230e0c4d6438987120e6422f4241872208e41ca823b048118d619589828a4f0c444ab40d981b2220a133c2670a4d1836195897c8a630e141c9845e84230844298443388662472305c31106a917d61d583ad05fd177e13882b30812059c259424d856609322dbc469133916ce0ac81848b6308341bd458d898a24ea2a5c20d128109fe1f8827e8a5f0ecc22f451b880e27ba02ec45907d2103a02cc05900ba0062228c0f508a10b3e1678483890605940af88f28907241c0b188e6871b) (ReplayFast.packedGroup 6 0x193410386710a9e143c16986cf12721b8c16d8233091211ea074c07b01d21ba2121c387068503a637286e70d3203f410182050ce2267c326406582ba019203dc5e501d2090c326807b0d8617940fa86e900b21b9c24283030a9215444a884f904e21b3c068894908fe1a6433882030a7501ee2f280e90c9a1b9403d86e7048707bc0fa407b8dd21a1c0fa80fd08b207142a8854f0a12143c4c6824f00f6252434c407b83f206741b4868708b215ec2be896b04060c9c19a847b0ce2258413686b7078201ec121802104ad090625b87be847f08fc37683f10d8908fe1f583ed0d9108e622e89c50de108be31f849d0ca5016602c80e70cc207b425b80588457252416b405980b207bc00e822f0f7d016611c805903da1f9202cc22b047201643e987d50a8e1f4202cc0fb047e099430c85cb0b9a016211fc0fb047e151c0f687f0847f1fd42e785d10c3601664b0896f00b108ee105831e80ff01fc13642398456007441d880b107a151c41c422f92920752115c66103da07d600e86aa838b0d9c49f40fd88b203f20c8c20301fb0d9c4ba401d81fa0072082c8fd034a231a080c01700ee08e4120401d845a0324223801c8167121417d401d929208fc082801d086e0a2c23481010ce206440c686e3045e13bc4a8823a803b2524082823f003a1ba4223828b0d3211b411180d1032a07d433881fb045e13bc2738969060e09b405983e1038a066c246401d847e041411686e90dc608ac24882230d320344116867101ca06340fd801c847f07d44c441ff88060a720fac22d020a043406481f503fd08ee234844f06b20aa20ffc99f129207fc21b828b08d21b9c1b3894708b207c434341ff83ea114c0ff8429045a087e2668309019102a6054836906f107fe1168105021a0324228899f0af615f437480d11292088c18f8491060e0c2407281d9887a11940ec41e98656115c17741b986c2029c209419183221ccc0ff84c0836f09cc10f41678566059a083c22d020d06d624881e8835f05a411d408b81161342088c24f0ed100ae0158110824f04d40934187861e0a1203ec32f00f902960528412812301d41b9851e80f301e416a84bf083209e41a58187074a0ff4222401d83aa23640dc81b5035e06dc0958901118223e444a809109ae00720a6c23f0299087e10f807f01c60a9a1b9c115022e060a1a4c37306910aa620082a90d9d114e08286e8888f08b4223445181fa04143714447933e041a21dc99f0191089607685d482f708940bd443783fe07f433442ef8a0e0bba02cc0bf00b108a622e8852833f08a40f8819e845708ac11043f5925e06820f4c22301a207a2145c105088d0a0e141828b06a90e3e1c783f4820308b408043f5872610821b7c0770a2101561b7805486cb0fd41e684488633088c136425380fe094a08ec4370a5214ac27d894b0a260472172c24f08a6093c41a80fd0db109761f68264849f07bc12e845106de18bc3c5857906ca0c643c989490eb611bc10580d108a20b94084826d049e102c03b873908761e122bcc25d0f2218bc3c5878d0b2e1e3c3ad845105ca0ccc2bc81748b2f25241b2c25d0c7909be237843a84bb07bc22882e506de18d42ef825d0db21b7c34b826f0c261b6a137c5f5041603441be82e504da037c01c831b0d9a09bc370849100aa0c1a12ec25d01fe213212ec1eb0c6a11441b7825d063203fc40b8597109d09760f585df08a20b9407f8365104e21241f4825c8c270c64370846f0c2619bc21d86cd020600e4127461381a2102c2fa4319898a0c622efc9490c6916ae24882108b2b1314184445188a207ac2ef425d9096097423682f11055114613e84510b290a662d582988b2f151c42545958db219543c545798a32143c33186850e92074c38b452582c6242214ec2bb0539114617284510a4a03fc309457780b6263a292c52508a1038e19080e28a4b03cc07f81090e12165c2ca869a88a318bc228862f0af215dc29281030d37082c127865f80be0c7a309c10b0ed1114e07f862f08a3041435442e58ef60b944204319892203441be822312ca0c641bd42e581fe1b02107c20f063d0aae1be81a105ca114c228403f847200fc04740c180ee0aac19080c10c260d443a380e08acb042c2b242ab80ee118a154c07705aa0aa415583510df5050e48588d70286220211dc04f09b5002e073871880030004005806682af00fc0ab4239847608e200fc04f003d195e07f80f30ded195607387cc847308e43098016873b106400b839c801f003c00280668c17182c443401f803e019a325c575126918f6317870901e61e2a31ac5250f9a039c36c452581fe03b4325435386a61492308c8e902ca23d20a3c14701da184230ac8bd0c1e231a309c2d5054d18460798638876703ec30d426380f6098a0e3c1c707650dae1b582fe806300c44ab460f82be058446a43b387662302305c5f302c22222303c165114917f6007800500c50ece47f816311c9071e0e388cd02be23ba0e3c161038d04861d9892a8047008c09045f982c6225a2f9c891111e059444245c788da11e2247c0a705dd123624881e8888f1b9407e879686330c642234101820203fc08644398eca1df4085862c865b10e412e8329065a1b9220ec6c30dc6195432b423f891a123c20e823e8aff039c2bd41ad88b206b22bac57f0ae9164e2c9864c8b87)))) (q (q (ReplayFast.packedGroup 6 0x1b5a0cac46b040219e433683eb0e5e07fc2a4411d8d3e197423386a10cd21a541f5818f080a0472025c1b3009506461808024831b00744cf819e830f0cc435741678cd21a54349840902cd024610989dd0122102a0bfc2e9047105f601a8186829705fc145412f806a0162095c24f064903d60be812e81cb00d40fb40858bce021416482bd0d72094c36840cb85760b1c04285e104a6177203fc2b30da101e637782030ce500d60f98034809705d407a4035806a0394025801d006a0972025c03503d6135201ac035009601e40fc8079006a012c0f5883c80f3012c0f58079038a01e40f5804b003a090203cc04b03d604340f5843b00f2012c0f5876b032a252403f407983d6012c086899f03d60074025803510721aac19c8367032a1324242807903ea252406582030a760c4c2ab83c112960c0c24f883107ca269a088c59b003a1702065c821003a1d7203fc75d03ea063428d404d851e0132025c04b00fe00d40db81eb00fe0762058c18b0256052a03fc0b103e201fc00e810b133e25243108623086e0c9c31340b1820e01fe0f5819f006a07ac264807901961dbc1988469090a0d6c03d899f0eaa1cd41018313066a01fc05840cb83d607c429a80cb00f603fc4cf81110d221abc33584550321044624280ff133e19ac34882030a76155c2ae894b0a3a0c0c18286a507720ae412686a68197032c0f5819e819707ac088807b133e032c156829e819718a406586af0cd60644348424d80ee0dbc1908462836f00740db4221844203fc0848602844318e408185ec83d3093402f86ca80ff155c15783c1129607a4224407980f201fc072c1eb01c901fe03c803500fe07ac41e81f9803a1e6a03fc07900fe07ac25b87bf003a1c2a0cac221003a113203fc07903d609cc03f876b0442065428d89490eb901fe03c81eb04e600740f880d10a6a02cc2a4895100fe20840bd88390ff210143f5407f816615244a8801d090a009429d85c90ff207e403f883280f307ac03c82a903d601e413842a9803a130a0fec0ff0de901e603c81cf00f5076601a877301fe1aca03cc07905520d24242801d03b2042c31341d9803a042c4a781fd03b2157c0ca84f0855301e400e8035036f042c31c4145828a1364386414581da051207ac6a506821a8a03cc1eb036e00d421782a90a4201e425b87b680f30cc4242835b03e214d41f5872f0a92154425b80f512a214743908939004a05d420087bb00f21eb20dbc1eb036e1ab40db803506b61acc0f8853507d61cbc2a8851d0d5e0cc41bf817505960c642ed41b7869600d41a6833306b60d6424281f10a6a0fac39785490aa2254428e85c9004a03fc1bf81750ece1cd421c82af036d0d6607f8772869b03fc3b6434b81fe1d521a4c01d021618ca1a1c6b10b4d02461a7831701210c6635282c705760c64351434182060dfc2ed82bb0633258c35343098b5215fc2cc42bf8a0a042407f85ee853b0a142a68636850b03fc1d3422381fe03cc1bf870d058e1c0a110c1f10e51087e16383c3057d07660f8862081cb039441d419f850a0a742fb40e5803a1e62025c1eb019100d60f58491043e00d4285804b0192088c0688221074203940ec8308809707ac0cf80c8806b087c0f580f5063208841838969006a1054025421f83d6087a0ecc30703b20c7a054c45508ae02a412742d582121ca2071c07701c60dba10ac407023b0aec08e414d882e08540c284c5082e121c10a89c3029a0d3416a41b988da06e202ec05d099e27ba10dc21b07e90cd629e853b10450cbe1f583f10f910c9e20f818d09810c963de801d0e110c3e302801d0bdd0c064a2872e84c7067413142e587221082102c2050b6d04461728110855b0d7c22b832b05590bbe41b80ff0d590b5618a83a485a7170c3ca42a7854e1662154c3ad0edd0a7e07f876e850b041c14f8284854f00742df42a589760322150c4bb01e90a7e084810c825f0efc09789ba853b03fc2ed428b87760a8424942858946043213cc34f054909ce41b801d0f2907d63fc801d0e7502060fa808084e31dc412ec10b0c6d07d61be83248253011c0e98128839b0734239839c83d30f9439741c5896e1c2a050c0a110a2097442240a181421fbc1f487ec81fb03f42c9413d870e0e4c1fc40e98c1617cc0af85f881971aa422b86ae817f057449940a187d60fc4421407985a61ee202cc079003a02fc02c81ef03aa252407387ae80b301e402c815d03ee032c12780a106c202fc40f881d03d2206a065c0bf019625242ba40cb80b205740fb80bf0aea01644b78961062e207c40e880500da12142378039133e20543fb8409053e155c4a581c5060611544088369079502fe06581ef017e25240748078817f032c0f780be81fb039c2b940fb827a22ca05fc079017e03a607480e70282151c3e940e981ce1f5205fc0790196027c10580d101fa03a401c840b002e25bc4b080bf01f607d406a88a083eb27242a3882c81d303a403c40fd8466032a07dc07900b220bc42a88570b9e11b419c836708b220ac1f88577108d03a607d83b30682151c30b40cb83aa01ee4a480c880f31a1c0fa81ef03ea1b9437486e708b207142a88509131a093c2a480fd00f603a44a4864d040e19c4065848506ce09c436181d1046625ac20e8327060201e41a486ce84e311640e2854912a21fac20080fd1292) (ReplayFast.packedGroup 6 0x1c08c823d059e06a405580e88073162c2da80250ad5005e40c80138e9a00943da80ed0e99002601c80090b3612842c280170025002600480ed001200942ce40098012171201cc3230221004e084856280130024009819503da018c00bc039002d04260848566832b044401285e30b21064613a83d7052904fe22c84b081e311a427f85390561035e157845705be03c417680c504b20c3204fc469027e146201bc1950a4600dc0ca87ab032a25243f44037832a1fc40c88265006e035c0ca80590fca11b43d5801d0a6a085c13683070cc20f8404f8503036a14e40cd84e50359064601b801d09f9035e06b81950fd200dc00e81910a69065601b802506a506460e9855481af00dc00e81cf0a6900de31080370a6a13d401b8535032a06444a4871f03f612ba01bc0d70df2103401b87310322035c37c84d3032900de0c880d70df207bc132872900821c7c2aa81d30e3a00dc395872d036611da06bc0d706a50656394872d0c420654020871f08da06dc39580f30df206cc2aa81ef04ca074c3a1871c836f1cb40ca872900821c7c0f78265066206e4398853d0ab2143c33181b6837306542ca8352836f065401781950e5201041cb4195832a1ca20d9c19105760b0416387270e4a258c3914195874614d20c8c5f105aa18820c6c1691371062e012805882ef046c0c988c6808307bc0208949053903f60c588c1116a05dc456404192920104119893a808301040e7807901f901060e78949008105d616d8449079a24aa03dc2e106d2017c32140418082163403d80fd8282051c08080fc808325240e781ed06a607440c6835b092e065410e8401028a050400583eb078a0cc40c982a3086a14cc296851d0a1e05d40c8839508aa01f4020419586b605140a0800b028e0f14198848508d2120429c894b0df90646111862a831b07440c64031876a00c20c6c1ed06a6125c0a28575028201f4005839901f101ee03d8574830f081c39d403d807a13820bfc4dd0f3105e6097874a82cf0ccc1cf40b7904a1fec05b87de82af1534373414b8dd2009431c40a586ae0292022c0450e0504e619c85b6826f0bc440d8229109504ce2d581d6820311644cd40fd82f2189207dc10101fa04e407d411d86560e22081c4691309040607e8873026e21e207ec87d0272231a077c4f312810386234850281b725240eb40cb88d2121422b8498816f02dc10184eb0a75030605b820309d2156429e408581820212005c00b085a1bda060c0db0b4a03bc31840a7828a0b4c371400b8856195c0054085857e03f4385407f81020cc4079807e81031e6c3ae86310f320ce4102407f8c72189c102863680fb16e414e407b828201ec0a3407981da00d4127807f00f207bc2c6807c80f3009407f8079028101fe127803500fe011c053802501fe05140a082550c7501fe012857480fb0ca401280ff045e051a03cc63f03721902036c02501fe03b432440558426098a012c01d004a067c07f805480bb0c5423883b080ab009401a8055092207bc4a4805d090e01b4042846701821a22036c03500aa124402e8487129207bc01281030bd6175c2f485d9019611da02ec055004a017408185950bcd0176081842912920344105803500aa12441d081ef004a0df41ae85eb0bae15842f485d9066211b422c81b908f2093c3a1882b0bba0b844b4826d063a0abc16283e506760c84212836904ee0e04040405583de00941108055004a1504012810300f617a202ac025006a01b2012c02500972524021c03503a9009601a8025006e03fc0214037842e06740f784910a16121c26289710422150c144899903ae0d1c238806f006e0f2c124852f06ee055a021c949009600d40128217033a07bc248837d06ba01fc068830712d200e44cf826d0742100418b831b0642005c03c806b048a015402e80c100fa091c021825704d20eec0a584210ab606d2060c6eb08ee1bb203ec0c100fa11b43a1821f0d7901f635d807d0d8d030636a86d30d6a11642e3405d88ce1a7c34e869500ba1a4a03fc949006a009410b819d03de0df407180d1060e25a44cf831706360d1c1b4893105ca0f2a03cc079058201fa03cc6c505761afa025c035004a12440258689098a084416b404b806a009410b868b066207bc346835d0072267c13686830cce01ac15d837f0a2a145c27d894b056a0f9c340834505f6018432d402581fe009401a80c10096007435980350cfa252434886a700f20074237835d0812080c13782510966156428786af066206e44ca80e10d5101e60c6866a809703fc4cf804b006a009406081ef0202252410580790dea1a842c186d7063e1bcc1988663128607a203cc961062e25bc1058035018207bc1ae8133023a059c101817f081209bc259855709fe252c03c81870b02197c3644187927e115422c83cb06d21b1a0bfc6d500f61b4a0b3c67700f619d208ec5710d3e0c7c242805f02cd01ee198896a80f30d74127832d02fe123a025c99f006a15b4347856f0cce252433d820b00720c7c341826f00be1a02012c0ff00f2063400e80790d5a1acc1ae866b00f61a44012855d0a3a061c02540e188aa0c1203dc07b00f307bc1ae84c701a2082c0f689490072267c070806b01fe108c08e86ef08ce19cc03c82610da10476211811d032a06cc37a81910cc906ce101825e8323063c1f58191042a)) (q (ReplayFast.packedGroup 6 0x4a2061c365006d03060ae80c280470574011400f82ba003a05ec15d0241022e0ae808a816f05742fe40b582ba1402059c15d024501a60ae8068816305741da40a982ba24aa052c5b3006d015e0ae8056814705741f0409f82ba256a04ec15d09b502460ae83fe810f05c401b407b82d200da033c15d0249018e1fb803680c30574033403d82ba039201cc159006d00ce0308036803f1e54139801f002d00be1058044803f09cc053827f03da00d4097820d04da09344cf830707c20e3c06c401b80be0112000c03500020056115864a8003000411981ed006e018c30a4001809e00540008063005d00060f6801f006a036c000801b0276002a00dc01703da006c1f0843f011d006e000823303be005c22282dd03da0e340ad808d0311000600a8233002e07b44dd800101ea018c07e40158466077c00b81ed003626ec220814f01ee09b4005801f03de08cc00b8441006a053c22282dd07a6078400a81ed000203d40f6803704b6050c0d480fc803708cc0f081df002a027400b842903da08b4043801f00ce006c01c8135005e193c45988c710e605cc0cc80c7006600f201cc1ed003e08cc0ef8017007203ec00540158466005401781ed006a256c031888a802b07b401b8035046607bc0eb8133008225240a08015025e256c3cc83f1114900e602781ed133e09b4046830a80430054010803500710026004807a80ab002402a40818012024203fc009029901ce004829880db00242a2406b8012091202cc00901790116004831e8077002427940198012006201cc045007200ec0e080590c621d2c04081390e16080c4cf873a808b0164318874b001200e401d800702121d74022870b00be083a022c45906720f2420081ed006e038429c894b081e0f9407c879505b6111449f833f0a6e0ab4127813908d202d4103873b0aa61e1c286877704d6076c17b403b80b21e62010c045002a00d4105800900720094020803b000e11a4071831f00da1d4431b8789014a25844cf826d049e0c5c39f806b06d2092c0108203053604343bc406d8072010408082d6807711a43b0803b0e81011600a8045014600e4020807f013e055c076807913360104320856906ba07b401b845501520bdc32280b3028a01cc03683cf0a32074c287860d001501ce00482db06d20b8403940a3802a00e4022804100fe027c31386370c3a25342ac850f0146115422b824f05ee18ac30681d30c3d028e02086270c3a25342ac850f08d20cc423e407f814601fc30e40a3866225ac0ab409f886218fa022c0150146192c00a829d06b600e423481ed006e03cc07f8045028a0fac10f80cb0e0619641274045802a00e414e80f3016203fc214809f049e074c20880c1097a154c38380b70a1e0cf43068044816f0d6c28c83cf0cb21c0a058c04101fe1bfa051c03902020a7201dc485027d00e601c885703fa1e9201cc00900721e6c37485cf0076009c073823b0fa900ee01c879b00b204240e7802f0fc21ba43cd89cb105e26141278371107e002437481ed006e18341e3803b0a7e039c26f87d50162024440040398072052c0a3403981e603fc389820b0012167c32f40158072211c00a87828073046c08a811b01461df401c80090efa042440881cf0206093c048802f016d028e08d811901e603fc3bf8705013e093c004804108d2121409f802501221d5c39b80c1005e1c5204fc45705be0d6c19c81ed006e021c04f80f102ce11d41ba80d7055e028c062830d023a032c14b83ef0469046e361862d004a03b432341198852005a08ac84501fe1e02059c36701650446004857681eb03d40988440821b0c8418b82d88213068c02c4107820e067c08640fd806a010410e817881df00d409b40d9833a25240d081b48167194405940a191ee224c17588f081330da41ed82fe802f005c0f68037013207bc11f409983de026406c81bf03da00dc00b8231033a042405040d981fa011c06c801703da00d404c83b5006e0dac17e80ef01420c5c4b0810981e60cbc14240fd82da0262077c36b047d036604c81ed01b103a60048007041a14c40774017802e02641fd823303da00d406c892501d224440d4895b114903a601a81ed125605b4007838703a2068206cc0350241026604c801783da00d401b81ef002e106c1fd8231005e08cc48b8909031e064c0cb87d70c121f643ed87dd133e26843d3808d01b1018e07481ed006e058c0b2823300c623a2074c1ed006e072c119890902be23d4031c1e1035e018c12d409987f600d40f68037046208cc007895b01fa1854074811b00c606ac11e848303c602641e880df03a2002a07ec1ed006a00dc1fd823312b607bc0f0801f04b6018c46a888b10e6031c11f4063834a181c44d403981ce1f1a00ac02501da1f2a003c0070072005403180250b1d018e00380390686005201cc015003a159200ac007054d004622582c2800f08cc0f7803900c60e6c00380110716011c22f8015092a19fc087406381fa082407e80630212061408a8117030607b401b81130232046c045813b04ce08f408b8113022a071c0e188b1050222b207ec1ed006e045c08981150462042408d80fd0b5e162401280ed0b4504262d68587004a03b42d0406383da00dc03185bd07360e2c22f85bb022e044c22c890b11ee057c46b406380822524184401583da00dc08b8113002a) (q (ReplayFast.packedGroup 6 0x2c0028029018202a41c381dd04360322001c009000200f401a800b017a02c41b5800500520304054838700f2000c00a80330142077410d80688017001c0094009800a00d404f4007800a00040018079006a02e400384f702f9001e0038001007a00d405c8091094e12a40878005001e003400a8051096e01a422d801d0e1d001e000803d006a02e42538003002a01e403a88d702be01ba002c001007a122c03c8015006a0db400280b9050e129c003809103c6002449b801910d1001e0028001007a129c01a80b9001a017c2458079002a0d8c02c805b00ce24da002c001007a122c01a8079095602f4009400183de003400a8035000a005c000808b005202c400d8061013e00e417e80cf00810016005800507e60044006805f04fa00d4003802f01b5004601a800700f20834039400b800a0a4400680350172017c13e8003000e032c1188045014e004400580470132015c27180950919004603c817700290016009800d00be00d40038015017a0014020801a801b01e400a8035020e00dc05b806501aa02140108013051a0a4c1438949055600440318091007e0eac04480e90019008601b806502da00a4062401b800601e447b892502c2242a009c00300f21854308800300f2185430785248007000c03d400980f2005443580710356216a001c04b0012079400b816b050e0a4c14881e103ce0b34009801b00060be200dc00903ca079c0f0801303de0f52009c017050e0a4c1668291006a02e44ab80ad004100360c580248013002405d803503de14c423081e703be06340018055010a07bc03c8035000209f41b4805700ba12e2004c1df03c2004c0048053014601e41bd81ef006a001c006800104fa006c02b400d80f2005405f80108013004c0f08079002a0044027800903ce079401a8027013a0d8c05f800d015a0da417b8023011e0a0c01585268047055402440098046077c1368035009e02fc056800d06c6027400981e703ca07840f7800700f20054033804d001201dc1db803a8047004c0f0802180f20372009c16d0026012c01a80370162011c17f83690291004e0258035006e008401181e703ca077c063802d00da011c04280130146023c0d78283062200c2009c1ef00f200542208041002501ae03c807d00290016035800480f308cc025407781ae06ba036c19d037d012e02580c880d304ac07580d280a3252401a800703ba0aac0d0826d0036014403b405b806a025202cc03509c5015601b800712de2584036808101aa0c5c1718064803b007404b4039802a093c077845d08b601e43d1403186d200c2009c5b110e2004a010c153016500661aa807103562162001c00303de06f40ea80870191000e0de809b000e118417a802100aa07544bc812d001a000c01e8227043200e40528381003213240c18419015601640ce805b010602340614055804200dc0de846100fe001c0018027013e02fc02a80d6804306f406a8093004202dc01b82a0804306f4013809501aa14c405a846105c2001c057803d001e08cc02a827d00d2050405383eb0042219c484854b09220ddc1418433124102be0de80d5012600dc152408b806e005c05d8000810f03440bd407d922206a4452403391da224c0d488f6804b180c03e80330ba60094112403380fa00cc0f7801501fe180408085fe806700cc03e80250bee01f401980250216174a019c30f006601f6256812f0bf500b601680ae80e3217442f835480d30a740bf404180fa050422c817e802f01a401a8087002e003c0f780d90172037c0f08071034216340e4804103a208c41198035001603ec093808b0306033206fc233006a021c04f80b901bb004400a406983de00d4298806881b7015c04240d784fa015a066c12f0e16061c3cd407780ee0e4c13d406d92520adc03640c5818a00da01dc117007502d605a808680d301a404340979072025c1d640578042050201dc3e300ae00ec24d40bb806a02f2011c1510045025e41c80250edd006601a8007015a000c006809705ea0e0400c409b85e61182048c015094e12940084075917a224c0d588f680e300d40ee819d12920682037c8c7046e226a033c86510be069c435403f820a226a008c011119600fc489406391a2228c0d2890e80b706040e6403f83562272019c0eb09d9005601a8014800b00fc002803d006500160198005006a122c05e80b9095500fe089820b0035001611984cb0066016c16d8113000a00a4036803f01ba05bc0488278807f0b6c02d8337007d001603182930009018e03180710226026c0884063806600141a782db01520f641c283a90176110a002c03300de035c0028063019a0b9c03b807505b6044c1be809100ce06441c183a908861124073804480c70ebc033806281af044c038811080df038c03782db02a6110a037c06f00e2044c06d80e301c203941a88033017701dc03a80710226035c08880a901760e0c06f80e7896a109a072c2db006602c414a40e180e20f7c1ee80e081c702e403780710226036e08f80da81c30df41de81130221036e00c809b837606c404d401f913623f40d4890a802703843d080db003e00d4009879d020207bc3cf40e1803e009405340db81b60bbc3b640db8692007a06cc15d0485035e0ae817480630574018403783da00da026c15d0099032e0ae813c818f057416840c582ba) (ReplayFast.packedGroup 1 0x31292000401b80428007000401b80c8800300d40038009001602f4001800100f2005400f801b02c201aa000c001006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13817 : (runProg 6 (evenMask 217) (s13817,get4 s13817 0) p13817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h64 h70 h76 h78 h88 h92 h93 h94 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13817 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5580 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1589,Z2787,(R Z4766 u78 78)⟩,⟨⟨Z347,(R Z6883 u64 64),Z347,Z347⟩,(R Z1969 u6 6),(R (R Z3077 u28 28) u64 64),(R Z4983 u76 76)⟩,⟨⟨(R u16 Z791 16),(R Z7665 u88 88),(R u16 Z791 16),(R u16 Z791 16)⟩,(R u43 Z2210 43),Z3690,(R Z5063 u78 78)⟩,⟨Z1193,(R u49 Z2505 49),(R Z4114 u76 76),(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5667 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1613 93),Z2836,(R (R Z4906 u76 76) u78 78)⟩,⟨⟨Z472,(R Z7271 u64 64),Z472,Z472⟩,Z2032,(R (R Z3184 u30 30) u64 64),(R Z5001 u76 76)⟩,⟨⟨Z930,(R Z7845 u64 64),Z930,Z930⟩,(R u107 Z2239 107),Z3765,(R Z5092 u78 78)⟩,⟨Z1304,(R u49 Z2531 49),Z4190,(R Z5189 u78 78)⟩⟩,⟨⟨⟨Z179,(R Z5823 u112 112),Z179,Z179⟩,Z1754,(R Z2888 u88 88),(R Z4925 u76 76)⟩,⟨⟨(R u107 Z557 107),(R Z7426 u88 88),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2063,Z3292,(R Z5030 u76 76)⟩,⟨Z999,(R u45 Z2299 45),Z3863,(R Z5115 u78 78)⟩,⟨Z1360,Z2628,(R Z4572 u112 112),Z5273⟩⟩,⟨⟨⟨(R u70 Z289 70),(R Z6448 u64 64),(R u70 Z289 70),(R u70 Z289 70)⟩,Z1849,(R Z2995 u124 124),(R (R Z4961 u76 76) u112 112)⟩,⟨⟨(R Z774 u80 80),(R Z7566 u64 64),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u109 (R u107 Z2129 107) 109),Z3547,(R Z5046 u76 76)⟩,⟨Z1099,(R u45 Z2336 45),(R Z3976 u76 76),(R Z5136 u78 78)⟩,⟨(R u94 (R u93 Z1497 93) 94),(R u113 Z2720 113),(R Z4744 u76 76),(R Z5411 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5597,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1600 93),Z2807,Z4786⟩,⟨⟨(R u16 Z373 16),Z7198,(R u16 Z373 16),(R u16 Z373 16)⟩,(R u70 Z1982 70),(R u109 Z3134 109),(R Z4987 u76 76)⟩,⟨⟨(R u16 Z795 16),(R (R Z7684 u64 64) u88 88),(R u16 Z795 16),(R u16 Z795 16)⟩,(R u43 Z2222 43),Z3713,(R Z5067 u78 78)⟩,⟨(R Z1199 u88 88),(R u113 Z2509 113),(R Z4134 u78 78),(R Z5176 u78 78)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5698 u112 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1617,Z2840,(R (R Z4911 u76 76) u78 78)⟩,⟨⟨Z505,(R Z7292 u64 64),Z505,Z505⟩,Z2046,(R u94 Z3204 94),(R Z5015 u76 76)⟩,⟨Z934,(R u43 Z2243 43),Z3826,(R (R Z5097 u78 78) u112 112)⟩,⟨Z1317,(R u113 Z2552 113),(R Z4234 u112 112),(R Z5203 u112 112)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5853 u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1774,(R Z2892 u88 88),(R Z4930 u76 76)⟩,⟨⟨(R Z589 u28 28),Z7440,(R Z589 u28 28),(R Z589 u28 28)⟩,Z2067,(R (R Z3313 u112 112) u124 124),(R Z5034 u76 76)⟩,⟨Z1008,(R u45 Z2312 45),Z3873,(R Z5121 u78 78)⟩,⟨(R u92 Z1388 92),Z2651,(R (R Z4700 u112 112) u124 124),Z5288⟩⟩,⟨⟨⟨(R (R u70 Z299 70) u78 78),(R Z6710 u64 64),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,Z1885,(R u43 Z3005 43),(R Z4967 u76 76)⟩,⟨⟨(R u16 Z779 16),(R (R Z7577 u64 64) u88 88),(R u16 Z779 16),(R u16 Z779 16)⟩,Z2155,Z3575,(R (R Z5050 u76 76) u112 112)⟩,⟨(R u94 (R u70 Z1129 70) 94),(R u109 Z2360 109),(R Z4054 u76 76),(R Z5151 u78 78)⟩,⟨(R u93 Z1518 93),Z2748,(R (R Z4748 u76 76) u124 124),(R Z5449 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5627 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1605,Z2819,(R Z4863 u112 112)⟩,⟨⟨(R u1 Z414 1),Z7223,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u70 Z1988 70),(R u109 (R u93 Z3147 93) 109),(R Z4992 u76 76)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7729 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z2227 107),Z3722,(R Z5071 u78 78)⟩,⟨Z1210,(R u113 Z2513 113),(R Z4152 u78 78),(R Z5181 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5763 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 (R u92 Z1652 92) 94),Z2856,(R (R (R Z4916 u76 76) u78 78) u112 112)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z7407,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z2050,(R Z3234 u64 64),(R Z5019 u76 76)⟩,⟨Z986,(R u43 Z2248 43),Z3830,(R Z5101 u78 78)⟩,⟨(R u92 Z1335 92),(R u113 Z2556 113),Z4421,Z5239⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5864 u112 112),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R u43 Z1789 43),(R u113 Z2928 113),(R (R Z4934 u76 76) u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z7478 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2078,Z3339,(R Z5038 u76 76)⟩,⟨(R u92 Z1029 92),(R u109 Z2326 109),Z3878,(R Z5125 u78 78)⟩,⟨(R u92 Z1444 92),(R Z2675 u124 124),(R Z4708 u112 112),(R (R Z5304 u112 112) u124 124)⟩⟩,⟨⟨⟨Z331,Z6788,Z331,Z331⟩,(R u45 Z1892 45),(R u107 Z3037 107),(R (R Z4974 u76 76) u112 112)⟩,⟨⟨(R u16 Z783 16),(R Z7617 u64 64),(R u16 Z783 16),(R u16 Z783 16)⟩,Z2179,Z3619,(R (R Z5054 u76 76) u124 124)⟩,⟨(R u94 (R u70 Z1141 70) 94),(R u45 (R u43 Z2383 43) 45),(R Z4074 u76 76),(R Z5155 u78 78)⟩,⟨(R u94 (R u93 Z1550 93) 94),Z2754,(R Z4753 u78 78),(R (R Z5500 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5643 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1609 93),Z2823,(R Z4896 u112 112)⟩,⟨⟨(R u65 Z446 65),(R Z7236 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2017,(R Z3179 u64 64),(R (R Z4997 u76 76) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7816 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z2233 107),Z3760,(R (R Z5083 u78 78) u112 112)⟩,⟨Z1226,(R u113 Z2518 113),(R (R Z4170 u78 78) u112 112),(R (R Z5185 u78 78) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5780 u112 112) u124 124),Z141,Z141⟩,(R u113 (R u65 Z1720 65) 113),(R Z2866 u64 64),(R (R Z4920 u76 76) u78 78)⟩,⟨⟨(R u43 Z531 43),Z7415,(R u43 Z531 43),(R u43 Z531 43)⟩,Z2054,Z3260,(R Z5025 u76 76)⟩,⟨Z992,(R u43 Z2252 43),Z3859,(R Z5109 u78 78)⟩,⟨(R u94 (R u92 Z1346 92) 94),(R u49 Z2579 49),(R Z4496 u112 112),Z5269⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z6230 u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1838,Z2959,(R Z4952 u76 76)⟩,⟨⟨(R u16 Z732 16),(R Z7504 u88 88),(R u16 Z732 16),(R u16 Z732 16)⟩,Z2088,Z3460,(R (R Z5042 u76 76) u112 112)⟩,⟨(R u93 Z1070 93),(R u45 Z2331 45),Z3883,(R Z5131 u78 78)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R u113 Z2713 113),(R Z4739 u76 76),Z5344⟩⟩,⟨⟨⟨Z336,(R Z6805 u64 64),Z336,Z336⟩,(R u109 Z1930 109),(R Z3073 u64 64),(R Z4978 u76 76)⟩,⟨⟨(R u16 Z787 16),(R Z7635 u88 88),(R u16 Z787 16),(R u16 Z787 16)⟩,Z2203,Z3677,(R Z5058 u78 78)⟩,⟨Z1167,(R u109 (R u107 Z2419 107) 109),(R Z4100 u76 76),(R Z5163 u78 78)⟩,⟨Z1572,Z2782,(R Z4762 u78 78),(R Z5546 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5590,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1590,Z2795,(R Z4767 u78 78)⟩,⟨⟨Z348,(R Z7169 u64 64),Z348,Z348⟩,(R u70 Z1973 70),(R (R Z3078 u28 28) u64 64),(R Z4984 u76 76)⟩,⟨⟨(R u16 Z792 16),(R (R Z7666 u64 64) u88 88),(R u16 Z792 16),(R u16 Z792 16)⟩,(R u43 Z2211 43),Z3707,(R Z5064 u78 78)⟩,⟨(R Z1195 u88 88),(R u113 Z2506 113),(R Z4118 u76 76),(R Z5171 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5669 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1614 93),Z2837,(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z474,(R Z7282 u64 64),Z474,Z474⟩,Z2038,(R u94 Z3193 94),(R Z5012 u76 76)⟩,⟨⟨Z931,(R Z7848 u64 64),Z931,Z931⟩,(R u107 Z2240 107),Z3793,(R Z5093 u78 78)⟩,⟨Z1307,(R u113 Z2549 113),Z4198,(R (R Z5190 u78 78) u124 124)⟩⟩,⟨⟨⟨Z180,(R Z5828 u112 112),Z180,Z180⟩,Z1768,(R Z2889 u88 88),(R Z4927 u76 76)⟩,⟨⟨(R u107 Z558 107),(R Z7429 u88 88),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2064,Z3294,(R (R Z5031 u76 76) u112 112)⟩,⟨Z1001,(R u45 Z2300 45),Z3864,(R Z5118 u78 78)⟩,⟨Z1371,Z2645,(R Z4604 u112 112),(R Z5274 u124 124)⟩⟩,⟨⟨⟨(R (R u70 Z294 70) u78 78),(R (R Z6492 u64 64) u88 88),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,Z1850,(R Z2998 u124 124),(R Z4964 u76 76)⟩,⟨⟨(R Z775 u80 80),(R Z7567 u88 88),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u109 (R u107 Z2139 107) 109),Z3553,(R (R Z5047 u76 76) u112 112)⟩,⟨Z1102,(R u45 Z2337 45),(R Z3980 u78 78),(R Z5137 u78 78)⟩,⟨(R u94 (R u93 Z1498 93) 94),(R u113 Z2726 113),(R Z4745 u76 76),Z5435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5612 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1601 93),Z2815,Z4826⟩,⟨⟨(R u70 Z380 70),(R Z7201 u64 64),(R u70 Z380 70),(R u70 Z380 70)⟩,(R u70 Z1984 70),(R u109 (R u93 Z3141 93) 109),(R (R Z4988 u76 76) u124 124)⟩,⟨⟨(R u16 Z796 16),(R (R Z7687 u64 64) u88 88),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u43 Z2224 43),Z3715,(R (R Z5068 u78 78) u112 112)⟩,⟨Z1202,(R u113 Z2510 113),(R Z4138 u78 78),(R (R Z5178 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5699 u112 112) u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1618,Z2841,(R (R Z4912 u76 76) u78 78)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z7398,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z2047,Z3205,(R (R Z5016 u76 76) u112 112)⟩,⟨Z941,(R u43 Z2245 43),Z3827,(R Z5098 u78 78)⟩,⟨Z1327,(R u113 Z2553 113),(R Z4236 u112 112),(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5854 u112 112) u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1775,(R u49 Z2902 49),(R Z4931 u76 76)⟩,⟨⟨(R u45 Z622 45),(R Z7443 u64 64),(R u45 Z622 45),(R u45 Z622 45)⟩,Z2069,(R (R Z3315 u112 112) u124 124),(R Z5035 u76 76)⟩,⟨(R Z1014 u28 28),(R u109 Z2315 109),Z3874,(R (R Z5122 u78 78) u112 112)⟩,⟨(R u92 Z1389 92),Z2661,(R Z4702 u112 112),Z5291⟩⟩,⟨⟨⟨Z300,(R Z6712 u64 64),Z300,Z300⟩,Z1886,(R u43 Z3007 43),(R Z4969 u76 76)⟩,⟨⟨(R u16 Z780 16),Z7584,(R u16 Z780 16),(R u16 Z780 16)⟩,Z2175,Z3579,(R (R Z5051 u76 76) u124 124)⟩,⟨(R u70 Z1131 70),(R u109 Z2361 109),(R Z4056 u76 76),(R (R Z5152 u78 78) u112 112)⟩,⟨(R u94 (R u93 Z1546 93) 94),Z2749,(R Z4749 u76 76),(R Z5468 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5630,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1606,Z2820,(R Z4889 u112 112)⟩,⟨⟨(R u65 Z434 65),(R Z7226 u64 64),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u70 Z1989 70),(R u109 (R u93 Z3150 93) 109),(R Z4994 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7732 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2228 107),Z3733,(R Z5072 u78 78)⟩,⟨Z1214,(R u113 Z2515 113),(R Z4164 u78 78),(R Z5182 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5769 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u94 (R u92 Z1664 92) 94),Z2859,(R (R Z4917 u76 76) u78 78)⟩,⟨⟨Z512,(R Z7410 u64 64),Z512,Z512⟩,Z2051,(R Z3236 u64 64),(R Z5020 u76 76)⟩,⟨Z988,(R u43 Z2249 43),Z3831,(R Z5102 u78 78)⟩,⟨(R u92 Z1337 92),(R u113 Z2557 113),Z4423,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5866 u112 112) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u107 Z1815 107),(R u113 Z2937 113),(R Z4935 u76 76)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z7484,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2079,Z3353,(R (R Z5039 u76 76) u124 124)⟩,⟨(R u92 Z1030 92),(R u109 Z2327 109),Z3880,(R Z5126 u78 78)⟩,⟨(R u92 Z1450 92),(R Z2678 u124 124),(R (R Z4733 u76 76) u78 78),(R Z5305 u112 112)⟩⟩,⟨⟨⟨Z333,(R Z6792 u64 64),Z333,Z333⟩,(R u109 Z1918 109),(R u107 Z3041 107),(R Z4975 u76 76)⟩,⟨⟨(R u16 Z784 16),Z7628,(R u16 Z784 16),(R u16 Z784 16)⟩,Z2197,Z3620,(R (R Z5055 u76 76) u124 124)⟩,⟨Z1153,(R u45 (R u43 Z2393 43) 45),(R Z4084 u76 76),(R Z5156 u78 78)⟩,⟨(R u94 (R u93 Z1552 93) 94),Z2772,(R Z4755 u78 78),(R Z5501 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5644 u112 112) u124 124),Z35,Z35⟩,(R u93 Z1610 93),Z2828,(R Z4897 u112 112)⟩,⟨⟨Z455,(R (R Z7237 u64 64) u88 88),Z455,Z455⟩,Z2018,(R (R Z3180 u30 30) u64 64),(R Z4998 u76 76)⟩,⟨⟨Z894,(R Z7817 u64 64),Z894,Z894⟩,(R u107 Z2234 107),Z3761,(R Z5088 u78 78)⟩,⟨Z1254,(R u113 Z2519 113),(R (R Z4172 u78 78) u112 112),(R (R Z5186 u78 78) u112 112)⟩⟩,⟨⟨⟨Z161,(R Z5781 u112 112),Z161,Z161⟩,(R u113 (R u65 Z1723 65) 113),Z2867,(R Z4921 u76 76)⟩,⟨⟨(R u107 Z551 107),Z7421,(R u107 Z551 107),(R u107 Z551 107)⟩,Z2057,Z3261,(R (R Z5026 u76 76) u124 124)⟩,⟨Z993,(R u107 Z2270 107),Z3860,(R (R Z5110 u78 78) u112 112)⟩,⟨(R u92 Z1347 92),(R u113 Z2602 113),(R Z4502 u124 124),Z5270⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z6232 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1840,Z2962,(R Z4953 u76 76)⟩,⟨⟨Z750,(R Z7507 u88 88),Z750,Z750⟩,Z2091,Z3488,(R Z5043 u76 76)⟩,⟨Z1091,(R u45 Z2332 45),Z3884,(R Z5132 u78 78)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R u113 Z2714 113),(R Z4741 u76 76),(R Z5347 u112 112)⟩⟩,⟨⟨⟨Z340,(R Z6824 u88 88),Z340,Z340⟩,Z1939,(R (R Z3074 u28 28) u64 64),(R Z4979 u76 76)⟩,⟨⟨(R u16 Z788 16),(R Z7639 u88 88),(R u16 Z788 16),(R u16 Z788 16)⟩,Z2204,Z3680,(R Z5059 u78 78)⟩,⟨Z1186,(R u109 (R u107 Z2420 107) 109),(R (R Z4102 u76 76) u112 112),(R Z5166 u78 78)⟩,⟨Z1577,Z2784,(R (R Z4763 u78 78) u112 112),(R Z5561 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5593 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1591,Z2796,Z4774⟩,⟨⟨Z349,Z7189,Z349,Z349⟩,(R u70 Z1976 70),(R u45 Z3108 45),(R Z4985 u76 76)⟩,⟨⟨(R u16 Z793 16),(R (R Z7677 u64 64) u88 88),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u43 Z2212 43),Z3708,(R Z5065 u78 78)⟩,⟨(R Z1196 u88 88),(R u113 Z2507 113),(R Z4124 u78 78),(R Z5172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5682 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1615,Z2838,(R (R Z4908 u76 76) u78 78)⟩,⟨⟨Z475,(R Z7289 u64 64),Z475,Z475⟩,Z2043,(R u94 Z3199 94),(R Z5013 u76 76)⟩,⟨⟨Z932,(R Z7851 u64 64),Z932,Z932⟩,(R u107 Z2241 107),Z3794,(R Z5094 u78 78)⟩,⟨Z1315,(R u113 Z2550 113),Z4202,(R Z5192 u78 78)⟩⟩,⟨⟨⟨Z183,(R Z5830 u112 112),Z183,Z183⟩,Z1770,(R Z2890 u88 88),(R Z4928 u76 76)⟩,⟨⟨(R u16 Z566 16),(R Z7432 u88 88),(R u16 Z566 16),(R u16 Z566 16)⟩,Z2065,Z3299,(R Z5032 u76 76)⟩,⟨Z1002,(R u45 Z2309 45),Z3866,(R Z5119 u78 78)⟩,⟨(R Z1383 u28 28),Z2646,(R Z4656 u112 112),Z5276⟩⟩,⟨⟨⟨(R (R u70 Z297 70) u78 78),(R Z6532 u64 64),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,Z1853,Z2999,(R Z4965 u76 76)⟩,⟨⟨Z776,(R Z7570 u88 88),Z776,Z776⟩,(R u109 (R u107 Z2140 107) 109),Z3564,(R (R (R Z5048 u76 76) u112 112) u124 124)⟩,⟨Z1108,(R u45 Z2338 45),(R (R Z4050 u76 76) u78 78),(R Z5149 u78 78)⟩,⟨(R u94 (R u93 Z1500 93) 94),Z2734,(R (R Z4746 u76 76) u112 112),(R Z5438 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5617,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1602 93),Z2817,Z4830⟩,⟨⟨(R u70 Z383 70),Z7213,(R u70 Z383 70),(R u70 Z383 70)⟩,(R u70 Z1985 70),(R u109 Z3143 109),(R Z4989 u76 76)⟩,⟨⟨(R u16 Z797 16),(R Z7711 u64 64),(R u16 Z797 16),(R u16 Z797 16)⟩,(R u43 Z2225 43),Z3716,(R Z5069 u78 78)⟩,⟨Z1203,(R u113 Z2511 113),(R Z4140 u78 78),(R Z5179 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5700 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1625,Z2846,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z7399 u88 88),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z2048,Z3211,(R Z5017 u76 76)⟩,⟨Z967,(R u43 Z2246 43),Z3828,(R (R Z5099 u78 78) u124 124)⟩,⟨(R (R Z1330 u28 28) u30 30),(R u113 Z2554 113),(R Z4294 u112 112),Z5225⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5855 u112 112),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,Z1777,(R u113 Z2921 113),(R (R Z4932 u76 76) u112 112)⟩,⟨⟨(R u109 Z657 109),Z7464,(R u109 Z657 109),(R u109 Z657 109)⟩,Z2072,(R (R Z3316 u112 112) u124 124),(R Z5036 u76 76)⟩,⟨(R u92 Z1023 92),(R u109 Z2316 109),Z3875,(R Z5123 u78 78)⟩,⟨Z1412,Z2667,(R Z4704 u112 112),(R Z5298 u112 112)⟩⟩,⟨⟨⟨Z310,Z6779,Z310,Z310⟩,Z1887,(R u43 Z3009 43),(R Z4972 u76 76)⟩,⟨⟨(R u16 Z781 16),(R Z7587 u64 64),(R u16 Z781 16),(R u16 Z781 16)⟩,Z2176,Z3613,(R Z5052 u76 76)⟩,⟨(R u94 (R u70 Z1138 70) 94),(R u109 Z2363 109),(R Z4070 u76 76),(R Z5153 u78 78)⟩,⟨(R u94 (R u93 Z1547 93) 94),Z2750,(R Z4750 u76 76),(R Z5483 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5633 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1607,Z2821,(R Z4894 u112 112)⟩,⟨⟨(R u65 Z437 65),(R Z7230 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1990,(R u109 (R u93 Z3151 93) 109),(R Z4995 u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7811 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2229 107),Z3758,(R Z5080 u78 78)⟩,⟨Z1216,(R u113 Z2516 113),(R Z4166 u78 78),(R (R Z5183 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5774 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u49 (R u1 Z1688 1) 49),(R Z2862 u64 64),(R (R (R Z4918 u76 76) u78 78) u124 124)⟩,⟨⟨(R u43 Z519 43),(R Z7411 u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2052,Z3246,(R Z5022 u76 76)⟩,⟨Z989,(R u43 Z2250 43),Z3854,(R Z5105 u78 78)⟩,⟨(R u94 (R u92 Z1344 92) 94),(R u113 Z2558 113),(R Z4450 u112 112),Z5243⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5867 u112 112) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u107 Z1827 107),Z2946,(R Z4936 u76 76)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7485 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2085,Z3432,(R Z5040 u76 76)⟩,⟨(R u92 Z1035 92),(R u109 Z2328 109),Z3881,(R Z5128 u78 78)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R u113 Z2708 113),(R Z4734 u76 76),(R Z5306 u112 112)⟩⟩,⟨⟨⟨Z334,(R Z6794 u88 88),Z334,Z334⟩,(R u109 Z1924 109),(R u107 Z3042 107),(R (R Z4976 u76 76) u124 124)⟩,⟨⟨(R u16 Z785 16),(R Z7629 u64 64),(R u16 Z785 16),(R u16 Z785 16)⟩,Z2200,Z3633,(R Z5056 u76 76)⟩,⟨Z1157,(R u45 (R u43 Z2394 43) 45),(R Z4096 u76 76),(R Z5159 u78 78)⟩,⟨(R u94 (R u93 Z1554 93) 94),Z2773,(R Z4756 u78 78),(R Z5502 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5645 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1611 93),Z2831,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨Z459,(R Z7247 u64 64),Z459,Z459⟩,Z2020,(R (R Z3181 u30 30) u64 64),(R (R Z4999 u76 76) u124 124)⟩,⟨⟨Z907,(R Z7839 u64 64),Z907,Z907⟩,(R u107 Z2236 107),Z3762,(R Z5089 u78 78)⟩,⟨(R Z1279 u29 29),(R u113 Z2521 113),(R (R Z4180 u78 78) u124 124),(R (R Z5187 u78 78) u124 124)⟩⟩,⟨⟨⟨Z162,(R Z5782 u112 112),Z162,Z162⟩,Z1731,Z2871,(R Z4922 u76 76)⟩,⟨⟨(R u107 Z554 107),(R Z7422 u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,Z2058,Z3262,(R Z5027 u76 76)⟩,⟨Z995,(R u45 Z2297 45),Z3861,(R (R Z5112 u78 78) u124 124)⟩,⟨(R u92 Z1349 92),(R u113 Z2605 113),Z4506,Z5271⟩⟩,⟨⟨⟨(R u70 Z285 70),(R Z6346 u64 64),(R u70 Z285 70),(R u70 Z285 70)⟩,Z1841,Z2965,(R Z4954 u76 76)⟩,⟨⟨(R Z772 u80 80),(R (R Z7511 u64 64) u88 88),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2094,Z3496,(R (R Z5044 u76 76) u124 124)⟩,⟨Z1095,(R u45 Z2333 45),Z3885,(R (R Z5133 u78 78) u112 112)⟩,⟨(R u94 (R u93 Z1493 93) 94),(R u113 Z2718 113),(R Z4742 u76 76),Z5350⟩⟩,⟨⟨⟨Z343,(R (R Z6828 u64 64) u88 88),Z343,Z343⟩,Z1943,(R (R Z3075 u28 28) u64 64),(R Z4981 u76 76)⟩,⟨⟨(R u16 Z789 16),(R (R Z7642 u64 64) u88 88),(R u16 Z789 16),(R u16 Z789 16)⟩,Z2205,Z3684,(R Z5060 u78 78)⟩,⟨Z1187,(R u109 (R u107 Z2421 107) 109),(R (R Z4104 u76 76) u112 112),(R (R Z5167 u78 78) u112 112)⟩,⟨Z1579,Z2785,(R Z4764 u78 78),(R (R Z5578 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5594,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1592,Z2797,(R Z4779 u112 112)⟩,⟨⟨Z353,(R Z7190 u88 88),Z353,Z353⟩,(R u70 Z1979 70),(R u45 Z3113 45),(R (R Z4986 u76 76) u112 112)⟩,⟨⟨(R u16 Z794 16),(R Z7683 u88 88),(R u16 Z794 16),(R u16 Z794 16)⟩,(R u43 Z2213 43),Z3710,(R Z5066 u78 78)⟩,⟨(R Z1198 u88 88),(R u113 Z2508 113),(R Z4126 u78 78),(R (R Z5173 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z5693 u112 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1616,Z2839,(R (R Z4909 u76 76) u78 78)⟩,⟨⟨Z478,Z7290,Z478,Z478⟩,Z2044,(R u94 Z3202 94),(R Z5014 u76 76)⟩,⟨⟨Z933,(R Z7852 u64 64),Z933,Z933⟩,Z2242,Z3800,(R Z5095 u78 78)⟩,⟨Z1316,(R u113 Z2551 113),Z4214,Z5195⟩⟩,⟨⟨⟨Z186,(R Z5831 u112 112),Z186,Z186⟩,Z1772,(R Z2891 u88 88),(R Z4929 u76 76)⟩,⟨⟨(R u16 Z576 16),(R (R Z7433 u64 64) u88 88),(R u16 Z576 16),(R u16 Z576 16)⟩,Z2066,(R (R Z3311 u112 112) u124 124),(R (R Z5033 u76 76) u124 124)⟩,⟨Z1005,(R u45 Z2311 45),Z3868,(R Z5120 u78 78)⟩,⟨(R Z1385 u28 28),Z2648,(R Z4676 u112 112),(R Z5287 u112 112)⟩⟩,⟨⟨⟨(R (R u70 Z298 70) u78 78),(R Z6700 u64 64),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,Z1875,(R u43 Z3002 43),(R Z4966 u76 76)⟩,⟨⟨(R u16 Z778 16),(R Z7576 u88 88),(R u16 Z778 16),(R u16 Z778 16)⟩,(R u109 (R u107 Z2141 107) 109),Z3572,(R (R Z5049 u76 76) u112 112)⟩,⟨(R u70 Z1127 70),(R u45 Z2339 45),(R (R Z4052 u76 76) u78 78),(R Z5150 u78 78)⟩,⟨(R u94 (R u93 Z1501 93) 94),Z2742,(R Z4747 u76 76),Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5625,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1604,Z2818,(R Z4833 u112 112)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z7215 u88 88),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u70 Z1987 70),(R u109 Z3145 109),(R Z4990 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7722 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z2226 107),Z3719,(R (R Z5070 u78 78) u124 124)⟩,⟨Z1205,(R u113 Z2512 113),(R Z4150 u78 78),(R (R Z5180 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5701 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1647 u28 28) u30 30) u64 64),Z2847,(R (R Z4915 u76 76) u78 78)⟩,⟨⟨(R Z510 u78 78),Z7406,(R Z510 u78 78),(R Z510 u78 78)⟩,Z2049,(R Z3232 u64 64),(R (R Z5018 u76 76) u124 124)⟩,⟨Z985,(R u43 Z2247 43),Z3829,(R Z5100 u78 78)⟩,⟨(R u94 (R u92 Z1334 92) 94),(R u113 Z2555 113),(R Z4402 u112 112),Z5237⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5856 u112 112),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1780,(R u113 Z2924 113),(R Z4933 u76 76)⟩,⟨⟨(R u109 Z659 109),(R Z7467 u64 64),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2076,Z3337,(R (R Z5037 u76 76) u112 112)⟩,⟨(R u92 Z1024 92),(R u109 Z2317 109),Z3876,(R (R Z5124 u78 78) u124 124)⟩,⟨(R u92 Z1440 92),Z2673,(R Z4706 u112 112),(R Z5303 u112 112)⟩⟩,⟨⟨⟨Z328,(R Z6781 u88 88),Z328,Z328⟩,Z1889,(R u43 Z3018 43),(R Z4973 u76 76)⟩,⟨⟨(R u16 Z782 16),Z7608,(R u16 Z782 16),(R u16 Z782 16)⟩,Z2178,Z3614,(R Z5053 u76 76)⟩,⟨(R u70 Z1140 70),(R (R Z2381 u78 78) u112 112),(R Z4072 u76 76),(R (R Z5154 u78 78) u124 124)⟩,⟨(R u94 (R u93 Z1549 93) 94),Z2752,(R Z4751 u78 78),(R Z5499 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5638 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1608,Z2822,(R (R Z4895 u112 112) u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z7234 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2002,Z3158,(R Z4996 u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7814 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2230 107),Z3759,(R Z5082 u78 78)⟩,⟨Z1217,(R u113 Z2517 113),(R Z4168 u78 78),(R (R (R Z5184 u78 78) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5779 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u113 (R u65 Z1714 65) 113),(R Z2864 u64 64),(R (R Z4919 u76 76) u78 78)⟩,⟨⟨(R u43 Z522 43),Z7412,(R u43 Z522 43),(R u43 Z522 43)⟩,Z2053,Z3258,(R (R Z5024 u76 76) u112 112)⟩,⟨Z990,(R u43 Z2251 43),Z3858,(R Z5107 u78 78)⟩,⟨(R u94 (R u92 Z1345 92) 94),Z2574,(R Z4452 u112 112),Z5248⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5868 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u107 Z1828 107),Z2958,(R (R Z4947 u76 76) u112 112)⟩,⟨⟨Z724,(R Z7488 u64 64),Z724,Z724⟩,Z2087,Z3439,(R Z5041 u76 76)⟩,⟨(R Z1038 u88 88),(R u45 Z2330 45),Z3882,(R Z5130 u78 78)⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R u113 Z2712 113),(R Z4738 u76 76),Z5327⟩⟩,⟨⟨⟨Z335,Z6801,Z335,Z335⟩,(R u109 Z1925 109),(R u107 Z3044 107),(R Z4977 u76 76)⟩,⟨⟨(R u16 Z786 16),(R Z7632 u64 64),(R u16 Z786 16),(R u16 Z786 16)⟩,Z2202,Z3672,(R Z5057 u78 78)⟩,⟨Z1159,(R u45 (R u43 Z2395 43) 45),(R Z4098 u76 76),(R (R Z5160 u78 78) u112 112)⟩,⟨(R u94 (R Z1571 u78 78) 94),Z2776,(R Z4758 u78 78),(R Z5516 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z5646 u112 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u93 Z1612 93),Z2835,(R (R Z4905 u76 76) u78 78)⟩,⟨⟨Z471,Z7270,Z471,Z471⟩,Z2021,(R (R Z3182 u30 30) u64 64),(R Z5000 u76 76)⟩,⟨⟨Z923,(R Z7842 u64 64),Z923,Z923⟩,(R u107 Z2238 107),Z3763,(R Z5090 u78 78)⟩,⟨(R u93 Z1281 93),(R u49 Z2525 49),(R Z4186 u78 78),(R Z5188 u78 78)⟩⟩,⟨⟨⟨Z173,(R Z5810 u112 112),Z173,Z173⟩,Z1742,Z2872,(R Z4924 u76 76)⟩,⟨⟨(R u107 Z556 107),(R Z7423 u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2060,Z3263,(R Z5029 u76 76)⟩,⟨Z996,(R u45 Z2298 45),Z3862,(R Z5113 u78 78)⟩,⟨(R u94 Z1350 94),(R u113 Z2614 113),(R Z4570 u112 112),(R Z5272 u112 112)⟩⟩,⟨⟨⟨(R u70 Z286 70),(R Z6348 u64 64),(R u70 Z286 70),(R u70 Z286 70)⟩,Z1847,(R Z2994 u124 124),(R Z4956 u76 76)⟩,⟨⟨(R Z773 u80 80),(R Z7545 u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u45 (R u43 Z2103 43) 45),Z3512,(R Z5045 u76 76)⟩,⟨Z1096,(R u45 Z2335 45),Z3886,(R Z5134 u78 78)⟩,⟨(R u94 (R u93 Z1494 93) 94),(R u113 Z2719 113),(R Z4743 u76 76),(R Z5392 u112 112)⟩⟩,⟨⟨⟨Z346,(R Z6862 u64 64),Z346,Z346⟩,(R Z1967 u6 6),(R Z3076 u28 28),(R Z4982 u76 76)⟩,⟨⟨(R u16 Z790 16),(R Z7663 u88 88),(R u16 Z790 16),(R u16 Z790 16)⟩,Z2206,Z3686,(R Z5061 u78 78)⟩,⟨Z1190,(R Z2456 u64 64),(R (R Z4112 u76 76) u124 124),(R Z5168 u78 78)⟩,⟨Z1581,Z2786,(R (R Z4765 u78 78) u124 124),(R Z5579 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13817 ok13817)
