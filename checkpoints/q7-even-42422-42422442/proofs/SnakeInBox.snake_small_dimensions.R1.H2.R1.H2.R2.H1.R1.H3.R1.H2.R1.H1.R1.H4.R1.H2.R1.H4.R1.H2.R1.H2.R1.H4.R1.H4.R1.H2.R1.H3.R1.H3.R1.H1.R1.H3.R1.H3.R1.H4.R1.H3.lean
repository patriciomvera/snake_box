import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s24662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112156629106704) (lf 57349) (lf 57349)) (node (lf 11289650596080848748562) (lf 1098994317488193556) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 6510288981) (lf 9003074034455920082956) (lf 6510288981) (lf 6510288981)) (node (lf 139105067245805) (lf 9003074061943710777406) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 900803497552822404) (lf 86867861291036) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819341467) (lf 129756532932664) (lf 12819341467) (lf 12819341467)) (node (lf 1990887) (lf 8781587009179482718228) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 117108257235091) (lf 9372062969021915398174) (lf 117108257235091) (lf 117108257235091)) (node (lf 8412670170696942895236) (lf 6936723444023752441864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772246187) (lf 1062940778772758566) (lf 15772246187) (lf 15772246187)) (lf 3441009)) (node (node (lf 6509797401) (lf 950357387037261832) (lf 6509797401) (lf 6509797401)) (node (lf 100949364644900102929432590) (lf 7674584201973245181964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 9002857882564526833714) (lf 139104933028069) (lf 139104933028069)) (lf 139651063988320))) (node (node (node (lf 1335443) (lf 819738698689249304) (lf 1335443) (lf 1335443)) (node (lf 64325524299827) (lf 1098994318561935396) (lf 64325524299827) (lf 64325524299827)) (node (lf 1007709) (lf 846754799298215950) (lf 1007709) (lf 1007709)) (node (lf 115457138711704186634616894) (lf 9445831973799331790956) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1946296333) (lf 1144013269854748700) (lf 1946296333) (lf 1946296333)) (node (lf 1126004373065121946) (lf 1153044112770859068) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 7852564549) (lf 801730897383931940) (lf 7852564549) (lf 7852564549)) (lf 3195179)) (node (node (lf 12282175639) (lf 1144050653250650158) (lf 12282175639) (lf 12282175639)) (node (lf 114912455614601) (lf 936823494652919816) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735119) (lf 9445795906519405789222) (lf 8523735119) (lf 8523735119)) (lf 3375485)) (node (node (lf 15369281669) (lf 1062972116733624328) (lf 15369281669) (lf 15369281669)) (node (lf 5436465169) (lf 9445480640251838119948) (lf 5436465169) (lf 5436465169)) (node (lf 8121147447) (lf 1062953972912341048) (lf 8121147447) (lf 8121147447)) (lf 1143997876691730448))) (node (node (node (lf 11074084997) (lf 819738698689396760) (lf 11074084997) (lf 11074084997)) (node (lf 134702322573477) (lf 116009885696042) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956932425629850) (lf 7231862348601457147924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8658083937)) (node (node (lf 113810124955787) (lf 1144027563506122780) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823216672799) (lf 1153052361456877678) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449927719) (lf 7231970443788607258660) (lf 7449927719) (lf 7449927719)) (lf 3227973)) (node (node (lf 118757524684936) (lf 9298059833138968330294) (lf 118757524684936) (lf 118757524684936)) (node (lf 13893197963) (lf 8707800026287440527368) (lf 13893197963) (lf 13893197963)) (node (lf 8657952873) (lf 7010609518202224869418) (lf 8657952873) (lf 8657952873)) (lf 10939531280)) (node (node (lf 1351817) (lf 950367282910494732) (lf 1351817) (lf 1351817)) (node (lf 1744981) (lf 855760899175546892) (lf 1744981) (lf 1744981)) (node (lf 70926621024313) (lf 8707718990081450033212) (lf 70926621024313) (lf 70926621024313)) (lf 900806791724777488))) (node (node (node (lf 11208351879) (lf 927825092565123096) (lf 11208351879) (lf 11208351879)) (node (lf 855784546461073558) (lf 1153044111562899498) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1040479) (lf 9002812830075578630164) (lf 1040479) (lf 1040479)) (lf 3318163)) (node (node (lf 5435957257) (lf 9150395795362336374814) (lf 5435957257) (lf 5435957257)) (node (lf 565315) (lf 9445363544462503018504) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 9445777891021384646692) (lf 16712016101) (lf 16712016101)) (lf 3473761)) (node (node (lf 86441664369572064459407374) (lf 9372081009808703979598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 121510062301325) (lf 9002650696090946486284) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577880243) (lf 9445669807928862441514) (lf 16577880243) (lf 16577880243)) (lf 89620801650718)) (node (node (lf 4093943821) (lf 122605076414478) (lf 4093943821) (lf 4093943821)) (node (lf 103367511432038938879508502) (lf 7674701295563557027852) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2072827) (lf 8781695117560772362300) (lf 2072827) (lf 2072827)) (lf 819754091852234768)))) (node (node (node (node (lf 1106053) (lf 1135020364117164048) (lf 1106053) (lf 1106053)) (node (lf 12148170899) (lf 1004400584444756004) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 6272631653468280750094) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719037) (lf 8707800059272789360708) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2885804043) (lf 98959536537628) (lf 2885804043) (lf 2885804043)) (node (lf 12684976283) (lf 140751649374264) (lf 12684976283) (lf 12684976283)) (node (lf 1925315) (lf 9445831925420820168724) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 117110136316053) (lf 100062001020974) (lf 117110136316053) (lf 117110136316053)) (node (lf 15503794375) (lf 765686707202113544) (lf 15503794375) (lf 15503794375)) (node (lf 1024109) (lf 8560136018197622521894) (lf 1024109) (lf 1024109)) (lf 3178869)) (node (node (lf 303139) (lf 1004406080123928584) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 9002749775282748817420) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205941) (lf 9003074055346641010738) (lf 136905641205941) (lf 136905641205941)) (lf 83564762955792))) (node (node (node (lf 872488965) (lf 1134990677302804504) (lf 872488965) (lf 872488965)) (node (lf 33538930286629) (lf 950352991003951142) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810635) (lf 8560136005003482988558) (lf 1810635) (lf 1810635)) (lf 141304358887615)) (node (node (lf 9463480452) (lf 1135007169977434140) (lf 9463480452) (lf 9463480452)) (node (lf 4094074909) (lf 1062965523690389572) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 8781451909986754379812) (lf 16443580645) (lf 16443580645)) (lf 3326259)) (node (node (lf 12282224791) (lf 9150485879449511854132) (lf 12282224791) (lf 12282224791)) (node (lf 128107668971721) (lf 7674692286165279014920) (lf 128107668971721) (lf 128107668971721)) (node (lf 110621361574202983892762670) (lf 7010564482205951082538) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3473789)) (node (node (lf 10847144912193109418018) (lf 950340894631034892) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6510223433) (lf 7010528436916257636364) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 1062957271447273528) (lf 16712130791) (lf 16712130791)) (lf 100059182235664))) (node (node (node (lf 13221601413) (lf 810731502253277208) (lf 13221601413) (lf 13221601413)) (node (lf 134702859460757) (lf 950363986388828202) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402717) (lf 9002749779680795328532) (lf 8389402717) (lf 8389402717)) (lf 8658034785)) (node (node (lf 113260302033034) (lf 138546787385372) (lf 113260302033034) (lf 113260302033034)) (node (lf 1564831) (lf 5460866824533992112136) (lf 1564831) (lf 1564831)) (node (lf 16577847527) (lf 8781496945983028166692) (lf 16577847527) (lf 16577847527)) (lf 3424585)) (node (node (lf 10671579283) (lf 1135007169977778230) (lf 10671579283) (lf 10671579283)) (node (lf 44535388872717) (lf 8707908112678497615880) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 8707709972986590625834) (lf 7315726417) (lf 7315726417)) (lf 107212585041944)) (node (node (lf 127554490237064) (lf 1044957718492545036) (lf 127554490237064) (lf 127554490237064)) (node (lf 134704738771141) (lf 1062926485121597452) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303956185305) (lf 7674728343549600366652) (lf 141303956185305) (lf 141303956185305)) (lf 86867861291024))) (node (node (node (lf 1122313) (lf 1134990677303361560) (lf 1122313) (lf 1122313)) (node (lf 1107989974220062870) (lf 950367285460631602) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826975) (lf 936830091722686484) (lf 1826975) (lf 1826975)) (lf 3211529)) (node (node (lf 12013723795) (lf 918821191845249054) (lf 12013723795) (lf 12013723795)) (node (lf 46734412161093) (lf 8707502788712033533960) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 9445831934216913190948) (lf 1925227) (lf 1925227)) (lf 3195235)) (node (node (lf 999886538786652302) (lf 1144050653250650208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 130306960629901) (lf 8559955859918876213260) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528306159669) (lf 8781713122063677227050) (lf 66528306159669) (lf 66528306159669)) (lf 1144021518340046878)) (node (node (lf 34637770743847) (lf 1004417075643023374) (lf 34637770743847) (lf 34637770743847)) (node (lf 2023641) (lf 9002866868873060663308) (lf 2023641) (lf 2023641)) (node (lf 2056435) (lf 9003074060844199149628) (lf 2056435) (lf 2056435)) (lf 1135006070465789968)))) (node (node (node (node (lf 1597573) (lf 138546787385360) (lf 1597573) (lf 1597573)) (node (lf 8929043885775664726162) (lf 1004406082002976804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901657) (lf 6272640660667535507470) (lf 8120901657) (lf 8120901657)) (node (lf 139104664395965) (lf 9445831951809099235396) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13624254603) (lf 6442827804) (lf 13624254603) (lf 13624254603)) (node (lf 16845889715) (lf 950373883201585212) (lf 16845889715) (lf 16845889715)) (node (lf 1876069) (lf 765702100364902436) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 954862087250813074) (lf 113256140750894) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 57729259987013) (lf 7674611221371986198536) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590605) (lf 9445579733737291612198) (lf 139104127590605) (lf 139104127590605)) (lf 3252619)) (node (node (lf 1351843) (lf 1004410478170505224) (lf 1351843) (lf 1351843)) (node (lf 8781650092566125297806) (lf 6936723446222775697420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298276040563618513108) (lf 882808885621522488) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 819738698689216528))) (node (node (node (lf 1409392645) (lf 6715326495137909162008) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 950362886608748582) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 9445579720543152078862) (lf 2056415) (lf 2056415)) (lf 9445881521099197104318)) (node (node (lf 13691363460) (lf 954873077803057180) (lf 13691363460) (lf 13691363460)) (node (lf 1423205656064065564) (lf 1062977070374420584) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 15906676933) (lf 855774093315080228) (lf 15906676933) (lf 15906676933)) (lf 3277113)) (node (node (lf 3825410069) (lf 954862083492184116) (lf 3825410069) (lf 3825410069)) (node (lf 8560226109437932765320) (lf 9002857859474782650376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139654017663206) (lf 855777391849963562) (lf 139654017663206) (lf 139654017663206)) (lf 3408255)) (node (node (lf 15503646887) (lf 950352989259120652) (lf 15503646887) (lf 15503646887)) (node (lf 14027440332) (lf 8707628891700623392780) (lf 14027440332) (lf 14027440332)) (node (lf 17114783975) (lf 1062977062656868408) (lf 17114783975) (lf 17114783975)) (lf 116553869918224))) (node (node (node (lf 7231862348606289805445) (lf 7527091320773662916632) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1098981675319459988) (lf 1044951123436044330) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241755165) (lf 765693304271880212) (lf 6241755165) (lf 6241755165)) (lf 17249050873)) (node (node (lf 1140973581) (lf 1144052852273938460) (lf 1140973581) (lf 1140973581)) (node (lf 17114325151) (lf 630578718380752904) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 8781505953182282924068) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 1269899) (lf 918844281589432392) (lf 1269899) (lf 1269899)) (node (lf 130306155323595) (lf 9445831918823750402056) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657395038999380048) (lf 7674701312056231444522) (lf 1657395038999380048) (lf 1657395038999380048)) (lf 13086605340)) (node (node (lf 15771984011) (lf 1098994316951322636) (lf 15771984011) (lf 15771984011)) (node (lf 134704470204565) (lf 7010609501709550452748) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521933528) (lf 9002893916859104002108) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 100059182383120))) (node (node (node (lf 9740205143286557491204) (lf 9372080980121890029592) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524279119897) (lf 1099000916571226162) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 7674692292762348781588) (lf 942183) (lf 942183)) (lf 3195149)) (node (node (lf 29139004497941) (lf 9371873817837565493278) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747322053) (lf 8707529810309797806088) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 7674611237864660615206) (lf 16040960235) (lf 16040960235)) (lf 3211625)) (node (node (lf 8191210140077751713934) (lf 1004379691844468744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8707854109071898132620) (lf 9445399575458545303564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528305913909) (lf 936846584397103154) (lf 66528305913909) (lf 66528305913909)) (lf 98966986031156)) (node (node (lf 61027123585067) (lf 1153044109683851278) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728663) (lf 9002893890470824935436) (lf 1728663) (lf 1728663)) (node (lf 70926889492541) (lf 9445831947411052724284) (lf 70926889492541) (lf 70926889492541)) (lf 1135007169977434128)))) (node (node (node (node (lf 1597575) (lf 1144052852273938448) (lf 1597575) (lf 1597575)) (node (lf 31339638579221) (lf 1004417077119418404) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885001) (lf 6936741461720796839950) (lf 16711885001) (lf 16711885001)) (node (lf 9335178535360133824700) (lf 8781713156148537688168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11476885643) (lf 918833285130780700) (lf 11476885643) (lf 11476885643)) (node (lf 16845791403) (lf 1071972722408276028) (lf 16845791403) (lf 16845791403)) (node (lf 7047258149) (lf 8560054952304818077732) (lf 7047258149) (lf 7047258149)) (lf 3260711)) (node (node (lf 3691241495) (lf 136347495694382) (lf 3691241495) (lf 3691241495)) (node (lf 57729259970569) (lf 9445498652451324379144) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554371817676) (lf 8707800042780114944038) (lf 138554371817676) (lf 138554371817676)) (lf 3449251)) (node (node (lf 1351717) (lf 1004417075240370184) (lf 1351717) (lf 1351717)) (node (lf 5436465229) (lf 8560036924712169029644) (lf 5436465229) (lf 5436465229)) (node (lf 9298262528114529304756) (lf 1071960072789655608) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 954846689523597328))) (node (node (node (lf 4630683653) (lf 711652310450946072) (lf 4630683653) (lf 4630683653)) (node (lf 64325524299797) (lf 1062965521677123622) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728667) (lf 6567779561946705330196) (lf 1728667) (lf 1728667)) (lf 8658083965)) (node (node (lf 43433863553039) (lf 1117004865827602460) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091061) (lf 1071986467847127148) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 1071946878650089508) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 84122707067016) (lf 9298276004821570879540) (lf 84122707067016) (lf 84122707067016)) (node (lf 5302231115) (lf 7674728314962298044424) (lf 5302231115) (lf 5302231115)) (node (lf 1144045712696983758) (lf 1062942977796014122) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13086457872)) (node (node (lf 1368229) (lf 122604942196748) (lf 1368229) (lf 1368229)) (node (lf 1745107) (lf 6936777489418304241676) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 1153055653616320568) (lf 2039929) (lf 2039929)) (lf 139646432673808))) (node (node (node (lf 2617368583) (lf 7527172385566955733016) (lf 2617368583) (lf 2617368583)) (node (lf 34638441930791) (lf 1071972721200316458) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353229) (lf 9445498659048394145812) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 5435957263) (lf 1144001175226794014) (lf 5435957263) (lf 5435957263)) (node (lf 1564861) (lf 7674476113383164837896) (lf 1564861) (lf 1564861)) (node (lf 13282196222757368004680) (lf 8781587017975575740452) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424599)) (node (node (lf 33537050976269) (lf 1135019264605683788) (lf 33537050976269) (lf 33537050976269)) (node (lf 121510062301381) (lf 639588116658765836) (lf 121510062301381) (lf 121510062301381)) (node (lf 8255348851) (lf 9002866885365735079978) (lf 8255348851) (lf 8255348851)) (lf 138551552344092)) (node (node (lf 7315218469) (lf 1004392886386851854) (lf 7315218469) (lf 7315218469)) (node (lf 9002984002601856041108) (lf 8707709956493916209164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523849851) (lf 8781587031169715273788) (lf 8523849851) (lf 8523849851)) (lf 6442827792))) (node (node (node (lf 110511187370119) (lf 900806791724777500) (lf 110511187370119) (lf 110511187370119)) (node (lf 1405189058262908952) (lf 116011227922488) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925349) (lf 9445579723841686962196) (lf 1925349) (lf 1925349)) (lf 3195157)) (node (node (lf 83417800140907063963435012) (lf 1116979577060327454) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 125908377247941) (lf 7674584199774221926408) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846282987) (lf 9002776811174164250662) (lf 16846282987) (lf 16846282987)) (lf 3162479)) (node (node (lf 2080579601) (lf 950350789967396872) (lf 2080579601) (lf 2080579601)) (node (lf 61028331806735) (lf 738667308461096972) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104933028083) (lf 1153019369732112434) (lf 139104933028083) (lf 139104933028083)) (lf 1135007172595253302)) (node (node (lf 61026049777679) (lf 950362885400789012) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023623) (lf 8707908114877520871436) (lf 2023623) (lf 2023623)) (node (lf 114852675792889672658288700) (lf 8707800055974254477374) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 109957605818384))))) (node (node (node (node (node (lf 90119) (lf 1117004865827602448) (lf 90119) (lf 90119)) (node (lf 11289920813158069854242) (lf 1153037513016737812) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 5973385289) (lf 9445795892225754628108) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245757) (lf 9445795919713545322558) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1138699) (lf 1116979577059786780) (lf 1138699) (lf 1138699)) (node (lf 12685041835) (lf 129757338239032) (lf 12685041835) (lf 12685041835)) (node (lf 1892547) (lf 9003074038853966594068) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 117110136283283) (lf 9372080983420424912926) (lf 117110136283283) (lf 117110136283283)) (node (lf 8412670172895966150788) (lf 7674593206973476683784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 7010609516003201613862) (lf 1941613) (lf 1941613)) (lf 3457393)) (node (node (lf 6509797393) (lf 116007603994632) (lf 6509797393) (lf 6509797393)) (node (lf 114912858300559) (lf 8560027917512914272268) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028053) (lf 9445579740334361378866) (lf 139104933028053) (lf 139104933028053)) (lf 1135043458626453624))) (node (node (node (lf 1597587) (lf 918817891967795224) (lf 1597587) (lf 1597587)) (node (lf 29140480991253) (lf 1099000915631702052) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007691) (lf 1062927584633225230) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186097745982) (lf 9445831974898843418734) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 5167521805) (lf 900819985864507420) (lf 5167521805) (lf 5167521805)) (node (lf 1126003272882405530) (lf 1044951124778221630) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7852564517) (lf 6936777502612443775012) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 10671546515) (lf 1144052852273938478) (lf 10671546515) (lf 10671546515)) (node (lf 128107132035269) (lf 1062924286098341896) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 9003083055948826001446) (lf 8523735087) (lf 8523735087)) (lf 3391869)) (node (node (lf 1026919682161262724) (lf 1098994316682887176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436448841) (lf 6567806579146423091212) (lf 5436448841) (lf 5436448841)) (node (lf 8523800631) (lf 1098982770468175928) (lf 8523800631) (lf 8523800631)) (lf 86863432089616))) (node (node (node (lf 13221568645) (lf 83569326538776) (lf 13221568645) (lf 13221568645)) (node (lf 134702322573461) (lf 122606955462698) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 7674584206371291693076) (lf 1810525) (lf 1810525)) (lf 8658067577)) (node (node (lf 113810124955783) (lf 116554675683356) (lf 113810124955783) (lf 113810124955783)) (node (lf 69823216607263) (lf 1153055659186454644) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040927463) (lf 7674692301558441803812) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 118757524668552) (lf 918834385984782390) (lf 118757524668552) (lf 118757524668552)) (node (lf 8634004080183119200394) (lf 8781587002582412951560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449944145) (lf 7231970447087142141994) (lf 7449944145) (lf 7449944145)) (lf 13087014928)) (node (node (lf 1908901) (lf 950373879980359692) (lf 1908901) (lf 1908901)) (node (lf 64327135043605) (lf 882782497342423052) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943320) (lf 8781505966376422457404) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 918821190502694928))) (node (node (node (lf 13355835527) (lf 954846690329395224) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161190) (lf 116010422566962) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778271) (lf 9445534687845413175316) (lf 778271) (lf 778271)) (lf 3350935)) (node (node (lf 3422724115) (lf 9297969747952281223198) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 6272532570977943535624) (lf 1614019) (lf 1614019)) (node (lf 15638241481) (lf 8781713118765142343716) (lf 15638241481) (lf 15638241481)) (lf 3490145)) (node (node (lf 87421577519247) (lf 1117009263874277460) (lf 87421577519247) (lf 87421577519247)) (node (lf 130306155323533) (lf 6051198665889813790732) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846315699) (lf 8707908131370195288106) (lf 16846315699) (lf 16846315699)) (lf 107212987695134)) (node (node (lf 7315365925) (lf 950362884998135822) (lf 7315365925) (lf 7315365925)) (node (lf 1777875) (lf 8560145011103226118156) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 9003056046445689634876) (lf 17114816755) (lf 17114816755)) (lf 927840484519739408)))) (node (node (node (node (lf 1138821) (lf 116554675683344) (lf 1138821) (lf 1138821)) (node (lf 16308936883) (lf 116009483042852) (lf 16308936883) (lf 16308936883)) (node (lf 8120967257) (lf 6936714440123032567822) (lf 8120967257) (lf 8120967257)) (node (lf 141304224653533) (lf 9003074065242245660740) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9597722763) (lf 100059182383132) (lf 9597722763) (lf 9597722763)) (node (lf 16845873323) (lf 140752454680632) (lf 16845873323) (lf 16845873323)) (node (lf 1925283) (lf 747687701855387684) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 117110136283269) (lf 927851479636181038) (lf 117110136283269) (lf 117110136283269)) (node (lf 15503843527) (lf 6936741458422261956616) (lf 15503843527) (lf 15503843527)) (node (lf 893005) (lf 8707709970787567370278) (lf 893005) (lf 893005)) (lf 3195253)) (node (node (lf 319523) (lf 950363984107126792) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 9445471633052583362572) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641074869) (lf 9445795913116475555890) (lf 136905641074869) (lf 136905641074869)) (lf 711652306021711888))) (node (node (node (lf 1409359877) (lf 1143997876691763224) (lf 1409359877) (lf 1409359877)) (node (lf 33538930286613) (lf 1004396186532397094) (lf 33538930286613) (lf 33538930286613)) (node (lf 2056413) (lf 8707709957593427836942) (lf 2056413) (lf 2056413)) (lf 140204578824383)) (node (node (lf 112159649513604) (lf 1144014369366392860) (lf 112159649513604) (lf 112159649513604)) (node (lf 8389107765) (lf 1044957723055947856) (lf 8389107765) (lf 8389107765)) (node (lf 15638241477) (lf 9002812838871671652388) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 12282159239) (lf 918833286473154612) (lf 12282159239) (lf 12282159239)) (node (lf 128107132035209) (lf 8560136001704948105224) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485263) (lf 8707664936990316838954) (lf 140203773485263) (lf 140203773485263)) (lf 3506557)) (node (node (lf 10847144907794593103878) (lf 1004392886252634124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416017) (lf 7231889365801174908940) (lf 5436416017) (lf 5436416017)) (node (lf 16712130743) (lf 1153029265336860728) (lf 16712130743) (lf 16712130743)) (lf 109955994845200))) (node (node (node (lf 11074183301) (lf 9150395792063801491480) (lf 11074183301) (lf 11074183301)) (node (lf 134702322458773) (lf 1004407181917274154) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 9445471637450629873684) (lf 6510321693) (lf 6510321693)) (lf 141304359002361)) (node (node (lf 113260302033030) (lf 139646433230876) (lf 113260302033030) (lf 113260302033030)) (node (lf 2089151) (lf 6051162634893771505672) (lf 2089151) (lf 2089151)) (node (lf 16040911047) (lf 9002857874867945439268) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 10671579275) (lf 1144014369366736950) (lf 10671579275) (lf 10671579275)) (node (lf 59928820162573) (lf 8781713103371979554824) (lf 59928820162573) (lf 59928820162573)) (node (lf 8657936465) (lf 8781496949281563050026) (lf 8657936465) (lf 8657936465)) (lf 1135014318682636312)) (node (node (lf 1400875) (lf 1062965519932293132) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 1071933684510556172) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854497302812360920) (lf 8560172059089269456956) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1116979577059786768))) (node (node (node (lf 40133852274697) (lf 1143997876692320280) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772813337) (lf 1044951123972915250) (lf 31339772813337) (lf 31339772813337)) (node (lf 8657838161) (lf 1062930883168108564) (lf 8657838161) (lf 8657838161)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 9298077834343338311710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681079912863791333380) (lf 6272559592575707807752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 765703199876530214) (lf 7449976939) (lf 7449976939)) (lf 3309923)) (node (node (lf 999903581552459926) (lf 1144052852273938528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8707854109071898132676) (lf 8707529812508821061644) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 64329148440629) (lf 9445795908718429044778) (lf 64329148440629) (lf 64329148440629)) (lf 10939531310)) (node (node (lf 25841409253391) (lf 1044957718626762766) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777815) (lf 7674728317161321299980) (lf 1777815) (lf 1777815)) (node (lf 2056427) (lf 9445795918614033694780) (lf 2056427) (lf 2056427)) (lf 918834384642424848)))) (node (node (node (node (lf 1138823) (lf 139646433230864) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 950363985986175012) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 6936723447322287325198) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345131196) (lf 9445777915210640457808) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10403045515) (lf 136347495284764) (lf 10403045515) (lf 10403045515)) (node (lf 12819194011) (lf 1044951124644003900) (lf 12819194011) (lf 12819194011)) (node (lf 7315726437) (lf 6936741473815424745508) (lf 7315726437) (lf 7315726437)) (lf 3162407)) (node (node (lf 7822230218758660702340) (lf 1135020364117164078) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 57729796874309) (lf 8560054936911655288840) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135037413930598604) (lf 8707718977986822127654) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3375481)) (node (node (lf 1368227) (lf 936823494854443016) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125265038) (lf 7010510422517748121612) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298276040563618513076) (lf 936852081955274808) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 900803493189845008))) (node (node (node (lf 2483134469) (lf 7379409281792660979736) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864341) (lf 1004406082137194534) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 8781505941087655018510) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 1171471) (lf 109957605818396) (lf 1171471) (lf 1171471)) (node (lf 1548469) (lf 1071984269629177960) (lf 1548469) (lf 1548469)) (node (lf 15906676901) (lf 936838887815708708) (lf 15906676901) (lf 15906676901)) (lf 3309881)) (node (node (lf 31337759285257) (lf 1116991671688233012) (lf 31337759285257) (lf 31337759285257)) (node (lf 8560262138234951729288) (lf 9445579717244617195528) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407344877774) (lf 882798990016839722) (lf 131407344877774) (lf 131407344877774)) (lf 3441023)) (node (node (lf 15503515783) (lf 950357387305697292) (lf 15503515783) (lf 15503515783)) (node (lf 14027440328) (lf 8781415867995595816972) (lf 14027440328) (lf 14027440328)) (node (lf 17114783927) (lf 1071986461069115448) (lf 17114783927) (lf 17114783927)) (lf 6442680336))) (node (node (node (lf 1105927) (lf 819738701508034584) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 1044957720505810986) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 6936741465019331723284) (lf 8389369885) (lf 8389369885)) (lf 141304291885304)) (node (node (lf 44531361898509) (lf 927828389891784734) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819292319) (lf 6936606350433440595976) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266164902) (lf 9445588739837034741796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749)) (node (node (lf 1946329101) (lf 954873078608461896) (lf 1946329101) (lf 1946329101)) (node (lf 114912724082829) (lf 6051171644292049518604) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657395038999347280) (lf 8560145027595900534826) (lf 1657395038999347280) (lf 1657395038999347280)) (lf 98966985670684)) (node (node (lf 128654337392778) (lf 1153037512479866892) (lf 128654337392778) (lf 128654337392778)) (node (lf 9003002018649834406084) (lf 7231970430594467725324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058410315186392) (lf 9445615774628938547260) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 109955994992656))) (node (node (node (lf 9740205143287027277830) (lf 86864505847836) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1405154423445291032) (lf 1153044112099770418) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 942147) (lf 8707709960891962720276) (lf 942147) (lf 942147)) (lf 3244301)) (node (node (lf 46731190542357) (lf 954849988864278558) (lf 46731190542357) (lf 46731190542357)) (node (lf 112713432342661) (lf 9445399573259522048008) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846266603) (lf 8560054953404329705510) (lf 16846266603) (lf 16846266603)) (lf 3260777)) (node (node (lf 2080612377) (lf 1004380791356112904) (lf 2080612377) (lf 2080612377)) (node (lf 8707854107422429315212) (lf 6125057699778824273932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 1062947375842525234) (lf 68727329169461) (lf 68727329169461)) (lf 107214464090164)) (node (node (lf 61026049810447) (lf 950350790772703252) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827015) (lf 9445615748240659480588) (lf 1827015) (lf 1827015)) (node (lf 68727329366077) (lf 7674728344649111994430) (lf 68727329366077) (lf 68727329366077)) (lf 1144014369366392848)))) (node (node (node (node (lf 1204363) (lf 711652306021744664) (lf 1204363) (lf 1204363)) (node (lf 64325255864371) (lf 1062965521542905892) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564270233) (lf 8560054940210190172174) (lf 14564270233) (lf 14564270233)) (node (lf 9445872510601273245884) (lf 9003074085033454960744) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 13624500363) (lf 98962489376796) (lf 13624500363) (lf 13624500363)) (node (lf 855787295240175770) (lf 1071979319478042684) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7852630117) (lf 8707628904894762926116) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 10268893331) (lf 138546787385390) (lf 10268893331) (lf 10268893331)) (node (lf 57729796874249) (lf 6936777487219280986120) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 9002947947960004640806) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506553)) (node (node (lf 10773348927598900822020) (lf 1044951121154342920) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 53331750412361) (lf 8707610877302113878028) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298276040562678857908) (lf 1098981670956531768) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 83569326358544))) (node (node (node (lf 4630814725) (lf 9150296712871999160344) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 1071979318001647654) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 738671706507608084) (lf 2056395) (lf 2056395)) (lf 70927023841377)) (node (node (lf 43433863667727) (lf 1144026463994478620) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 1099008065611399276) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 1098968476816965668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3547567)) (node (node (lf 972861642219094152) (lf 9372062981116543303732) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893214411) (lf 8781532959386884407304) (lf 13893214411) (lf 13893214411)) (node (lf 7449976937) (lf 1071950177184972842) (lf 7449976937) (lf 7449976937)) (lf 89620801110032)) (node (node (lf 15637733541) (lf 950362884863918092) (lf 15637733541) (lf 15637733541)) (node (lf 1728707) (lf 8707664920497642422284) (lf 1728707) (lf 1728707)) (node (lf 70926621122665) (lf 7231979464182001549372) (lf 70926621122665) (lf 70926621122665)) (lf 86864505847824))) (node (node (node (lf 9597689991) (lf 900803494800850968) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 1071979318270083114) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553297895628) (lf 801722101290909716) (lf 138553297895628) (lf 138553297895628)) (lf 3252619)) (node (node (lf 1140957193) (lf 6715425577628246376478) (lf 1140957193) (lf 1140957193)) (node (lf 2105535) (lf 8559919828922833928200) (lf 2105535) (lf 2105535)) (node (lf 136904835915977) (lf 9445669804630327558180) (lf 136904835915977) (lf 136904835915977)) (lf 3318163)) (node (node (lf 85837127663780156267462668) (lf 9371900865823608832078) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 130306155323589) (lf 6936615359831718608908) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679219) (lf 9002893906963499352106) (lf 7852679219) (lf 7852679219)) (lf 139648916504604)) (node (node (lf 4093992973) (lf 1004393985898496014) (lf 4093992973) (lf 4093992973)) (node (lf 9003002017000365523092) (lf 8781496932788888633356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114833147) (lf 9002947960054632546364) (lf 17114833147) (lf 17114833147)) (lf 136347495284752))) (node (node (node (lf 10268778629) (lf 918821190502694940) (lf 10268778629) (lf 10268778629)) (node (lf 1405189058262892568) (lf 116011630624824) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1990885) (lf 8781505944386189901844) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 83418980840614172431630340) (lf 1134993975838244894) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 117111747289221) (lf 8707601867903835865096) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943819) (lf 9445498668943998795814) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 6509813785) (lf 1004393985495842824) (lf 6509813785) (lf 6509813785)) (node (lf 100949364644900102929465414) (lf 6936714439023520940044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641320661) (lf 8560136024794692288562) (lf 136905641320661) (lf 136905641320661)) (lf 136352529055840)) (node (node (lf 61027123585039) (lf 950367283447365652) (lf 61027123585039) (lf 61027123585039)) (node (lf 1630359) (lf 9003056020057410568204) (lf 1630359) (lf 1630359)) (node (lf 114852675792889672121417788) (lf 8781587032269226901566) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1117002666804314128))))) (node (node (node (node (node (lf 155655) (lf 1144026463994478608) (lf 155655) (lf 155655)) (node (lf 92487031301390908245950482) (lf 950352990869733412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901717) (lf 9445831921022773657612) (lf 8120901717) (lf 8120901717)) (node (lf 139105067180221) (lf 9003083069142965534782) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1006739467) (lf 1134993975837704220) (lf 1006739467) (lf 1006739467)) (node (lf 12685041819) (lf 134154579509304) (lf 12685041819) (lf 12685041819)) (node (lf 1892515) (lf 9445795896623801139220) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 99516071190661) (lf 98962489376814) (lf 99516071190661) (lf 99516071190661)) (node (lf 5302198343) (lf 8707610875103090622472) (lf 5302198343) (lf 5302198343)) (node (lf 893029) (lf 7231970444888118886438) (lf 893029) (lf 893029)) (lf 3482023)) (node (node (lf 6509764625) (lf 122604673761288) (lf 6509764625) (lf 6509764625)) (node (lf 131405666967751) (lf 8707601870102859120652) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028021) (lf 8707718984583891894322) (lf 139104933028021) (lf 139104933028021)) (lf 1144050657881211000))) (node (node (node (lf 7158066364012550996100) (lf 954846689523630104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412517) (lf 1153037514090479652) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 7010609502809062080526) (lf 1827037) (lf 1827037)) (lf 115457138711701987074490430)) (node (node (lf 5167620109) (lf 918834384642424860) (lf 5167620109) (lf 5167620109)) (node (lf 1126004372394033306) (lf 1071979319612260414) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6778560549) (lf 7674647265562168016932) (lf 6778560549) (lf 6778560549)) (lf 3195187)) (node (node (lf 12282159251) (lf 7527091336166825705524) (lf 12282159251) (lf 12282159251)) (node (lf 114912455598217) (lf 1152996279987929096) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449731119) (lf 801734195918815274) (lf 7449731119) (lf 7449731119)) (lf 3416479)) (node (node (lf 1368103) (lf 1153044109281198088) (lf 1368103) (lf 1368103)) (node (lf 6510223437) (lf 765688906225369100) (lf 6510223437) (lf 6510223437)) (node (lf 16712130803) (lf 1153025966801928248) (lf 16712130803) (lf 16712130803)) (lf 3087237136))) (node (node (node (lf 10000375941) (lf 1143997876691910680) (lf 10000375941) (lf 10000375941)) (node (lf 103915996881045) (lf 950362886877184042) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321749) (lf 8707601874500905631764) (lf 6510321749) (lf 6510321749)) (lf 70926889590881)) (node (node (lf 86871016292486) (lf 1144030862041055260) (lf 86871016292486) (lf 86871016292486)) (node (lf 1432179319744348190) (lf 1153055659991761012) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16577798375) (lf 8560136017098110894116) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 1269787) (lf 9298077847537477845046) (lf 1269787) (lf 1269787)) (node (lf 1679437) (lf 9002947931467330224136) (lf 1679437) (lf 1679437)) (node (lf 8657952849) (lf 7674692304856976687146) (lf 8657952849) (lf 8657952849)) (lf 139648916504592)) (node (node (lf 15637717129) (lf 1004417075508805644) (lf 15637717129) (lf 15637717129)) (node (lf 102762974726248130400632900) (lf 936825693676175372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445950812216) (lf 9002866895261339729980) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927828389891653648))) (node (node (node (lf 13356032135) (lf 9150539907251877609496) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220161174) (lf 122607492333618) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827023) (lf 846758097833099284) (lf 1827023) (lf 1827023)) (lf 3449251)) (node (node (lf 10403094675) (lf 819742000042917918) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 6936615357632695353352) (lf 1663171) (lf 1663171)) (node (lf 16712016073) (lf 9003074047650059616292) (lf 16712016073) (lf 16712016073)) (lf 3514795)) (node (node (lf 105014032031887) (lf 1135023662652194900) (lf 105014032031887) (lf 105014032031887)) (node (lf 130306960629957) (lf 666609714423037964) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224480056519836713138) (lf 9003056036550084984874) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1116999920575774750)) (node (node (lf 7315169293) (lf 1004406080526581774) (lf 7315169293) (lf 7315169293)) (node (lf 1827033) (lf 8707718963693170966540) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 9445777904215524180028) (lf 17114816747) (lf 17114816747)) (lf 98962489376784)))) (node (node (node (node (lf 1204357) (lf 1117009263874179088) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 122606552809508) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 8707601871202370748430) (lf 6510288921) (lf 6510288921)) (node (lf 139104664527069) (lf 9445795923012080205892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10403029131) (lf 112155286683676) (lf 10403029131) (lf 10403029131)) (node (lf 12819259563) (lf 1004407183125233724) (lf 12819259563) (lf 12819259563)) (node (lf 1990819) (lf 6936723459416915230756) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 810731505810817156) (lf 109957605818414) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13893165191) (lf 7010528434717234380808) (lf 13893165191) (lf 13893165191)) (node (lf 8389501005) (lf 8781496947082539794470) (lf 8389501005) (lf 8389501005)) (lf 3277173)) (node (node (lf 352291) (lf 1004407179635572744) (lf 352291) (lf 352291)) (node (lf 8781650092566125297862) (lf 6272640659568023879692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664461525) (lf 9445831941913494585394) (lf 139104664461525) (lf 139104664461525)) (lf 83565970915344))) (node (node (node (lf 2483101701) (lf 711652307095502872) (lf 2483101701) (lf 2483101701)) (node (lf 64325524332597) (lf 116009617260582) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810587) (lf 8781496933888400261134) (lf 1810587) (lf 1810587)) (lf 9445881521099734106334)) (node (node (lf 13691363466) (lf 918844280247222300) (lf 13691363466) (lf 13691363466)) (node (lf 68723570810909) (lf 1153044114113036368) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241445) (lf 9445534696641506197540) (lf 15638241445) (lf 15638241445)) (lf 3178809)) (node (node (lf 1253401) (lf 9150503893848021368884) (lf 1253401) (lf 1253401)) (node (lf 8560262142083443769540) (lf 8707709954294892953608) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773452495) (lf 9002812842170206535722) (lf 140203773452495) (lf 140203773452495)) (lf 3359103)) (node (node (lf 10847144912192639614982) (lf 950350790235832332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510223377) (lf 7674611223571009454092) (lf 6510223377) (lf 6510223377)) (node (lf 17114783987) (lf 1062963868517138488) (lf 17114783987) (lf 17114783987)) (lf 112155286536208))) (node (node (node (lf 13221666949) (lf 9297969744653746339864) (lf 13221666949) (lf 13221666949)) (node (lf 846776247694688404) (lf 950367284923760682) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 6936723450620822208532) (lf 8389369941) (lf 8389369941)) (lf 17249067261)) (node (node (lf 927828394254614662) (lf 1135043453861691420) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819292319) (lf 6124949611188743929864) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 9445579732637779984420) (lf 16040911015) (lf 16040911015)) (lf 3440975)) (node (node (lf 1302683) (lf 9298276005921082507318) (lf 1302683) (lf 1302683)) (node (lf 59928551661581) (lf 9003074032256896827400) (lf 59928551661581) (lf 59928551661581)) (node (lf 8657903697) (lf 9445579735936314867754) (lf 8657903697) (lf 8657903697)) (lf 1144021517937393688)) (node (node (lf 7181033515) (lf 1062972117002059788) (lf 7181033515) (lf 7181033515)) (node (lf 121510330671253) (lf 1098955282677432332) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284712) (lf 8707746011679214305340) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1134993975837704208))) (node (node (node (lf 9739988966106397196292) (lf 9298275989428408090648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 66524279136309) (lf 1062965522482430002) (lf 66524279136309) (lf 66524279136309)) (node (lf 106390194929471084095537232) (lf 1098959680723943444) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293449)) (node (node (lf 1220629) (lf 927828391100006430) (lf 1220629) (lf 1220629)) (node (lf 97926681115941660810297348) (lf 6936642379230459625480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 6936741474914936373286) (lf 7315742763) (lf 7315742763)) (lf 3342691)) (node (node (lf 999903581552459918) (lf 9372081032898448162936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8117504253868195217548) (lf 8781316788803793485836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867093) (lf 9445831937515448074282) (lf 68727597867093) (lf 68727597867093)) (lf 13087014958)) (node (node (lf 61026049810471) (lf 1062965520066510862) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728711) (lf 8707745985290935238668) (lf 1728711) (lf 1728711)) (node (lf 2072701) (lf 9003083068043453907004) (lf 2072701) (lf 2072701)) (lf 100062001020944)))) (node (node (node (node (lf 1204359) (lf 1135043453861691408) (lf 1204359) (lf 1204359)) (node (lf 33538930286643) (lf 1004407181514620964) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711885013) (lf 8707610878401625505806) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345000124) (lf 9445795929609149972560) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11476787339) (lf 139646432821276) (lf 11476787339) (lf 11476787339)) (node (lf 16845889707) (lf 1062965523153518652) (lf 16845889707) (lf 16845889707)) (node (lf 7852597349) (lf 7010528450110397169700) (lf 7852597349) (lf 7852597349)) (lf 3211559)) (node (node (lf 954862087049461892) (lf 1144027563506122798) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535120437257) (lf 8707628889501600137224) (lf 44535120437257) (lf 44535120437257)) (node (lf 138554371817700) (lf 7674728331454972461094) (lf 138554371817700) (lf 138554371817700)) (lf 3408249)) (node (node (lf 1400995) (lf 950373879711924232) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 7231871351402665394188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618382004) (lf 1044938474622779448) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 918817891967762448))) (node (node (node (lf 4630618117) (lf 7526983234382605828120) (lf 4630618117) (lf 4630618117)) (node (lf 33538661720085) (lf 1044951123167608870) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728715) (lf 9445831922122285285390) (lf 1728715) (lf 1728715)) (lf 2105473)) (node (node (lf 25840603766799) (lf 1144024264971190300) (lf 25840603766799) (lf 25840603766799)) (node (lf 2072765) (lf 1099005866588143720) (lf 2072765) (lf 2072765)) (node (lf 16443547845) (lf 1044925280483213348) (lf 16443547845) (lf 16443547845)) (lf 3195197)) (node (node (lf 3825410057) (lf 1135006070466150452) (lf 3825410057) (lf 3825410057)) (node (lf 8560262142083443769480) (lf 7674701293364533772296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139654017663182) (lf 936842186350592042) (lf 139654017663182) (lf 139654017663182)) (lf 3473791)) (node (node (lf 127005875298439) (lf 1004400582834143244) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027423944) (lf 9445498654650347634700) (lf 14027423944) (lf 14027423944)) (node (lf 16577781943) (lf 1099008059235991608) (lf 16577781943) (lf 16577781943)) (lf 136347495137296))) (node (node (node (lf 1006706695) (lf 9150404799263056248856) (lf 1006706695) (lf 1006706695)) (node (lf 34638441930803) (lf 1062965521945559082) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832804045) (lf 7231889370199221420052) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 1140973577) (lf 86867861422110) (lf 1140973577) (lf 1140973577)) (node (lf 17114325175) (lf 7010393326728413020168) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 7674728330355460833316) (lf 1908841) (lf 1908841)) (lf 3490133)) (node (node (lf 4093878293) (lf 1135017065582428232) (lf 4093878293) (lf 4093878293)) (node (lf 130305886871749) (lf 6124958620587021942796) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657395038865129552) (lf 8707718980185845383210) (lf 1657395038865129552) (lf 1657395038865129552)) (lf 13087014940)) (node (node (lf 4093992997) (lf 1153044109549633548) (lf 4093992997) (lf 4093992997)) (node (lf 8117540287063797563540) (lf 7674692288364302270476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058410180968664) (lf 8560226102284798001212) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 112155286683664))) (node (node (node (lf 9740205143287027277828) (lf 810734797835190300) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1405189058262908980) (lf 116011093688376) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 106994141370981130044981282) (lf 8781496937186935144468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383)) (node (node (lf 46732801155093) (lf 9150539910550412492830) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377215173) (lf 6272631650169745866760) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 8707628905994274553894) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 2080612369) (lf 950340894362599432) (lf 2080612369) (lf 2080612369)) (node (lf 8707854109071898083468) (lf 6272631652368769122316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 112434676557187077582389300) (lf 1071954575231483954) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 100066497658934)) (node (node (lf 34637770711055) (lf 950352989795991572) (lf 34637770711055) (lf 34637770711055)) (node (lf 2023647) (lf 8707800028486463782924) (lf 2023647) (lf 2023647)) (node (lf 114852675792889672658419804) (lf 8707746012778725933118) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 918844280247222288)))) (node (node (node (node (lf 1335435) (lf 83565970948120) (lf 1335435) (lf 1335435)) (node (lf 33538661834789) (lf 1062972118612672548) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711884953) (lf 8707628892800135020558) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 9445795942803289505896) (lf 2089087) (lf 2089087))) (node (node (lf 1155085) (lf 1116991671687872540) (lf 1155085) (lf 1155085)) (node (lf 1126004373065187498) (lf 1098994320172548156) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7315693637) (lf 8781415881189735350308) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 10671562903) (lf 139646433230894) (lf 10671562903) (lf 10671562903)) (node (lf 99135754527527676485877768) (lf 7674647250169005228040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 138554371768524) (lf 8707908129171172032550) (lf 138554371768524) (lf 138554371768524)) (lf 3187075)) (node (node (lf 12148056197) (lf 1044957718224109576) (lf 12148056197) (lf 12148056197)) (node (lf 5436465225) (lf 8781397853597086302220) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 1153024867290284088) (lf 2023543) (lf 2023543)) (lf 1116976278524854288))) (node (node (node (lf 9463472261) (lf 9297870665461944008728) (lf 9463472261) (lf 9463472261)) (node (lf 103915996995749) (lf 1153044111294464038) (lf 103915996995749) (lf 103915996995749)) (node (lf 1663131) (lf 6936714443421567451156) (lf 1663131) (lf 1663131)) (lf 8658083961)) (node (node (lf 81604190059559036492267526) (lf 954876376337989660) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638307647519) (lf 1153051261139943532) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892455) (lf 1153011673150717988) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 118757524684948) (lf 9372080995515052818484) (lf 118757524684948) (lf 118757524684948)) (node (lf 15772262603) (lf 9445615746041636225032) (lf 15772262603) (lf 15772262603)) (node (lf 8657952877) (lf 1098971775351849002) (lf 8657952877) (lf 8657952877)) (lf 107212987154448)) (node (node (lf 1368201) (lf 1004406080392364044) (lf 1368201) (lf 1368201)) (node (lf 1990867) (lf 9002812825677532119052) (lf 1990867) (lf 1990867)) (node (lf 70926621122617) (lf 7674701321951836094524) (lf 70926621122617) (lf 70926621122617)) (lf 810734797835190288))) (node (node (node (lf 11208302727) (lf 918817893310365720) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 1098994318964588586) (lf 65424767508519) (lf 65424767508519)) (node (lf 794719) (lf 7674647256766074994708) (lf 794719) (lf 794719)) (lf 3285391)) (node (node (lf 44531361882121) (lf 7822230222052832739358) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105533) (lf 8707493781512778776584) (lf 2105533) (lf 2105533)) (node (lf 16712016103) (lf 8707908128071660404772) (lf 16712016103) (lf 16712016103)) (lf 3375457)) (node (node (lf 1302559) (lf 1117005965339394126) (lf 1302559) (lf 1302559)) (node (lf 114912724033677) (lf 7010402336126691033100) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846332147) (lf 9445615764733333897258) (lf 16846332147) (lf 16846332147)) (lf 139651063988252)) (node (node (lf 7315365931) (lf 950352989393338382) (lf 7315365931) (lf 7315365931)) (node (lf 974937) (lf 9445579719443640451084) (lf 974937) (lf 974937)) (node (lf 16980599027) (lf 9445669817824467091516) (lf 16980599027) (lf 16980599027)) (lf 138546786975760))) (node (node (node (lf 13490004101) (lf 927828389891653660) (lf 13490004101) (lf 13490004101)) (node (lf 12819341491) (lf 122609505796152) (lf 12819341491) (lf 12819341491)) (node (lf 1876131) (lf 9002866873271107174420) (lf 1876131) (lf 1876131)) (lf 3293461)) (node (node (lf 83418980840616371656237060) (lf 1144001175227203614) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7822338331541218279556) (lf 9445471630853560107016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943787) (lf 8707664934791293583398) (lf 16040943787) (lf 16040943787)) (lf 3375473)) (node (node (lf 6509813777) (lf 950352988990685192) (lf 6509813777) (lf 6509813777)) (node (lf 100948774286038799349235726) (lf 7010501415318493364236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576213) (lf 8707709977384637136946) (lf 139104664576213) (lf 139104664576213)) (lf 138551552344160)) (node (node (lf 30240126951443) (lf 1044951121959649300) (lf 30240126951443) (lf 30240126951443)) (node (lf 2023575) (lf 9445777877827245113356) (lf 2023575) (lf 2023575)) (node (lf 114852675792886373586534460) (lf 9002947961154144174142) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1135017065582231568))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113256140750864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282405043) (lf 950357388916310052) (lf 12282405043) (lf 12282405043)) (node (lf 5973385241) (lf 9002677718788222386190) (lf 5973385241) (lf 5973385241)) (node (lf 141304224719085) (lf 9445831948510564352062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2885787659) (lf 1144001175226662940) (lf 2885787659) (lf 2885787659)) (node (lf 16845873331) (lf 134155384815672) (lf 16845873331) (lf 16845873331)) (node (lf 1990891) (lf 9445804903823055896596) (lf 1990891) (lf 1990891)) (lf 3277089)) (node (node (lf 117108257235077) (lf 900819985864507438) (lf 117108257235077) (lf 117108257235077)) (node (lf 13893181639) (lf 6567806576947399835656) (lf 13893181639) (lf 13893181639)) (node (lf 8389501005) (lf 7674692302657953431590) (lf 8389501005) (lf 8389501005)) (lf 3506545)) (node (node (lf 1297053187236364304) (lf 950362884595482632) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 131405666967695) (lf 8781388846397831544844) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905641205973) (lf 9445588747533616136242) (lf 136905641205973) (lf 136905641205973)) (lf 1144052856904466556))) (node (node (node (lf 1089541) (lf 83569326391320) (lf 1089541) (lf 1089541)) (node (lf 64324987412501) (lf 1153044111160246308) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 7674692289463813898254) (lf 1810643) (lf 1810643)) (lf 141304358985967)) (node (node (lf 81000833945388945089052676) (lf 100062001020956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1548349) (lf 1153044112905076798) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 8707664933691781955620) (lf 15906709733) (lf 15906709733)) (lf 3277107)) (node (node (lf 10671546503) (lf 819754094670823476) (lf 10671546503) (lf 10671546503)) (node (lf 128106595131529) (lf 7010609499510527197192) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438094895) (lf 6936777505910978658346) (lf 69826438094895) (lf 69826438094895)) (lf 3441021)) (node (node (lf 10846928735012479320070) (lf 1004380791624548364) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436448785) (lf 6936741460621285212172) (lf 5436448785) (lf 5436448785)) (node (lf 17114800375) (lf 936856480001851448) (lf 17114800375) (lf 17114800375)) (lf 98959536390160))) (node (node (node (lf 11074117765) (lf 7379508360984463310872) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460773) (lf 1004406082405629994) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321741) (lf 8781388850795878055956) (lf 6510321741) (lf 6510321741)) (lf 8658067553)) (node (node (lf 113259295359110) (lf 136347495694364) (lf 113259295359110) (lf 113259295359110)) (node (lf 1564855) (lf 5239505895649074839560) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 8707709969688055742500) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 2080612379) (lf 1116992771199860790) (lf 2080612379) (lf 2080612379)) (node (lf 59928820162629) (lf 9445669789237164769288) (lf 59928820162629) (lf 59928820162629)) (node (lf 8657936489) (lf 8560136020396645777450) (lf 8657936489) (lf 8657936489)) (lf 107212584484888)) (node (node (lf 1908873) (lf 1044951121422778380) (lf 1908873) (lf 1908873)) (node (lf 102762974726248130400632852) (lf 1044912086343680012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283625) (lf 9445588753031174275132) (lf 141303956283625) (lf 141303956283625)) (lf 954849988058529808))) (node (node (node (lf 7305658333200028598407) (lf 1116976278525444120) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107986125593821334) (lf 950362887414054962) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2089183) (lf 855765297222058004) (lf 2089183) (lf 2089183)) (lf 3178761)) (node (node (lf 12013707411) (lf 900806793335734302) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 7674485120582419595272) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 9445795905419894161444) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162467)) (node (node (lf 105014031999119) (lf 1135043453861691488) (lf 105014031999119) (lf 105014031999119)) (node (lf 130305886822541) (lf 7231790286609372577804) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 9445777894319919530026) (lf 2007157) (lf 2007157)) (lf 1135014319085289502)) (node (node (lf 7315365901) (lf 1004407180038225934) (lf 7315365901) (lf 7315365901)) (node (lf 1777863) (lf 8781505939988143390732) (lf 1777863) (lf 1777863)) (node (lf 2089211) (lf 8781713131959281877052) (lf 2089211) (lf 2089211)) (lf 1116991671687872528)))) (node (node (node (node (lf 1335429) (lf 136347495694352) (lf 1335429) (lf 1335429)) (node (lf 16308953267) (lf 950362886474530852) (lf 16308953267) (lf 16308953267)) (node (lf 8120901705) (lf 8781388847497343172622) (lf 8120901705) (lf 8120901705)) (node (lf 139104664527037) (lf 9445804930211334963268) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11476770955) (lf 113254932529180) (lf 11476770955) (lf 11476770955)) (node (lf 12819259547) (lf 950367286131720252) (lf 12819259547) (lf 12819259547)) (node (lf 8929278100447367282850) (lf 6567806592340562624548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 954846693886673028) (lf 954876376337989678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1646665) (lf 7231889363602151653384) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 9002857875967457067046) (lf 139104127639757) (lf 139104127639757)) (lf 3309941)) (node (node (lf 417827) (lf 950367282642059272) (lf 417827) (lf 417827)) (node (lf 8191291231262545068174) (lf 747674507715854348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 855787287454646328) (lf 139104664330421) (lf 139104664330421)) (lf 810731499300257808))) (node (node (node (lf 4630585349) (lf 6641539518842936737816) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 122606687027238) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 9002857862773317533710) (lf 1827019) (lf 1827019)) (lf 9445881521099733975230)) (node (node (lf 112159649513604) (lf 927851479636181020) (lf 112159649513604) (lf 112159649513604)) (node (lf 8389107741) (lf 1062977069569114216) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 846766893926121508) (lf 16443613413) (lf 16443613413)) (lf 3211577)) (node (node (lf 1677893641) (lf 9298077846437966217268) (lf 1677893641) (lf 1677893641)) (node (lf 7969930299079227113608) (lf 8781496930589865377800) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144045712696983758) (lf 846770192461004842) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3383707)) (node (node (lf 12282290311) (lf 1004393985764278284) (lf 12282290311) (lf 12282290311)) (node (lf 114912858317001) (lf 8560054939110678544396) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 1153035862406725688) (lf 16577880247) (lf 16577880247)) (lf 113254932381712))) (node (node (node (lf 13221798021) (lf 7379517368183718068248) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675319574692) (lf 950373881993625642) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820701) (lf 6567806583544469602324) (lf 6241820701) (lf 6241820701)) (lf 17249067257)) (node (node (lf 9346855575561) (lf 1144050653250650140) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325175) (lf 6272523563778688778248) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 8707718976887310499876) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 1269907) (lf 7600977402648716738632) (lf 1269907) (lf 1269907)) (node (lf 114912724082885) (lf 9445795890026731372552) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657395038999380072) (lf 7231979454286396899370) (lf 1657395038999380072) (lf 1657395038999380072)) (lf 107212987154460)) (node (node (lf 10994736874783047434250) (lf 1071979316256817164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134705007206549) (lf 1152998479011184652) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284696) (lf 8781532987974186729532) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1144001175226662928))) (node (node (node (lf 9740205138888510980100) (lf 9372062965723380514840) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524279136281) (lf 1098994319501459506) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 1153002877057695764) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 46732801122323) (lf 9298086841542593069086) (lf 46732801122323) (lf 46732801122323)) (node (lf 97926681115943859833552900) (lf 7674512142180183867400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 7231889380094826070054) (lf 7449960491) (lf 7449960491)) (lf 3178857)) (node (node (lf 999903581552427150) (lf 950336496316022792) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8707800064226900869260) (lf 9002677717688710758412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727597867061) (lf 846774590507515954) (lf 68727597867061) (lf 68727597867061)) (lf 139648916504622)) (node (node (lf 34637770743823) (lf 1071979316391034894) (lf 34637770743823) (lf 34637770743823)) (node (lf 2023635) (lf 8781532961585907662860) (lf 2023635) (lf 2023635)) (node (lf 70926889558077) (lf 9445804925813288452156) (lf 70926889558077) (lf 70926889558077)) (lf 1116992771199516688)))) (node (node (node (node (lf 1335431) (lf 1144050653250650128) (lf 1335431) (lf 1335431)) (node (lf 31339638579237) (lf 950373881590972452) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368537) (lf 765690005736996878) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513899808129212) (lf 9445831958406169002064) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13624270987) (lf 819754091852234780) (lf 13624270987) (lf 13624270987)) (node (lf 12013887643) (lf 1062972120223285308) (lf 12013887643) (lf 12013887643)) (node (lf 7047258181) (lf 7674611236765148987428) (lf 7047258181) (lf 7047258181)) (lf 3227943)) (node (node (lf 954862087250813060) (lf 1144030862041055278) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 57730333745221) (lf 9002776794681489833992) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307833233612) (lf 8707745999584586399782) (lf 130307833233612) (lf 130307833233612)) (lf 3424633)) (node (node (lf 1466531) (lf 936823495659749384) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 7674593209172499939340) (lf 1712209) (lf 1712209)) (node (lf 9150688575524852891828) (lf 1062952873400696888) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 927825091356721168))) (node (node (node (lf 2483200005) (lf 7600770210677578252312) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299813) (lf 1044957720237375526) (lf 64325524299813) (lf 64325524299813)) (node (lf 2056403) (lf 6272631656766815633428) (lf 2056403) (lf 2056403)) (lf 70927023841401)) (node (node (lf 43432789811215) (lf 112156629106716) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091061) (lf 1153049062116687976) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 1062939679261130788) (lf 16443547813) (lf 16443547813)) (lf 3277119)) (node (node (lf 84122774184073) (lf 1144013269855109172) (lf 84122774184073) (lf 84122774184073)) (node (lf 8560262142083443753096) (lf 8707718961494147710984) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139654017630414) (lf 1044928579018096682) (lf 139654017630414) (lf 139654017630414)) (lf 107212584452112)) (node (node (lf 1035927981061849222) (lf 116007872430092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 696403) (lf 801717703244398604) (lf 696403) (lf 696403)) (node (lf 9372063017957968363702) (lf 1153051255569743928) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 138546786828304))) (node (node (node (lf 2617319431) (lf 9371765728147973521432) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 1062972119015325738) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353237) (lf 9002776801278559600660) (lf 16980353237) (lf 16980353237)) (lf 3195139)) (node (node (lf 44531361898505) (lf 1134993975837835294) (lf 44531361898505) (lf 44531361898505)) (node (lf 17114325151) (lf 7231754255613330292744) (lf 17114325151) (lf 17114325151)) (node (lf 8121032777) (lf 8707800041680603316260) (lf 8121032777) (lf 8121032777)) (lf 3539285)) (node (node (lf 4093878285) (lf 927853679867445324) (lf 4093878285) (lf 4093878285)) (node (lf 130305886871693) (lf 6272532573176966791180) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 8781505956480817807402) (lf 1990771) (lf 1990771)) (lf 136352529055772)) (node (node (lf 2885984269) (lf 950349690858405902) (lf 2885984269) (lf 2885984269)) (node (lf 9003002018649834406036) (lf 8560136003903971360780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 8707800054874742849596) (lf 2056315) (lf 2056315)) (lf 113254932529168))) (node (node (node (lf 10268778631) (lf 819741997224149020) (lf 10268778631) (lf 10268778631)) (node (lf 11511308765289750364184) (lf 122608163455032) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892581) (lf 9002857866071852417044) (lf 1892581) (lf 1892581)) (lf 3293455)) (node (node (lf 46732801187861) (lf 9298113863140357341214) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111478853765) (lf 6936714436824497684488) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 8781415882289246978086) (lf 15906726059) (lf 15906726059)) (lf 3342697)) (node (node (lf 6509813789) (lf 1004384089891045384) (lf 6509813789) (lf 6509813789)) (node (lf 1695823) (lf 6567779557548658819084) (lf 1695823) (lf 1695823)) (node (lf 112434676557187076642734132) (lf 1098976173398360114) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 107214598307894)) (node (node (lf 61027123585063) (lf 116008409301012) (lf 61027123585063) (lf 61027123585063)) (node (lf 1826967) (lf 9445669791436188024844) (lf 1826967) (lf 1826967)) (node (lf 114852675792889672658419772) (lf 9002893917958615629886) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 927851479636181008)))) (node (node (node (node (lf 1597579) (lf 810731499300290584) (lf 1597579) (lf 1597579)) (node (lf 33538661834773) (lf 1071979317867429924) (lf 33538661834773) (lf 33538661834773)) (node (lf 761931) (lf 8781415869095107444750) (lf 761931) (lf 761931)) (node (lf 115457138711704186634747998) (lf 9445831971600308535400) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 42332338626571) (lf 1135006070465789980) (lf 42332338626571) (lf 42332338626571)) (node (lf 1126004373065187482) (lf 1153037515701092412) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 7315693605) (lf 9445498667844487168036) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 10268893319) (lf 1135043453861691438) (lf 10268893319) (lf 10268893319)) (node (lf 128107132035271) (lf 846751500763332616) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 9003074048749571244070) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 15369412773) (lf 1062965519663857672) (lf 15369412773) (lf 15369412773)) (node (lf 6510223439) (lf 9002758782482003574796) (lf 6510223439) (lf 6510223439)) (node (lf 8523817079) (lf 936853181466918968) (lf 8523817079) (lf 8523817079)) (lf 1134990677302771728))) (node (node (node (lf 10000343173) (lf 9371657641756916432920) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 950357389318963242) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056347) (lf 7010501419716539875348) (lf 2056347) (lf 2056347)) (lf 70927023808609)) (node (node (lf 81605370723237347941498886) (lf 113256140750876) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 69823216672815) (lf 1153051261945249900) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047274535) (lf 7010609514903689986084) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 972861642219094152) (lf 7527172402059630149686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13758980235) (lf 8560226073697495678984) (lf 13758980235) (lf 13758980235)) (node (lf 7449976913) (lf 1153014971685601322) (lf 7449976913) (lf 7449976913)) (lf 13086605328)) (node (node (lf 1908903) (lf 1004407179904008204) (lf 1908903) (lf 1908903)) (node (lf 1728659) (lf 846753699786588172) (lf 1728659) (lf 1728659)) (node (lf 66528306077753) (lf 8560145037491505184828) (lf 66528306077753) (lf 66528306077753)) (lf 819741997224149008))) (node (node (node (lf 10134610055) (lf 9298077831044803428376) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855638) (lf 1153037514493132842) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 8707664924895688933396) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 5435957261) (lf 810734800788160542) (lf 5435957261) (lf 5435957261)) (node (lf 17181425852) (lf 9002641686692668473352) (lf 17181425852) (lf 17181425852)) (node (lf 15638257865) (lf 9003056033251550101540) (lf 15638257865) (lf 15638257865)) (lf 3408225)) (node (node (lf 4228112399) (lf 1144027563506270286) (lf 4228112399) (lf 4228112399)) (node (lf 130306960662733) (lf 8707502790911056789516) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662515) (lf 8707800044979138199594) (lf 16443662515) (lf 16443662515)) (lf 810737553727979550)) (node (node (lf 7315218445) (lf 1004396184921784334) (lf 7315218445) (lf 7315218445)) (node (lf 974919) (lf 7231979437793722482700) (lf 974919) (lf 974919)) (node (lf 16980599019) (lf 8707908141265799938108) (lf 16980599019) (lf 16980599019)) (lf 139646432821264))) (node (node (node (lf 13490135177) (lf 954849988058529820) (lf 13490135177) (lf 13490135177)) (node (lf 12819341483) (lf 127557509644344) (lf 12819341483) (lf 12819341483)) (node (lf 1925351) (lf 8707800032884510294036) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 99516071190675) (lf 9298275992726942973982) (lf 99516071190675) (lf 99516071190675)) (node (lf 8412634141899923931268) (lf 6272640657369000624136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846250155) (lf 846767993437749286) (lf 16846250155) (lf 16846250155)) (lf 3408241)) (node (node (lf 1946361873) (lf 1004396184519131144) (lf 1946361873) (lf 1946361873)) (node (lf 100949364644900102929465358) (lf 7231862344203410636812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 8781496953679609561138) (lf 139104664576181) (lf 139104664576181)) (lf 139648916504672)) (node (node (lf 63225610018867) (lf 1062965520469164052) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798002143725928598) (lf 8781713105571002810380) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304224768237) (lf 8707908142365311565886) (lf 141304224768237) (lf 141304224768237)) (lf 927853678659469328))))))
set_option maxRecDepth 524288 in
private def p24662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b621d83708937184c215861a89130b8c18144738c5214c21f0c71d0d250ce632d8696866f11d433186ec86231bec343425d89e613d4220423d89e214c20dac48f004a06d424780250b6a04ae09582688403064425b855f0346003410840cd83222c8424d8aef019a084c10c8e51045608cc58e8b1116522d140dc81c30abe063425b8b03167e068c25f800d008e084456c827d04a62cd411e81a904ba1a540b3c71f0d4103360dc80cc81f713dc0e940cd89362bbc59081911606062c07d8b45096e033459a825902ce2ca412381a30386011c59f8ad9097e08f40d486950cb21a84352825d1622393c071820084bb021c0e784e909da2d043078514847b07a41888b1082cf08f4588825d15b20ce45818b21019a2cd412c80fb168a12dc0c5849b15de0644005809503462b9c0e1824100b22cfc58e833701c6059a1bec65d0d4d0ce60c881d309ee395a188c1f703ea147212ecb031642033459a825901f62d1425b818b09362bbc0c88047011e068c0e18241167e2c7425f80e304021a9432c8695035207dc0e984fd168508f659080cd166a2c0c12c80fb168a12dc0c5849b15de06440f481db15b2011c0d181c304822cfc58e84bf01c606a40b3c92d0401033607d8b45047a2d0412e8b29019a077458840cd81f62d1411e825d165212dc581818b09362bbc59081910622068c0e18241167e2c740718257019a020c04a808f15ce2b6402c8031066e1a5432c86570d4a001c2398204819b2bbc58e80e3097e062c4ca899903a6122428084fd05262d0c10086a50cb21a540d4833703f2014c573802501d60fec0b3838d01990c465a0804703ce2b6212ecb41096e064412381a3008e2b640ef827f162108f611e82d9165108f607d8b45096e06444ca8999047a2c4459081c3167e09742e0870a84bb03ec5a284b71606062c24d8aef164206440ed8ad9008e068c1208b1d01c6095c100825b84ea1a8c38e86ac847b13dc28a81d30c1a18041498b3a81f72c0c07d823d03862cfa11ec575163a2c8412c8b3504fa2ca411e85ef0e1508f659084bf0b7e12542ba8b1d04b22cd413e849b15de08f426c830f0de615dc38486550d262c842df849509362bbc25f823d09b20c3c37985770e1e198433e870d0cba1b0c12e825b04b22d1c18b831116710c5e171804f09720bfa188c49b15de0c3c3798495132e264c17082e700720c5c18882ef07c21b6433286cd0e660ce42858b4086731be437384bf092a062c4cb84b30a2e13a427884f708ea2d0c5888b0f0ab2150434286210a520ce41be4b4789362bbc1a28b4716720b8401c82ee968f2ca45908259166a126c5778b4716820d9c56c803102b238ac07e4b478a8e1c2e16d8b468de70f041e18b3904ef0b8c02784b9060108f659085bf092a096459a8575163a126c57781910de2196435a870b0aee0f041e18b3905c6013c25c8303034608f45948277168207741468b1084ef2ca41b38ad902b20ac207dcb0309362bbc59081c3167e12542df84bf01f60f041e18b3905c6013c25c8301061e1364379865d0d6209da07dcb0303862cfc59085bf0316126c57782750d5a1abc32a86590d2619e419b8001000a03ea13bc277164103ee71580fa8d3f1c7434f4e5989ee145a72bc1e7168115d659082570316156c24d8aef01c6081435186550d5a070c59f85bf04ef38ac13b449b96420644025849b168212cc0d181b90386084c11f824b16062cfc58e8b45031612fc12b84950ab615d42f6851509e213dc5a18b1103da06a4101892d8d2a1c7c352449b925a084c122823f04962ca458e8b450be6126c2bac55b031e15d4590492d925a2b640258b210322068c23d8491095a12dc0dc8b3f168a2c0c72b8b111cb2086c58e80e71c4a04540868121082e050272ccb450b7e02a425f801b01162b9c34286930caa1c2408a8509078215da72bc1911c4e24b456c808f03a524b6281804b032202740ef8b111cb2068c72884ad097212dc0dc81e716720dbc594834d05062d145908b3f0b7e24b45818b1d04ae395c4924e59848a079c59445758372070c5818b3f04ae16fc2ba87090caa1a4c3518337000a081272bc5ab04ce0fac2e84e558026074a1bac3eb04d10dbe1ba842906dd1c4620d83348d8319cc38886c09ca7011c0544e519ca62bbc590822b04323942729c04b034612dc5908b45045a086c728cb291c9f0a0c58e451d95ce2d0c04a84fd03a5146628c84790a39181630285148d0b063402c81eb0355032e39786848193032400980ca9c9b157c1208596929f253c1d583a31c99253e4a78e4d07321fda4a7c3a70742253a406c7e7101a15cc40a4e4d8ffe0e743fa4e4b80ae12fc0d54b3b81361102587cb0f03da2d0c1898b3a961f2c441898b0e872711941c94e49811e02a2723c4fd0a65391627f81d29c870a8c720c5eb0bd2123a71fc14b00490cde25f81ac86630cdc1f3833089f70b8c1e884b5060513e627d84f9088138f620d81409c771b7c71cc7250d9d19fe36887190cfd38de232830706760ebc1c74393860e0e4a71ac5e70c6114de2f086188a6b14dc23f8534853b10740a041438a02110209cc14307d604e214dc29d087e0a6a719c4a909cd38c62878511091d38be0a6816a9c5b0fe41f4807f066538ae5778131164138a604680910881389e24584790096068a712c0e70421) (q (ReplayFast.packedGroup 6 0x1baa0d7c4ab05fd04ae0d7812a9d8b013c25c81a29d63176c3164e81840e0982731c3f90ba11c8e19d838e8e3f148c15f86248e3b0d44220471989ca0cc238bc5d91cc51bee2d585d08def0c1c19646e9807e010c1ea46e585f239b2367c307065d1b1627885168c47112439146218c7a3ac2094c1291d01184e31e86ce847308e47624605832a184a236c1950d890f1e2798604834f062c0d34205831e08120d5c18b035506a60c581a8839f06340e742eb85c20baa176c2e105d90bbe17082ee876f0edc1e343c5876e0f1222ec45d08d9118e230862082c3118c0b0461f88c2188a22fc4610c3d0e0622f838086f7117c1bd437f88be0dfa0cdc18903351a0637286808dcf1c7c37445ef8e3e17ba35fc71f0d7d1ad638f86b48cf31c7c33c468b8e3e1a2a36dc7190e2d1ae635c86f68d8f1ae436346778db619da336c6db0cd91ade37d86b68d631bec358467b8df619ea23ac71d08e919d638e867488eb1b9c23a46eb8dd611d2374c6e908e93b4625f81ad831606b2744c45d1d112656209845513293af608e816a8c4b118431242f588ae0bd2726c41d1d79265e23489968aeb00e42ba467d832a19f2722c4b71c99080612082009c6b13347234af9832a39122b2c4671c69068e0c881a286030b8c18043db877a1592075c3bf01d506de0c981b687b30ee41ed43d587720f521a1c3b907b10b96172834285fb0b8c17e42ff85c60bfa1c7c465071d074e0ca81d2872311941c8438d88ca0e321cac465072918ce23386328c5b119c316463188ce18c2066c0cd15f108460cb82109c4b065c7124ecf82420a720b7c46902dd05a6234816882d711a40b5462f88ce18ba752c2d31d493ab62ed8eac9d230b3c7484ecd823604ea0b8c46902e13b2e00a811282db11a40b6458d9d2a171217ac3b90b1a0bd2764c3fd02793b1e232830707fd3b16119823b195d2d162b98b449d87047471e4b45876e114c1568b449d831b543954b458bf203dc5a24ebf87f60cd2391c40b0c8a1c8c2fc472f8e2a170a364c1091d45177e2ef85dd091d1aee38c86c88d071aec341472d8e5e118439686209d7b16ac2e94ebb8b0a173232fc1491c7d0f5e20b83d68b1f174c26383fe800f001c36d865e87a70b541e943d78b1e0f5a386c4670e193ae61fd813a8dab1b9436a46cb8e5e1b2a75bc5e1056f0adc2c286149d6b178415b8e669d6700f40544eb188c2167c75840fb832a03ea758c5230aa61894757ce5b0df939c61db840501ee15c422783c6932b0ee4738470587722652381c7050e052c3e1f583fd0b9d0f4e1038b0e85eb0bd41e94ead88ce192c2d3862e95df11a45774e2f88d238ba1ebc3b908ae0f5a755c4590c2d3aa60e582a29d4f0ee41eb47238b8a098e131872282173a6c2e241038216040c0124ea588d204a40a681708e4b0cec22046cf889a1b3a131c7250e29098613083fd04c51b3e2ec859f076e10142b686ce863b0c742e14e918b663a42751c121082e04f2748c4670c9a3a42750c42b085a0a7a74fc3b70ada0f1a386c2d50e193a761c380c89cbf10b42128e5e8d9f0f1c36786d50e4a1b9438a87310e56170c30f853b0be93a6e71c8714967f11a459f4e83828204f401f8e829d33106c09e4e978bb2393a74ace5b0e253a4e2d685b1091d3a462ed862e9d1f163c22b86149d1b047473e4e8b88d20b5c71743d782120f5a731c4610586398a744c409075211b2743c3bd08813a167148024863b0f7c18e4e79856a39e273ec4691cf93a0e23482cd1d02016c0b74e8188d20b3473089970292009273fc3f507fa39f61648e2e8d571c643554e7b8b5216942474e798bc218522f2c46705a218bc21f816a8bc717942f1848e815f0114086801b015d39de23385e705ae18ca73ac3b908aa0f5a739c3b907ad39c617883d29cdf129c28a4e6d87720f4a371c6e50dc539ae25485989cd3081c14d4e67840e0a7a732c41d0279398e29186229cc311a41668e5f825205aa588c41d1621397636e8e5b8e5e1cb272bc5ab0252395610382649ca305342348e2f053e048c09482109c9f11842d182c10c4138ae1838334968f1c943914b458e4e2d0c1e346d18da217e438c8726963b107458e4b438e321b4259fc2d3025238ba59cc7230e4a1cc259ac5e70b4e119c32782cb0c5d2c7608e813c9623048409e45818af21604247471b8dc61b9438d4b0f824216cc1324b038bb217e2577c11d1c5d2b9e2c58999882a173a4cbc14b02d5265622a82f107a9264e03786938d261c74333492d89a2133c1ff470f89fa14c2386c5e70b6618ba385c0451c5202a2384c4a70a2d1be606880a68d0f096426086868de7133429846ed89860722058c4af0c2902b6056800b01611b66096827a8d9b107409f46c5899a13f472a81b68d4f12d42c946a5818a017c1ff46a3898614c2350c68b0e3e1aba34bc41909ca1742343c18903ee06a233ec09503a519c636d86c48ccb0f84344466386ae0da4220466181ce1976022810c8cb70f3408a45d5809a0f4408a44fb809a13ea2e6c5cd07d2175232cc4f10a29195e0a8814f0049195638f86708c53116430a461b890e14c2309c06103a611fc0db42038316095c10145ef8cae001a2bbc4b30a2913fe27f844086070b8c1b383028aeb0b8425083c305dd15660c8804b048a068a294c36506aa110228ec71d0d45) (ReplayFast.packedGroup 6 0x14d45524fd982be2362733c81d02f621ca541c4330862399a4c4cfd910e517c62f8898893432a0c53b45f1934217c44d24a83950617c45454fe3819e015403646658cca3f6a7f0c05703553f7e232846901913f7602b81ac9fb701640fc81aa9fb305ec4484fd788ca119c29a4fd5826a01b20d5c4c103553f4e232846708d2236448a80b70fbd3f460de82688a73119423384fd099a14e27e7c6190ca53f3620e85d29f9708ac1178cca8d8300d417586c1014d01960328061071d3f2627b867c9f8f13c426683870a6535c60378ca58d8e19ba634c59f0c7a117a62ec55f0421310e6218c691966088c6b84c43988631741178ca49887085c10c8c42994f3f1c1178219194d3f1e65b82231ae53f1663f8cd7045e36b27e0c41508ae160c7364efd88b23bf27d9c3270956010c180485781ca024c01244098892117208bc4090752045a418c4e10ba11c4e2ad820285ff010c255832705fd171627b84b30a2d16367e085c502f605dc4158857103a20842c6871e8b8b171443b8181106117162d085c50e26396c7e1871f1f653f0e4438181107d3f067b085c50e26396c7df88e511fa1c7c46a4fbf9f8205cc421886b1f7e214a7e0c8911196229c7dfc2bd1ea13ef67b085c29f77115c22c84889a4f12c425a849a991f13f47a24bb988b2144430b4ba3991e2ee469381e117452ee60ea81d71771323e6478ca303b62dda7d9c82d030221ca64dcc9b1986075c5ea4c9b83b607545c04bad9a8a2eb40f08c9696f7326c7d98ba703b22dea7d9c1df1f65326e5ec8cc703ae35225d8cbb103b6078464d4bb1976207545c24015801200540874fb99f723eec6aa81db17c93eee0ee81e717513ee66e08d4103be2f425b3c037007600cc5b34fb78c9a3ed615a82de8fd7029405087ea9f6707946494fb1801e02a2645cc8b1a023e645c748db82ee236a484c64912113ebe0ba88de9a5701ec03b8024977734ac7d781d903ae2eea7d7cca703be2dda695cd2b191e07945d14c618036045262dce291e1e02a261ccc5b18c232ac1198c3898c308c41178c6098b735dc62d823b19413eb6022811488a31144052815a9e3f133478f48558c3a215c42a4fab875a0e943ca4ef1829a0a7c14d8ef102d9111e0c1881e8187111c1d2845c8183030c06080249f53159c4ca4fa78096013c1ea4fa5836e16c42668632925f1424285892e9f470a6c14f815103a5108e211837a9f4312bc2c94f9d9cda3e747394f9f9ce639b40738f9d809a04327cdc42b085a0a82382c4130e093c3e022804907a938fe1508f0f0535049e091816f02da049c71f4f99808e3d927cbc08b018d3e56164814d053d3e4e0a6816c9f230fac1fd83329f1f05ec43a4f8d82fa1e220a4c4870b2d048e0a4812302d53e2e31d886e84bf088412f452d8a5a0baa7c4c8c90c6e232a7c3c1231cf9098e2e282630bf93d0e22c8f429f0b05fc4074f838cda1bd27c0c38707613dfe0bf81810fd93df631e886a9ef718f44094f798302202a7bbc5e1053d3dd60a782109db3158c1084c07824e3b624adc0f7180e057c63e48ab8b42167c455491792b6149448b4f7385a218ba7b8c4870a2d3dbe28685fa926315bc2b689309d9700247654f6d80963dae25b81a29ed3135c3104e5d90d623f40bc88128653102c19448558b462152208c6251cba1172194c4050822218a18fc329063e0ffa4b1c445076d216e20084070806216a432c865081a258a7b3c3af06d9045e08b845c9ecb12cc0d14f5f8c9218f449b4f5d9ebe3d72760cec116051fa62b887e89ec7171438d845c90af167c2d088569ec3167c2d0894a9ebf3d7c41d817d10cd3d7e0c2817911f13d763ce87cb02f6203a7adc29f15f20a6a7acc4050ada11340854f5780fe048471e472d858e0acc1038ea0822f1cb436e4111822e00340884f55841e081c2cc4f53801602027a8c5230c49154e29185529e9f02540124605812a18127a6c4d50aa93d2e16682b3029a3a94103829b1de20a7a7a4c5d916893d1e27b85769e8b023c0e94f438ace39e27a0c4e10b993cfe1f583e9058e395279ec14d1d693cee02381a29e73137c271848e9e6f13c42474f3589ca174a296c6c70d2114ae296852b091d3cce07b8c789d373a6c2e14f318902164a797c50718053cb619f83728abb15742c94f2b811602a2794c5e70c6538ce2638e329e4f0c1c1c64f2582420502791c43d06e13c8618084b106e13c7e03081b68cf303e433c86ae8c97192c2ed8f1d8b4e18b278dc20f07b53ae61f38eb88db7168c76b46bb89c2123a18ec6bb0db60c7278cc33b07293c5e25c84889e2b0ff40a04f13823a0502788c3070761042e08583b69e1f158c7124f0d9d8217d2785c08b01553c2671c83b69e0f10ec1b94f0580b60202781c2d71dfd3c0600a810c9dff179c3174efd8bbe110277dc3331df30fe42e94ef7808a02a277ac42308bd3bce71480aa85ef01f417b832e9de317ac33e4eef8bb2167c22f4eed807e0202775c01b02193ba62548e3309021642773c4fd03a53b96009808085cb13e41c582e49dc7010c17e431d8ada135c18e4ee1895e145276fc33d08813b762ec85f49db704bc5914e3b888a15c471d4ed98246009276bc5d908c5166e19d838c8b2b166c23d85949dab1114322856d1c77117471d83b69da713340db46eb87b20c5c1284007800e))) (q (ReplayFast.packedGroup 6 0x26e60a684690bc2116422049a58ca2161424d47878f0e26941168237196d26966cb8de90462331a3c3cdb519ca08a46f4478587ea1102368c5730da20eda3c1c731168e2c0a3c0c56d13491df661c8c6d042e31223bdc43f0c2d1dce15a82c705bd1da67c88e3c8ecf326c5d64765838e04e23aac75502ee05d43a147558eaa05f439c475d82ee1ce23acc17f0ea91d5e0cc8b7b03c62ec2149c29308811d36341815a8bcb178430b40238c6a123c4dc87730c8e190401185e5091e1d343ae875702ee1da23abc2b905920b7a3a6cb351f6e0b443b281770ead008e3b9848f1372008a3a5c41507a9008e32086470c6a008c2f2c7830f0e1d642d3817703021d9c3a5811d0bc9008e4da864105c6004401187850eba3f0408a817703021da458e874c8eef106479a4773891e1ddc3b982b313721dec31a8b350f0218e43be85850936145c22c8eb6937f070c2e64777891e26e43bd80110426068c31a8b350f0218e43be82b505be1e04109802300320b1c3b68531036e1ddc1088523137e32a46ba82291afd26fe3c0876d0a62148c4df8215043a32e24dfcd9904ae34324dcc6490c7a1e04321877d136b0b2c7db49a7880211724d2c44d1e1a0eda35dc3d1060117f626e86ba8bef17dc21085fc931314242a8497388163b524aec0951dcd163600980a8885f002400980aa860701242588302864f10bc212832b064e0db229cca6103aa2a82218c433086214e42c685f185760a822c6c53908ca11a42c685f10192277a2f8c58d0a7217c416d89a51fbe27c44b9898913d211ac7eb89ef038e27c44f0846507ea119c1f289eb0ba6170448c89690a4e25724c4cfdf08ca0ec40e08363148e27624b9cfdf13e22784232843107e60fdc21283e512e6050409a89a708d627a47eb89ef07660ec41b1835d0c2e0ccc4c481bf13b5269e232846708d2397442188610a4e3f5c4f749a588ca11a44d281db019227924d2c46508d203244d345f19fbe279a2c6c0b30a7217c42c68fd7134a07cc4ed8a61037e150452949a594b62a6c0f581d5147606e450f458d8a720b6c2c68a4a8be317c429c843308620b6c15045f18a723f5c2f8846507ee0f944da8aa1151629840ea8a2703823f4c4d281410a423fc24dac43108ce10944c486150b0a248649086410c7a24624c4c98908ce246c32089229313119c31c86471239234e05b89108be314e41fa83f708d20f945528a5b15360b6c0ea8ac1143e07040e18fd30282174c31e8f5c8b1b11942338fe48a7310c42f8858d09ee3f5c7d181d30416007c04789890a72285454681e1137d14e62c68fd709ee17c42188fa30416074c00f8989011e3f2429c88d313b207844d348d38b1a3f5c27b81d3011e17c42188fa30416007c4c48539135607ec46949ab939e078450f48d388ce11a47ec815f11a526260e1898891a7119423488d28a733f5c7e4846508d2279454d85391356057c46949ab88ce11a47ec453983f607d454d8539146516362c685f105bd16362c683e50be210cc21883f508ce109441e81c3053e09042e88fce92ef08fc14f458d9fe617c454189ab09aa0f941fb813d0c6a119c23484250386071c72482511e1e159c2e38f5d065216344da89b912ee26f63c58183103525de098813512ed26e623488e504de20e24dac467135e3d847de8e951f7d26be0bb817b1f1926ae04781d308fe3924004803d033a26860db81c8931313dc0ca83f307ea06e425984d3091d210605c88ee907b28744de89ab03c627322f8c46507e60fd42338469084a0f9442081c1033a067c0dc81c305b614d42e980c909a620f472485f0907b065427b85c503a6145400f8e790afe38c22f8c46508ce14d41fb83e502822624212843108d2185c41e85f113423d7409a86451ef921067fa846505b629f421783f5084a0f944dc82c7051a09341278841007e071c2e989af021201fc1d989b5095e13dc180836d0a2d26d623283b3084a10bc1b8894f143a27124d7c03f08d2119406484670a6a10c44c489af156626d41d98ff9155526d621783f3084a0f94800837109f60cb24d7c4af09ee074c7fe85149083093c126846508ce14d423480c9137210c41fb83e50282072425488411ffe2872420c971134e273c4da89af026a095c0fc88409313275455089f1158228f40ab81f913114006232842f084a0c941b983b09567153455949b9937229da559c46508ce14d42a28ab294fb06f40df82db1fea0a341fb83e5028210c4126824f14fa12bc7ffc4f703a614540058ffd80363a3c0874a7d884a0f941fa85d307ee0504218861714fa013425a83d1021e164400d8ffb890e074a53ec3e507ea174c1fb814108ca10bc1f98469084a0dcc19983b1129e2ab45558a7d1ff317047ae4ff5851a3fd27fbcabf1542078c5134ff5849a3fce0228e4894af023c07d4a4794ae291c0ec8a9694af07540f18a569c97062c725499186360c4c4c84ff1826a03543cb4fef94c2075c4ea49b9937207845064a1d943a07940f08a969fdb1a3c336806c9fd311fc28b4a1d9422079c50e483d9fd211a47f688fb030220f27f6c17302ee21a27f5c3f707ca04f24c4c469131220727f4c469105222140bd88c89457148448949219242192448e49db93b607e40f689de93b7276c0f98a2a87b7082c1ed48c18a4a23027f3c8d911a714844694fe583e6) (q (ReplayFast.packedGroup 6 0x40142f385b3054204ac32b44ab89560c021a3c347062a0baa332c665033541ce054808d02d141c63d3889b02fa21d2837c8f911f618dc47e4bb190d621a431b886690e3191431f887096f72dec31f864510312dee409863710212dd65bd8bb103ce07745ba506d807a3922835c4990335081612b820488470b447db437f9cb61b2c290837f02be108a02dc05b1f2d318e631822f044635e2631cc6f042e318a07cc0e301f108d68318b1d0769087e83582351896087c6564235846a0874631506b999a31e41118d82a0d32ccc18c8dd2a0cf0c24199506584863892831c4190769418635f850b05d51d363a686d6a0bf190c4a4505d8c8a18fc4684e738c8a15bc739417185ae053477f856507fa25740b8420587c214747ee84710409416e24b831900e6329417547e3873e1f8a82cc85702d51c6e20584d71d121c6c2e15057883a215e0a0813d00b600fc42b4c8b99fe33ac0ee81d503b6322a82ac3bf0772045255bcab714fe16f455a50538c66194a3f3c7e7113a060c49946e9882e041c3744ea780aa00a4067806e9cef125c7258d8185d635de35f869492ef05342f38e7712ba0a82122c24512ed332e20b8ea69957332c6558d81045235da665d0531996085c6cd5053842a087465d503f832240fc0d1437f8d96396c1bf42cd859a0b7a828c4f709e60a82620c38d07220c340624b7f883a173a5b3cb6718822d8c01c8b7e988300c401a8c40987730ec1138cba8def0ebc37b4c89991236e41178ce89deb039408643df87720ef42cc43818b6618ca1bfc38106fe0f7c77a504f823a05ba04fc2e10d2a1a6c35f85ef0cda0bac04f806ea09b00a4249834d20970c641754c6d98ca31b411b8c3a98b7115c2c18e788a0314040e946e5837a050200bc017003a03122c3c587082a1b924b1c40112c503ae0a780ea878b10041e2440f8816103a4f4c41b13d1100e1dc8c5a863b100c18e41178c82045a728d0051ca10dd61ba85d29fff3ffc1b650498482411e2af85989df30f9c77c5045899a1c3a821c2ab205d41062d485d2935726ac54d503f8022123a81ec04b0345136e26d85d2a07727647b68618a07312bc2cc50378bea08b42fd50358bb217ea509c3bf077a0842312c1e11425108e31283df084540ce3238814927b1904323893ca0631904323887090df1904437496d8c8e19044b64d75867635d275bc6511d6d40be28485faa05b105473a502b818a0e3a09dc07f027502ae02380aa8277106c09d5029889217ea813c37306de0cec1d95025993e339c0ef8b8aa04711245815021877a165a075c20d01d5407e19d8390a03b19ec36143c5888a0f127b1c33b1ec60e52392c4650e49406e17d83d4901302ec404501986761e5a80bc36306ae0e3280ace3709cd404e35f86f09e4f0cec1d78f269d0f123c7208e869d373a6c1db4e8587e2047c742501186160ffa807c2a908a14036026832ea01700b424f819aa013039c02581148d77013435d4a7d81ce29f2803c2e911493c561f48f148413148c44840ff81fe082278dc57d1e3540160cb81950535400e25884af1cd94006022810e9fff12c428a4ffd88fe14520b0c11902c13fe624585149feb0aac77646d1889a1b427f9c05b00493fc6016819a8413053c1044f219e420db2489c913016e1f727f2c3fb02813bb628485f69d3f113474f4ecb9d963bb27b1c3ed08810be62ca843b0856157417c84af06d539ce224840b1ec50e161c283fe8d4f0f543538e729fbf1c0c3944f0981da3c22498c965126224d24b2c213126215c44b24fd9867219ca310c2c30c413f4e32a86688da303d43684fcf894e139a7e5ce4b00ae264a7dfc251095e2732788cf110ccd3cc623b8f309f7b366c11a8cba82773e4409d4fa3836e0c2c2668394821710140854f8d81163dc24a5c94b057a24727b8c05b01893c5e0278f168aab142c2aa4f6d80963d927b0c08b01893d3623e848b0a2d397623d8f7095e32bc472e4ca98c9a32a20d7c323035d3cf6073829e9d3f101474f4f1187c2069a786c4f30c65164e23c84870b253b6e23c84870b212bc6098813515e13b560988c72891312d402484889d9b329c6358c451d93085c62f4eaf87ca1102559c55f15653a5625784b107b1144e23d84870a25397676d8c6a92a731bc0978b24881f101420789528157023c0554e3b855617da6d5c0bb100d35fe25785909aeb0c341ca4ca98bb6185a64dc2cb0ac930761f48374975b0b2c16f4b3b85963bfa58ec3331e220cc2559c4b70b252aae1c88395060e0ed2552c4670bce2cec15046eb9ce6104c375414988f2052253ece2518ba11ec24385170c311ba6374813a94b7002400580c494973d340e44a3d985630340ea8c1c9477142c2a84a1f882e04047664209841203aa50ec3e307e204ea075c11b01d527be1f183f1027927ae1f48ec8873336e463783c31b5501d61d383a50732201a039c073000201d23c0c4050f0127a608f80790275279e757855093c316cc2d6821093bf102c71d471384361c4a38fc5a30e3d276e1198fca90cb0ca443242f788260bda38bc6390e2d269615c89a4934f11144d346bb896a1aea309c2d31e791186230861293b3092c7b642f588260bd2211c5210846187a4e7c59f08c50e6e74483a906f71b843818554860b0e6c182837a85cb110404b82e4939b0944126855f0b21) (ReplayFast.packedGroup 6 0x61dc800100ae066c835897d094a29447d98a4c8d0f01640fa81a688e3084c10b8a13147d080e87c8a4514921a1c52c825907de0fc40d28269087210dc21a8427040606a47ee81f512fa27747098f8d1d3a26c452780df05661f82101d0f9148a11c487d8203147d43ee1f783f1034a09a41de83bf0566084287cc439086e0a9c1504ff3807a0eec1df808b1fe543de87a8a1b03ba281287ac1e303aa2952879c9f90266261a757c3e31d5d43c6016822f02663fb40cd50b981c6199a0b2c38d02ca0e22715c4af07bd32ae23b84790a61328e00c801f018931de20d807f1c5525464a883a7074a1fe24a8c7f5075a25424edc31521710e2623283ed0712110211cc095018908de11c90f113b630f41188c76844308846518caa8443088411b50f18472276c114822d189143be0f68fe08c5708bc629429589f218ac2984293852a0a4a858c02912270374037480997b633240f28de68edb039c0874751922602d4404473f8eda1cfc0c18750a0b70c64176497781160e1c03080c685af0b5c4bb4e77805e39da811c02f20b51c6e324871a9fc700a47f1467785a219da7b9c12121610d1e24e83469ddf12947b94e9b89e239ba31bc6371ddd316e3288c5a8b5f17a42d74501813614022c3c4550b0d06d684b81b4880b101474d431d8c860c727b1c4651ec52a960a88aa49e3718ec81145af8b5e3c6a7b9c03b05dd166623b84810b5213747b98598a1db04cc03850b7997a32d42dd8cbaa16b07b40fb8d30a037406c0c2817f1191406e40881810f6d30ee61d87ac888f111c3f2901b0f1d111e22390b51135111e223901b830a06043d34f1388aa406a709c46908820fc40b54e0f88f242da6d7cfab0f360e9c42e4c87832a002c00f8095024d30ee0bf8181100130e62d5865297ef0dc41d982f306e52d165fb8e1503ca336a3aece171c2616fc6d74759826209ca3aac41d1e251d3e2008b448e93388c3a48e0e849739b412583d48e930f0c64347479e060ff474547398e721d5439c8e8d0e921d643a147398e9e3a3439c81850e8d1ce63ae8e8d0e711d763ae873c986714842d1845e96eb11543a540238906008a293c527057e30ca530cce71806075c6b5472f83b229822fcc5f9168e1cba3aac7550ec51d1e0c187468efb1df461c821b044a30ea39cc73703021ce23a7c7550ec61cf40c1874e8eaf1d5c5ba4237995643b411b8ca2a1db32ac1168ca2a0af162c20b90568efb30e43be8219044632ea48ac0b7122943ae5bc8ba503b22f223bdc42d0ef543a622b8e6ca1cf0ad428c4805814a028440250e5979a17045fd50e384ba39ba870c2311d09437e070831b00e53afe71e841b1d7d412625b9048a1bb029405187a4a1b7060c3c650d9994e31aa86bd0d718ca04d457650d7826204bc58f4f5b9eb6074c2438210a1ab11643924fb585923ed2779c44106a63bca82bc1090685083682b820d210142ae08490aa9f4f3e9c7b5414382860a92832c55f20c9434e08f8140a1a3070c12746298bba18a472e50cf85b23eda825c02f2095433616782689ee710542e9467782de05b41fe843f1ee502f60f580590d0a02f433b869aa19713c4770416582ca024c620cc41019106be1ae81aea1930d7405650c7826600ac03850c5882e39b2861c9eb1f99430601e8f2aa17f0f8437a866f1fba13641378070840b0c64017850b1ced038e0718204a17b015c76840fd878603f285dc6c70cde01c2830c07120c219a285cc34901ba1fd2411c823014202943ca50b7890e16627c1c4d91f0601c2401c8030142028c45c501d8f4e15bc3db4803900602943da40fda03a03f2123c2471ed5208e3c480a310453bee20c8efa9e6b10642d58f34a16b05fc42450b3980e0ffa858c5b304d13dbe22982af1edd42be2d38efea15b053422050ab8b1640b284dc4e5213542a622b8440a14f11647b150a38536428c15050a5808204e2851c14f18b9428620c85d2a13f0b6c6a6509d8236399284dc419066942661c38534a12f065c0c98260a097125c825509581b63f52849cd471a1207ac614509188aa0bc41b5508f9bde35340f68d10821715c4085508d902e18ec40750478b56107472685cf0952411a845ca131c4a158c22048f580fe38f246ec8f511b923de0cb81950549238e71c8e9e91c323d447048dd91ba238a04bc097018d23d647b88ff0ae623d247bc56f0ae223da7f8c3190d8123762b688dc9db711dc7fe480d9db63b823f4c80d0fd21e62742c4a31fe1395e08d8e848fd315b43f442d385a6395a7dec41508ae13126b7c1750fb1328665085c10b7a378a650cdf10b7e3792636c639123508e663682391f7908de11b8ca0844308846554ca39ade086c1188ca29adf32bc1128d6ea11323540b98842a10f1f6444882c902ea2352842c5b31dfd420e271819f0391404e20e8f349c1300ac24a831907860bb480984d899ab382466b849d19a93826252849f1c1142062d58264a05f114c157902ea0b30b1c3e3c2b305bd1ec63288eba8f331ec43cc8e8d0f8d415e5888ecf007e04527bcd05702dd1ec67bc87b09b4b0b6416e8da4a09f3b7c2474e55a0b2413a405c5ab1ca91f1e3e3880b02ee1ec2262c6150b9a173c26285dea0ff194483ecd83199a085c6ce4079823e01e471e507b9bd6333483cc1d91a9941de25385cca0eb176431c845e8257)))) (q (q (ReplayFast.packedGroup 6 0x3e9c7364c638b562c3c13446a389e21a8a625cec921b1212e631884b189531be00d800d015131860058c60940f086c503423b991208ec1188233189508ee637823b19793de6320889098cf368c633823b19613dce25685589e7f12dc79d4f378c9e42ba799c2cf1ee5169e2d390a09d033cfc09086e51d013cb60848138939f0534150461b8902186a3c1c5d90f06273a76cc29b1db20a82780c43d029e17541b94eeb8b4e18ba771c455082a39b273bc11d1ef23af2715c4551e5934ae69581389c13179c1524da5842e086c674476d82221db41274d8783a6334e280815108812ade55b8cd3192a077c5be4cd383ca07645d44ab797ca333c0eb8d54956b43ac0ef81e519211f1e16487c694bf17f42e64a5d812a031a52cc1c106b609dc0e1833494ab11dc7f44a5183da2922527ccab0d89293622c8370949300a47e54a4588aa1c921ffc41507fd290622c836c8057015c725831b0056264a432c4b30ab10ca643283290802101c4334a3f9b4a334c10b8d8694533b8428a84b3044126c64d88838940b08dc223497d9e5600247cb482f92fa20ba4fac0091e0127760b989b182ee05d43cd495b8ae6256a4bec17302ee2122417c82f0302237a494c17f0f91244e0c187ca8ebf05dc3af484b997a0864656484782ea1f923f0c1830f7906c60d882688eb3002c77546ef82fa1ea236cc2f10ded05e60bc87b28d23060c3e6467b83061e7a304c1eb03e634322f8cfff0a3114760888f32896b0ef41dc86070b21128e2518aae895727fc55d83c31551128e55d85bf150112562f98ab4891309d4239c6b10d3111c631a85c1156d11be27884af0c0e14521ddca85078629ea181c3f107c60502124c3b907da0f8c199833506ba3c5a089c14102250006124897d0002281418189d913ea00ac0dc81c3145229045288057097e0eec526831921da199c1f081ad04a6095c1008a3e8777015c0008a0513b227d401583b904ee3b141878213048243b485c8a3e860709240008a0507720fb41f783e314ba0c0c0dc81c31452290452885d1092a16fc1dd8f1704ee12e419a855906b60d745228a5503ce26c21ddca51097e25f402b8001140a0fb41f18a4d066600bc18c84d90dde1bd41f0866d035a01c41358257125208fc51f4303948209244be89f50056000450283b9026606e40e18a2914a2015c25f84950b7e38245268277061e3e0a124c0010382281201bc4c3006d00060008a4081f30c6473b4037877a0eec2538f36800303e40008a2903260ef41dd824914b213340de897d005a00dc278848f0922129c257819b14a2297434685bf0d6204d413d4037806e43d452242fd89e214ca124c0011452092452482db14be06fc2a08a50849300dc21c84370be100de1598001145200dc0de897c806f09244fa80f9000228a41f883e300d204cc09f8037037e29741f783e314a217442df884a806f03e41f1824907e201a409f89f5026600dc0008a29034a2954805868f0cda0bf44d8830313ba015406a806c860701a40c983bb077e0fb41f18061011600940248a4d037e29441998319108d0bf60d28a55000228a404e82fd037e12d4528854707be182452f42fd949a129407c89b10066066c3478671000228a452a904d037e2942124c3b902220fc41f183bf022a08a601f814081f3084c114822f046229144fa8a5d040603e44d84203808a415207cc0f9034b183c71540f983ca2952000c00101f208a410b8a4504fa28fa07cc3b9034a1a3c33680f9094a127c2518499149a295452e8a5106063ecc4d8897d0066015c06d806f00da0c3c09986bb13e903e60d2868f0cda00041018a4d007603e44d8824904ae28fc0cb827d148a0bf47f9897d00ae3f5409a80e100e2293c18790f5064b0d8c1da42fd85fa0694000868d0d6210e41f8816905b6071c52f83ef07c629442e985c10db23d7217ec1a50406293401d89dd00b21a3c336897d01aa3f52124c0f91362069434686b107720efc3ac827313ea04b480040f980020694344851d0406293401d82fd0d1a19ec0f08a45064a297413e8a3f049227d4098815301f1092601f824920a90c96522827d0e2628fa17ec1a50406293401d868f0cda11c44be4203840626c417e81e114890bf6347866d040626c4237800107720bf4244897d1f660c947718a5106020d6c23b847914aa151c52f853b08e62962244c03308e3015c84a446f808601344be89f500ae036c87842fd840626c40198a4f05fa010c026897d13ea015c06e90f085fb293c4d886910d721a3c33684350772109c2378a51097e11c41878f2105f911c626c854d0a92150c2df8a5f14aa296452e8609219511be1dc8fb3095625f418780571225080e34886b90d1e19b41dc804908de293c1018a511f6612ac4be830f005a015c09a807088df01241dc81af06ba294424482fd097e297418785bf09b1080e1dc83030a9229520d2c001077206940cd803b006629344d8830321ea0b6452241a587720692000c3b900020696252849f094612645268a5514ba294418189b103c2291430785191d3620341ad8a590b8e293c2a28a5e8003000434c86b10d2a1a2c1f783f1034a09a42388a4904b20ee41df819b004e00dc4fa8273025a043a000c3ef07e206941348471149209641dc82030a3a1a240008ed1035a2944237819b007600b45268fb312f9) (q (ReplayFast.packedGroup 6 0x1740a2910f0bc20ad41d38175101e1fb42cf910904da083c35543a78142203c3f682b50582440a0adc05d02b619440a286d718b61aac07b8e8d0f92028415a911882b701740a28403015a411c0ad8e8d056a23a43e483a717aa3d5c1da4403828a056c02e910f1d1a237c47c859f08b2178420186ab089e03dc2b8840509ae43e2201c2c70ec61d8409083b9082e3ef40758f25037a01dc13480250cae444a0adc1450d06051436b910f028a0174050815b11f223942cf810b04da1aac15a85e1041f105c53b8403177d056e746814480bb0514887805d02b6083c193c1751021083e0a385d9041e05d43f2880110ba3dbc588872b01da1a04807420f8bb2051c0ba880f0fca20042da8f6f058219fc39587ed0d561a0475180ed08a1056e0a284631d1a23ea02ec14500ba2124408405d828a18dc887846310b621745888ecf007e03b42d581210e861d040a385d908a61074163820d210209a4107805d0cae24b41f98465205e201c390872b06fe1a041cb839d02b61fe404e82f1064e0cb242ec7e508a61fb408cc5090231216e0ba84628d073a343e444638c6e0514887868308c61b5a341c1211d9e16ac1638fd088c73a3447285a30d061c8472d84631dad1a0e2ec8453208518de8878637101e1f9440885b50d061b5616187d88d07051431b87e5101e443c408856f0f061cac36a8e710d56105c3a187410f923a0c3414637828a18dc424ce8d02ea23ea31bc14502ea18dc36bce8d11bd18de8878e8d11f215bc3c187211cb618dc46a4683a21e3a3447c88e50b6a118e15f88d488bf105c7628fa7218905163cd8175028a2174424883908c61a0c22f88668d072124887859f0d061aac33f896122091a0e22b857c88c720e40a2885d221e21a42ec8f6f0e42396c59f885310860f7615f86da828b1e6c0ba8849107205141ee886908bf194415a90fa87bb212488785d908c61aac7a48b0307ba216c3908e5b08be2cfc28f88531e4e30cc4304463a21e115420a85d91f0e2cfc7ce88530ace168c3c187211cb6446c23141458f360284424910f10ce167c72886ab089e03dc73891050dae398434181449ca3219c760886908b215f615a85e105923e1c73e8e5107d615f47ce4ec1a21e21242da8ec122370afc421511997ba444463c485f8a12142c42f511781ce3eb288accc917b6075c6a5510fa1fe443a889c33f0f0944466378faca21f23f4746886a9d0704747414f9f93b23332092cf9f1f3a0494840510d8e42396c38b50579f7a415a885c175101d4426085910782ea1fb2882c8490216214a881c26d1b1e440616d8d9ca1ff05d44094915816a245287ec12d088d24b61dc892ca1f7316c28e4b038ae61e0e2298b028c6f148c31b45b58ade16d228ec51d0d5516d62298782821709b408541b18b6a06c287ccf5711cd43d66a38dbf03d234220a2c14502b53ec600e8fb0a1db16fc5f150478142411a201c0ad08aa100a665c455199543ae180837291c3002c47044e78bb240ba18fc31f09cd433642782e910a1238619f8f208217113c07b810a91bb237447050a78b1220c215bc651056d416e24b905a8b6716cc86640e38432038a1edc5e907b512d625784b4956709045594347805e0d1a7dec41721d506be02481ae813f00a404f42d58b063ef2095c2d50255395e1fb8e56817b022405e46298c52126a46ec5b911b91b4623290a6880f101c36850ab82a20cfc74340eb820203aa82bc65721b10bfe20e858b021242ac82b813913d60bfa875c1071e253dd614d8f7505410bfe17f85d0925b24b486cc3b90b0e1154827ce41209d3b7e2d48e7b1c823b7a808c7250bd6390473d9010a173139477d47338a0e1cca12ec25d0a29411e05288009d832cfc4294e4f86a602b248bc1770f15243e2ec8e4e91e73b041db42658b5604848238264918715cc4b345e38bc63c7243fc52b0191218e68485471a150b9622d82e48e670e942a846ab8e661aac4318e8d10fd218e3cc86ab02fa230a355c6ab11e61cca412c9170a42148c487473390c6209439988c2a15b2aac1d848638d56218c0bf8798a1530e54262c4290876185215cc2b908b216144d28511098923ce74688f302ea1e62740c2c71d01428615982d7859205340b68e7f05ad0ade22c85db056d42561678f36a113190438f4f6987523da2106c1211016083281bc5d90e3e393e3988b47205d28ae328877292c305147304733830a1e62355c1830f3117d6284839a84bf097c2fa8cc503ce2e0a2fac1e303ca2f5a12fcbf919ba07846ef41198bb2168c08c82c11c9e1cc43998b470d5617d42fd903704bd0e261c489610a4a248a1c4c5231455025e03183ed08820e2404b456388d208445098563215941ce5ee8deb2003077c6a64da583be2c8a55acab51a7243ac0eb8cb69af310b41514cad9b4a35e465682311b1936966d28cbd044a36e27b5cf651ed6126a2eec5dd091d179615a85e48bbb115c2ee857d0c293ffe1dc90a89f873f0c0bb8fd49fe742244484fe9801e008408a467f81ee39c433f900e8237046c08a4fd582f620aa7e5c17f10251d3607b844f0e9a39c27c1c4171f053ece7d9812f02622c227d9caeb026a31427c6c03d218241ca7c1c4571d8a3e9c8744d3d88ae0f62696cd2d18a234f41138d249a5b3e0c62b82191a593e0e119821b189d3b2613887da9913) (ReplayFast.packedGroup 6 0xc84275c1c116650c860e28ccd008e06e46888959191e35341a2835d1ba603e40f58f2b18610c5e18b81c319990c5e0d588491bd6070c66681c5991e41e20d5c2f5068a37bc0e281ab03822ccc1908de509d6344424f8bdd0ec200a418b8c311f92423c07c8fe11ba61a541ad86551bba037405343178052033c18b44eb837206aa0b3c167039d0c860e181ab838a37bc17a8ccd035637941908c311f9213aa190cccd035637941908d11038a37bc17a83451fb61a5432a86bf09322f743b080330df1126624c834506c60d9c6ee8dd30076222a190cdef0356379466681c505ea0c84275cd4d03ae2f7424fc36311590c860d581c51f9230c452b8bdd037a0a666f282f5068a2ccc0678309063641a41ad8ddc835733340e28def05ea0d140df8d110532353484781d717ba0d8c1b38ddd1ba606ac0e38b328357129401d8057062a36040d5429985ea071466681bf1a2237bc1a284f71f9239bc618829917ba1d8401980d1062d0a6617a8459038a3f246188def153e2a841b183571bba407c4dc829306f2371c0af887c838b37bc6f58299038a35340ec8ccd038637ac4af8dee838b37ac19081c512bd0c866f58ccd03ca41b45ee418980b2127c275834503561a540c48dd306ba0c820c4c6bf09820624170803b1dde1b9c33283c10ad6155c1098e6b1be10a666f78deb0532070c4af4299966637bc6f58ccd0a3634444af8def00ae37ac0ec8d4d03ca2f74016849f05ea16d461881f90cca084c0478a9f154236741188217045e37c46c18c790952157c71282970532065428081d30e7e110423f8efd08aa3d522dac2f5068f2a8454f85b5011e367429f83468b6b012479543479bba37ac6e98347062a1b1c77b866f218e31e229fc50106c20a4c16f451b9bd637bc0df895e86970a4c6e343218a7e377218bcfdb1fb2029a184c029010a3a9c7e980a685eb0c240e0834b015a2f743b08ccd05ea377418b8de503ae35347e48c311176374c2588e58862f33341a580ad111d0bd6666834b061202b45ee85b5072e0ed41d883210a320c5c3d681d71a9a3f2472c84af05ea1e644d386e10e0628ec28f90a8862f0d2c66680ad17ba075c6a68fc910b90c261a58b330bba12cc3628def015a2f743a18ddd0e72037418b830f1126374c78b8413038606e419a8de51a220c24528851b09ee35323a1c34b0bba12cc28c851709e61d0c474cf171d1e3b123a1c34b0bba12cc36283b50a32070c6f78b1d07d23ac42be80ad0e8522b62a18ddc8bbb0d2c66680ad17ba22b42ee8de4915b2ccc4568ddd015a2f7406e834b0ec221844948dd2915b2ccc666834b015a2f741da830f03ae24446a684af1f9237c46188ea70cd21a2c8708d9c911f2f742eec4a712090d260eb8d4c862f0c5c6e98349062a22b228dc4b30322177428d434b9bd60d2c6ee892d0386223a1a5c34b11d2070466648e9815a21265ee81e51bd50d2e0568bdd166637ac1a58c31019e142c3d6434b9bd60d2c4748de486972ccc0568bdd1bd616d41a583231091223e0568bdd111e37aa4afc53b1bc90cae19583b48feb0eb43fa49598a923772496c5491bc924a62588911999a24160eb8e591a9923a67c088c18a7637ba45dc0d310c1224e17381c30661223e0f28ccc91170c4c17547f5874a1fd2430c3130692125c360449389260d347f84761810e02143b08d4c86970ed46ee80dd06961fd61d487f490bb034461847438e862f7242dc0db17b921266e9834d01b61eb23b1c2591da114960e081c30a491d867e48c308e9b0e1c723474381b62cca292d0691bc90e8e34185210a46223a107c3a3100102ee05d8523041d02ee4af8525123902de05b87af01761e9205bc0b5016e223a36bc88309ae21e236ac7c109ae1f2a341c8c111291a060eb8bdc8cff224c40e826f111518de05188ba8b6b22dc3d980ad01462f722bec7b90a461e92228c81d0a4620aa1d3c3a7136103c623d84870a2901762da857d089e056c02e812d01e231e43ac8451008a18dc086445197ba17ec7b68ccd03ae114231bcf6b01ce41f22fdcdeb093607947cf457d8afa16d687e805c8b1f043477a8f3c8afb0174227815b025a19442be81110b1d15f602e844f025a115c2be83a68b5f2efc65781d71a5d163e0788c6504e23e12231cbbf195e07946cb445f807a3b94054445181f63532227c05d08a2113a229c5090a162562228c05d02fe0e9c80d881308a6176482187211cb6114483a85a3167e3dfa228c5230fb1113e0968937126a176481787211cb61144227892688a31c7c482444f967e20ba0adc05d02b605cc0bf8b3f0f91101e801825c88071764203415b856a056a1d3c1731251083e290891082b701740bf901b1efe204c28484530bb217ec3908e5b0e3e1f620a2c7591ded01760ad884700ba083c0a28c5b0d5603dc328841d056a17845508a9f223231e405090471fd21d0c22c8bb90bca39e481d850f0af241fc73d85811c4a04842c7420f82b6211c887814500ba056c10783a7028e0ad41638175101e1d343558403015a113a201c5e1056a3ef4201844f8daa2f42201c0a9011e023415043a7828a083c02e910f0142203c2cf904701420e9c355844f01ee15c420284d71eae1fe21d3c2c7056a11643a18741013a048420b845f0b5e3c947ab81b1038e1fe471884d704bd083e0ad884702b6))) (q (q (ReplayFast.packedGroup 6 0x15f414a8a3b0a460b24409837782ee1f3a14ac7d90c821f7a0d7c1c30eae065444980cf0a0206bc39f90dd0fb21f6c3ea864709ba13843ee877b1df906be3a1888f0af502fe0e38085165a070c663802d1b2e2a5454b80bf1e5602b40248045068a373463984a5045e066c344868f07c219c417583151bae14fc7288d4921de379a05fc0851856071c59681c3198e00b46cb80ad068a0ddc6a481eb0952130c2638dd7035e199425280bf0529131e33980d7120a1f6c2dc8cc2895335240f580891bce3f6c277816782ce1a521bbcc8f011e39246f38ef700923f6c6398dcd0d2a08bc252868b0335037606e8bd5019e309a06ec0dd01ae2d6a042c1c3010a1d5c29e880909861c3c187c757111e26d459a8918810b070c2a5853d010a02b41878c8f163a32bc54c853e861f18b47288a50810b070c0e3853d12b214142858377032a323c0478b1d0e7233246cc81af1c9e00b40568ef71b9e0d8463a8133045e402c347867105d615d41878ded076612a41ca84c71c663ae404285e30c2e25b21bbc1c3038e14f44ac85050a16152c619862d035e199452884c3017e24b414ac90504b2330c484863d0c92246c748891c817f00bc6378fb11422205402b813501aa01b433386690cea1afc175830f07660ddc05f800b0022011461e8d2b21e224a43c640bf815a0d840548083011a02fc4b082951de525664ac8c8f165d39461c3897c9be303e46e94d819a0602b2037c05700dd235e46b8b5b01aa2b4a6bbc96d203618e43238fcb119522567bc8894984b140429a870f12ba30926bac0e115a513b621584ec9adf10ac7834d4b885a3c8a681c4590bc91dbe320876e9987015c12c81a70d321ac413a8279042604b40998145187919de33b8cc11ade2352660c18302ee1eea649c3b31aea0ed2040c5a909861ddc7e680810391223e64d895d0596223c4494c8d991a218a4b6d03110d218e44354969992625b44b4863912cd324e31e86490c8625aa629cc53192532be54b853d1535291e8798a749423291c5084c939bbe14f46f04c8da126151c6a481eb185531966cb85471b29314e2a085471bcd30f66298c3d03b231ca619cd2f1b2e0764657491f923e19243218810923f40cc407491992362464323891e92371924321891a8fb71f6c32487d8984b132c1c746a59a0e35140f68dd889a7134c3524c0b9f9a3c140e44bb9875625425bdcb7b1bae151c6ea4b7b8a9615346ef4b1d963a376429e8dd6963b15142a58de696070cec0324a779df2426a3a6cb0b0e9a2cba528ccc903b2352a069cb2915a6034c5724a3b9bce342c0fb8dc08bbb177468349f980c23e5a332c6651b99257e6ef8d4703be2f5a496c95f1259223e0fa888e936321846ef49618002278c0f58a3092bf257c60981e91831257e0fa81ef19d9256657b8b2d03b22c2a496cc251a0607ac6a04929992632340f58c0a8c5b18b46eb491183de352a0f9cde11a8e07cc61449059a8232fc0ec8dc091af034406d8ae48dcf1b9c5c848bb97b62e440f68ba6912730ac5ad81e51815223e65f8dc1111707945e847438dce1d0c0f28de703f230aa37cc6f91a1516d62da8d0a90c333140ec8d4690bb1d4446b481598561d8660581d918311d360f68b0087ff0ee41ff4743999207e460546f99722079464646e797b607e45ad46c19bae330c0f28bd48ce711ac84346098c12343467681f318251826339860903da30b2339cd4b03f23062332ccc103b2350a316cd4503b2330a2eecdd903f2309a2dacc8d03b233b22bdc4c30e1d15ae2bd89988a4b16642e644eb8f421e7c31d879a89a711a485944998e1a11b2249c3ef086e18b2037c02900dd0d961b288c7119e18ec4664365a0ba3e221a7cb7b211a205217ac2f510d90d2e2c08e7b0ba60f9c26943498b82365a18bca9d151e0f0c4fc42f59f16219a042c1951c81007e042801f038637940e08b3305ea0d140d58bdd0ec200a40dc8d1100ae0c5c1ad8ddd01ba0c6c0538fd300dd0c5e17a8345010a007c0e08b33038637940d58bdd0ec2374c834849701b61b020d5c1c116660d141b381c31ba637940dc8525092e00bc8258d111b3a1af433886c700ae12fc85f401f999a021417a801f16660c5c6ee81ab1a9a1a040de8d11199a430461881c71bca12fc24c8d770d0906ae04281ab05ea2a7c5508fc914ae03ec14c8c3117ba020c22c836501a63a6c6e988611bc90c5e04281ab05ea2a7c550836306be2f741a4829989e2361c2f085e71956145200fcccd010a0bd403483171a220d2c6ee801f1a9a1a0402b802d068a0d9c6e984a5062a0bac363866f01c201ba00fc08503560bd454f8aa1032a3f2452b80fb0a0230c45ee801f01320a6425384c31dfa3a6a1a5c069199a021417a836317ba0d2404282f506c62f741af81ab09e22a7c5508fc901f6361c61880990bc2438c14c431780d206ac04284f105ea133417e853106760c5c03283398e1a06da18bc08503560bd41b18fc717ba30c40df8298810b15ac2758deb062e37944ac83171bca16d468884bf05ea06ac6f581c517ba00a41a28a9f154217746188085019e124c0538dd30ce60d3c1ac83391c961a140fa834b1a9917760d582f51bd60c5c6f281c517ba257480045b5837215ae66682f5035637ac18b8de5038a155e0f28bdc86433a743a6909909923c0a0e2c1c5199a) (ReplayFast.packedGroup 6 0x16141f183eb0676361c1c78363035e070446b80bf0102004465584f10a2a14c424287390c36297c2c184c90eee1a8c7e686010c1a16142e983eb1fae0f8c6c381af13b2070486b879b0c821e820d7c4f10a62295429a84cb06760e3c1b1861b0d463f5c0e485af1d960a540d7849303623dd20d7c4eb035d0a567eb8447052a06bc49481d70c5516367628a410d89059e3008eae817f25a4040801109e21a8c29a85311242016c2658a55017e42640b381c10b6216342eecbd501b62ca22d8c08b1ca5059e008808112d21a8c29a892100b613c429884cb14aa02fc84c8fc902ce43043b3858d81be15345eb457d9ebe24ec320893282cf004404086a3039102fe19d84591c6e0e3c1b180bf1fae06bc05088d709d60a6477389e31526059c74680b50dad13ae49481d701a230620d7cb9113762d6c14c81ae846b0d8c11a84b10d890d2e58581d715ed02265c88bd715a603e45e9401199360042011c4f701110046008808109ee008c4b481658aae145205fc1c111ad008e00880810e72008c27b819502ca020400885e101f6026428084f71e8a3f2402d89210dce02841a584590da213ac6868a99017e30b2275c5230d050d2e00880811f92008c058843b0bb905962ab816482cf004c7a9416586961732069c639126d008e0e380230102129c00884f7032a145439c85ef0bf902262f08d86804725a404084a7002213dc0ca8fc90e121ce422c802301120d4449080fb0bc2026436883b309be3a1c5198a9b03f22792044c0d300b5008e0408a570023008c0e080890102008c0b2802302ce0044044857d0b9a03244ec874d1176435c06d813909d515f6011804701923cac30443478bf619041a340118112020401184b30322059c75d85cd1df2068c2bc8011009e15f477d850f09ea0ed41c6894f0a0b3754277c5411bb1124e282908686933aec7cc41678386008a0b2c4b308ce124c3258f1d085610fc12e40dd9efa219a044c0230112070464d816500b62f6c06d8b2e8113008c0238f2b01021ce430489210b62246202dc34901b9008e64d808100b644540b284ef011222ec2a085230b1a008c0b385fb9032191c1a340238aae17bc28780230af916363bf874503061d6a044c5570e7e03242f7850f011215f652f85fd069513be02d911502ca15042a28767076a139429f4165924222ec2a0852302ca059e06d874d038e34240f68d4682cb0d2440940c98192190463640c9923a191c49140898ede1daa02dc0810112059c056805b06c602040b384dd015a0da41ab84ef0aae145427982df02ca0b2406444ef8e7217bc2c6416783122484352846b0afa0372044c0810c1224842ab808906c616d2044c609124202b480f8089052a10ec1d083ab09ca242a044c6091a0e35146ec8c2709de3f6c0448166887715342a28de0816342b42da8429087602c22f7c5790c5116d628b84f5215916c675885ad0b6216367d88e310159016e0e48ef9202e016a2bec0e121821d322abc4af20ed14fe6628bd703ae351a28dccbf1a82075c5e845058c8222540c08844898f192443743498c82192440b434790260c8631c881083130d8c05640dd9ef6203a040c0810372037466680dd1bd606241908c8f0aad0c8606e851b010106260c481b90101062683d80dd8102062419084cd09321c3a069c0dd01a50626040818903721d5a0c4c18901020c840df8349068e30aa1a4c18901020c840df8ddf0372071426681b71866170412981bd165a02b41a28c6f00aa2dec8648dcd20960c6436186c70d6219bc13a8279218e084c096865d1879062604081b90312151c430434792ee2dea190c18918a50716004858c831306fc040c0811a2237ac0c48de5038a35341a38bdd0a7615246f78ddd064230c40f28ccd03822ccc6ce80cf1bd6007c284850b069207d46e382c7051a360c0a9825718f217ec3f843498fba340c3ea4347991e23020e2c53b1bde07140ef8bdc838b07140564189810234446f581c3038e333459981d91a9a155c02b8deb191e02b46c08def068e30c40fc8188861f0b243dd4085811e394a040c0850102218a0c5c6cd07fa3f32040c0850316131c629895d1dce004c0058081038231941a485470b822f646158b2d019e0c3c0fa8dc1051a0b1c1658d7d0e1e04d412b84c90f223f343f7434998522f5c5958059019e0c3c0fa8dbf051a0b2c6bd870f026a095c25e8fe30d2606b2187c7db166a0a52040cc5304be0c3c2a3870f17b202044b485e508b20d2440144c7811e3924729803d0391062e042818b098e2dec6298e9d070e0ecc29a85a708460b4448c90f51f72151c0f48d48898f062c3ab81c1010a257c646854717b230ac59680cf0f4a19dc14a44a99e2a3f320d7c1eb174d062e042818b12fa2dec1c38c52831702140d78ddf1a9230ac25f86850d2a1afc0568345031607042548b2c831702b41a28c6f1a92377c25f8c2b0d0a1a5435f868b03d60164044818b198e2dec8648dcd05c203e401d8eef165a41ac2f783c1007a084c0778115187912a68258dcd21922dea0d7c547010a06bc0e084a9015a30a48498b7b0a120d8406a829519521f72254c547165506be2a389b0817f07d40fc8dc315360a4a042c085017e342c0e186f9191e14f468640bf838616d2042c1c3017e1d5c0428bd9038e2cb454a8a97035e25744048c9b01b6)) (q (ReplayFast.packedGroup 6 0xacc1014431856610c22d6c4652021169e1f78ede8b33007485542b98ca20ae22c6c42d1e01162615990d0828717ac0a1458587c6174a2bcc2b31f7d0fce15989cc812f0fcc04b453394b23c5a275c5991e610ca61948fb509d50ca60c0840709d6184c86d82b30ca2215431a846908960b240a685e1054214047ff83290306148c3c882bf08220e5c1cf83a91f5630943cb8f270f2514ae15980ed01e609442c586aa8a0b191c39944eb89d61f1a277c4e514ed13ae7a5863509d6060433d44eb8302060c3c887a10f1a243c84440118c6a004218ac1ef0629134688588f8899f047472a449f914e441c47244999a6204d458644838242202a226c44d02ee05f43dc444d910e060c3e7443b998221cc0be87a4885f04747c68ef70271101e2038181030a1ee2203c82b0717060c3d04387976a079464f43398a12153a192c5891e810c56442817d0f6d066e0cd86a104f50b360df8c62852b162c20a86fa846b26bc107c9bd030a06043d141f9830205ec22e83a910f106be2b3856d035d07be0bb869083d705dc48941af99961aaa085c5a1021506ae0518f2e83272d040998c7e82cf227c466826d1151035e59c903481630ee42034081889a23ca02acad11b4a2c22016c21304f5006600c8011166606fc6f2802d00aa02046f781eb10b502060408f1f00ca059c8424055802202040168fc91a9a00640dc8ccd037e379402a8def03d61a0202ac02d002200646ce81bf1bca2ccc04084f11f8e3c7c0328ddd1d220c6c86585150b9a328425883310ff500b60088b33010230c401680d7019e37740c48bdc805b004459980190372333401681bf1bca064c6f788ad00222ccc6188055010202c41a2835b1ba641a414a4193802230c400c81bf1bca06e46668b33010213c426680650a6612646a681931bba083c18d8235160607bc0db82cf1b8d064e008808103121a0200fc47304e500660088d111666007c04081931f9200646f281ab1bde423c0f58bdd014206bc45641eb8022020424f80ac835f0044599801f01022924052906906b61f520d5c0111666064c00c8de50102007c0d78ddd041e0d146ce81c901c204d40d590df20462f743358dd302a61ac47628c7904262764650827a835f426474e838708463b6c17e4019802202047e48d4d1a22015c0e18d9d199a00646f7908f1fc2075c34d8bdd0cda022c0568ef706ce0d8c63c8dd31bba0c5486341938022344459980811862064c0d78ddd01ae07e40f98de50636083c11a81f503d6371c6a682cb184908d63ec87d3073e38dc3eb420f8022377459980810d8a02b42588bdd1ba60cc44ed41f9802237746188def03f20de43ec87d707520e4c3e941af832600446188d111666020411a8de5035e37bc0fc82cd016302c428c41af80222ccc6888193046a37946188aa1153e02040d7834506be0d6c14c8dd3041e353211ac0111862015c04084a703863674666802d03e637bc2da81f91fc20d8c1ad86950d362f746e9868b0cda033c252819b1d9201b20f9c4a70d8a130c80a82fc832700446188d11166607cc6ee80d70326379453b8ef906361fe44a8839f0e461fda0c9c0111862007c040850309aa13940c98b350d4507ce0408557002236746188d11166607cc6f281c90b9a276463c8133046a37bc2da81f9059b0d141ad8df0846b00446f28b3301021b1411a834506b62f746e980cf204507ce008801f0102140c26a84e5064a2f740678019032737bc0fc87d90fa6112c1cd40198d4626d474d4011859a064c008801900c202040f989691db60ce20f9c5191f9206fc2e68ef9219607ca166c193003202047e48011037e01841c58e9100ca13ac1668f60871700440c9801901023f240df80611e3e06dc2688a5503e713ac80b89f8832706e4008416789e2133429882cf1e3d019627886f2803300440de816700ca006464d896882cf0044040855700ca1ce400c819302ce3ff4242416780ca1ce400881b9037e006404080c90a32059c0f9843b06c613ba032c011037e006404084f1099a0bf4298838b1232247c28c8499067638dc217832500ca3e8c16784830a9a351461381ef1b79120e6148b2b01ae3752217c0190bba0e2e04084f102ca006600c8011032602041c581bf09061ce42d885051d223ac426785ad036e38c4217450594ae1614490448389e2133429985311d2206240568b031da50e2e46b838a8877150488a438b803226d402d4019802202042ab858d0b9a15e400c8739071610ec282438b832613c426682fd0a5614c200cc0190b4e3bec39c835b090602c200ccef903260ed41d9850f06a20e54266853107163ab416780188bbb235c48f45b186c602c22c6c1bf0021059e0c984f7037e03ec280809902cd16160f984ef887613ba0b3c5570b9a39ec28a860d02ce174a275d1150a8214fa1a5c34b15a5124e017905a890b155c2f1401980323b4a241c19309e21334655861b091d0e2e2c085cc8693177406f8d74852b35c4825420f83d603e20d7c6c50966072205fc7f5041e2542008cbad0022020427881af0a62132424284830a6a0e2c84c861b19561a8c05f8a5f0eee145452a860d0b06161414a8a410b1a3c8402181c8852b0d240e4803d181506be05f8081002213c47eb86a30a6a14c4655861b0e72121426584c914be1ddc7e685d30a2a2954300860d0b06) (ReplayFast.packedGroup 6 0x1cf20fcc18308920dac39586e31d12048447a87c0824b0b1c84a84150b56174409284d508aa3f0c2ee87290e06060441a83a50aa9058614a844902c221d444388730a120aac29190350e521c0c2a883ad0f4505860b08121052a10542d583b9089214240fc856707360aac7fa840d0e561b8c74488b51d8e0dfa1cdc8a11112443439d41f98a120a5420a85ab0892174426a81f9055610341cd86971169103622490350e42396c38b843a83f3228444487170a461cd4381833882c30a5420a84490b42159c2688875110e206c4398ff5081a148c39587290dc61c0c0b081f9067219cc1cf84d505e21bdc43e44d18a121cc415584d11fa9168614a84150b5611242e884d50b4221d444388730a120aac29190350e7b3f7c19c45a1852a142439882ab1f86134622490350e42396c38b84d086ff16847fa8721041e11340be837f0f5d1cee45085091db9134e1658da320e209b4269473788760af4269473385862242204c455218905862068408828f051c0b0473182f6207a05fcbb9017d1cb632087b28e471ed4085880e8e3f02d446946cf80b61b3c24142ad855a20e206ec17f01b91b3e0ba84238576108a31ec63d0d9d1c6e3d6811710011c563d481170fd91bee410811710a51be6435811710551bce0c188768ddf1ee40858812802f005c651887e8cf70c2433d46eb9d1a0c52366c4e5202601fc71685cd07fa0f4436646e7862a0c9c46446dd913e042c49a411b80fe23d408d813889bb1374820469180ee434a31ec6910f760afc31e46cf8fe61f3c15e87de8d8743fc47e46a584a2039c12743a79d121eaa19fc33f074d16a6361882689b716a420c84da8ceb19d4352864111a10b0636782bf05822352367c94b11f91b0e32388288d4b191c33a4327864e23ea350c3151191056e153815a8d27179c32b82a08d230b0431e468f87ce3f92344c32711911a0e47d810b110919ee49a86438c8624ca33bc185105119d6464863911950e9e1d389468ce705ec1d2887a87230e3c1c8830b0e1d19967c7881e898f0b240bc40dd898e037232fcb3f02f1192606f80d916c1149e5a88b3d07862bca05bc7a30f521e943dc87af016e149a31fce931dfd18f63e882c30f7d170e80d88288b63004402e44d182f620720f5c5b103d613422d8c8c70f6a168e0be88828b4321d40be87a6841f0e7c1d687ae82f3083c4d789dd02f2209a269c4d3220e229a269c1770ddd0e9e19f905e841f083c1d388808907120c4678641118d120e324863d1195112e22588cd0c8e231a225c6490c862322211c8f90c7a23f21b5c2af1dd90c3e1b58a5706d90a56163820704c2162c14a81bb049d049620a812485cf0acc1638eb50e5a16d42d8843900461dea15dc6410c922402156c649107504ee16382648217060c355813b05760ab44da8177022e112c3de87cb05ce1f3c07b8571021606042cf87bf0f16101409088f50da90ab615d813b0d561fa40bb81170f7a1f2c17387cd1ce20ab45a187271dd90aee0bb86ab0276045c3de80f7166a1f3c200844b0cca3d243e682b50ca228ac3df85a305be100415d830f1ea2148c39884111c720e941db8f430f850f4e15a862a878b191c320890286ef24f459a830885cf1f2c322863f0f9a26d43e7413b890604ec02d89b5123d04ee0bb86ab0906134c1bb8423022e112c3e587cf0f7e0b2c2f389b50f9a15b41738e3902750b9e2d0871b0f82100438a86df0b86117426a839700fe3afa09dc1170f96112c3df85a10f9a15b438d87c11d3e0f1407682e713d23e9403f90830276070c1f943778846045c1e9837689a7120c35581770802045c22587cb0b3e134c74087bf0cbe1cec39e861d0f76148c15f8411072e0e7c1d283a90f8a1f0c3e0846508b23c9c71b88f500f231dc30d8cab018a024c1f884df209d197e08b865f0f9919c6020803f04a1120e59a8117090605dc332c6410f9d120e3558177166a100408b87cf09061f343288eb720b211643df87c301861b7472d871f0f75120e59a81170f9e134c241865f8f76045c81b87be89070b1c241464b8c9223fa28ec41b0d9d141e358827289a7045c0c0878a8847045c0c08916861b098c186865e882709dc35d824e880f065c0c8824e87170f0c412433f8c8e19244a641179d1a060408b43098c8e192449c4117822e0b2432386490612108c79b886c861319041c541178306045a131c3b91489045e59f814d05920c2408b85e711ee3cdc211846908961e7c3c787370f3a1e44156840b0b4215bc085826d0e361aac73982630f260ee47458f931cfe0e5c6d7850308260bc41fd909108aa0cfc1b78f0f09a5045e2038183167e141c42a814d022e1784184846908961e3c3ce87910816042c3558fff0f1a0afc29184111b5e0e7c80c45078612045c15a8c5b0ca2192c154851c822f19ec0c1864b0f4217643a786ab167e0ab43c887a10f1a168c2ec844b057e1c7c06b81170e62141c3c98b470f2a3ea43c1464b8612111a315c2a900210bd643882f48c273d6c76c40d781ae4222306c00b01f518265e785bf180917f66508d9c86530abc0084309a1420ca2067c0cf0611149626e85248b0b0fbc2c245fb85661baa0adc2b302b5177631c84e687af0f5c7c1456b8b4a15aa2dac2b31cd116c61598a8284a30acc128424f8566093a126c2b30499069615981a48407))))) (q (q (q (ReplayFast.packedGroup 6 0xc1e15a82b3054e27642ac8f731c4211ec70e85cd043616fc6c58e250e1a03ac22788c685ef045c0b983c485db320c62f821b18d506ae4b288c2806b06ac01a40bd856619ea01ac0ad05660ad4497801d21ce00d2039c4bf017900d615a82b31d8a0b740e081c31b6e383470e8c03169e00d424b80db026a0c6403986690cd61afc35882ed04f60f042dc85bf0b2a38820e8c897022e236a00ec0ad05ba007415982b5125e439c0e881ab14c1074616e82d9003a0acc15a892f21ce06ac7018c0303a20a0c0758553112e029449241d1856624ac052889a83570ad4159816106ee24d459a864282c30acc06941219d46165208dc50b0a122512080c2b50e1a0cfa074c3cf08b5007616e82b521ce0acc05681010242046c0e8801d07620584074884a82c30b7402690b90e72013423282dd05b20ad4159800f054e0bdc1a0817902223e4c0a68b3f1cfa0dfc1dc83831f22137c2718e4108820f3c6568161050606ac0b38ab485ef3a3408381eb0d5616542b88160803b07445a284ef00ea0c1c17b85950476044420d801c83a30ed405f8b448243040401f807d0241046e16e82b3056a040408d834112d2149400481d1076a3cd427289a083a30ad487382dd015a040408d834112d20744277804d024303a409043418e8e05e20e8c969068e19d438c80a1017e2f145fa8ad9026a217a08dc739001a002c05682dd056a439c159800f00f634ac2468f150aaa041c05f8b3b068e19d4050810b03a1040639c82dd05b20ad4159800f0a0a0404073810d022a105c08d83411c4a11ec243856b0ae50d063868f2512d2071c726411b8a0a0acc08080e7021a02b48738283156a0b7415a90250462058483280eb1eae114c1da80bf1c29040628282dd056a0acc0808cad09f612ec1d883b50ac21ce423284eb001e01fc08d8079143e1da436683cf0cae0094271859306823a1a25dc50505ba040465684fb015a439c5a2856f017e01d403f851c820302b416e82b521ce15542b7848d017e040459d83470cea02840c181d188a62fd2080c739056a0b7428285550ade123405f80ad05b2439c159800f07d20fd478a8691038e195c0808bbb156a382410b83470cea02845c041018e720acc007865720aa1404145844108b60f3408083cf004a12ec2e681d10ae718fc4b4448d891a0ff447a456f8a0a0acc2b0c10d1f0e05e22aac2dd056a0ed424683fd1cfe23d40bc450585ba0ad4074884b024212344f58e7f02f10cfe59a833e891b2cec3bb896882430ed405f8c4281d30b7416c82b501d2123459f8179027227ac0908fd0891b1ce4159800f0422317423d84870ac208ec31f8969068e19d45bf817f12d903a687380ad05ba0ad47c380e902f227ac47a8e6516760ed405f89691689108662b81d716dd08be61b8c4503be2d8a111c421044608bc65381d91a49108662581d918a2085c627421d923e3bac1a34215942e286422041b58a1623aa0cbc2b310ca42947b2407580ea065c1cf83a11001065e03a87ff075a255a010cd3f1b6e077c5e7401d807e4032007c21505ba085415a84210e720854246848b03220084007801d08fa065c16c81b50a0a1de428a821d0a12362c6db821719cd154e6c582551b6d141623e821505b2122c28a8195032214147d88ab48a0b3ec40ca8191032e2eec12a8ab6843b1dd43238778842b401421082db0a0a3ec40ca8191032e2e8c0ca8191042a087464881db16f114160c88197002233346c182172201134616d809688431d4c3b881170ebd034e49e80d31269103639c81951e9d0e9e0f08c9880bb0aa402e42e38592273a05ec15f017909c6138856f0c450b560908f33187209a2062c2e30ca2349c16a4097a0f6025c67381dd193d025e0ea81e31ad5024e6108c290b7e30ba031c0970126018c062439b84d209f4133437f822e017215dcfef144d03ae075837f1d2228ac241811702ee0aea1c0c1dd18110b3e1678b5303ce3032167c1e303c22d7a161c16d02f103ae16780eb136a2cfc18a40eb8cbe0dfc0758e8d089a3d5c51581eb08760b0c0be86d710f20eb429185530dfa1c1c72d86e318d2108474442c385863da43d542c38f721e8c16187a486ff03ac16787b70cee0b3c37540eb822e03ac0bc41ef817e1d9a075c10b03de115c2f082b5058e425c075841702420ee479286e90d2206f439c865704d2009415083f519a507be167811703dd0b3e3238080824b3ecc57881dd21ad020659f81791d0205e409286ab021602041678f370bce1c347998381067206f40dc82dd027203b46308ef712c63b9c3ab8b4320e2140c3938e3a867315b42b9889c8103049435584010bda042c838844d0ae60aac04080ed162204e42ca8653038208ea092cb3f02490a567628c88846b11548014125846a3d5c09241ab8bda159c0fc89950a3202b40d588b90ade2262092c417024204943728f3283f340743da41258d9207e4092844903d641c4226840b055615bc2ec859f0bf23c6c36b872b02fa1b8c1d341f99eae0494224818302ee1f0436a85f482c333a471081e51809049659f909502c205dc0fc8295212a058484a841508921424092856706d61cac39486e30e060604744882d107e20cc2918551067214141cf84d5106a1b6441b41f9a12a05840bb909502c2105484a85ab030607e42b385d109aa1eec3e785dd0a46) (q (ReplayFast.packedGroup 6 0x35e07882b3016240e405e82dd1b722b0c56282d91c0e145412e84f1050a388c6c6854304aa387c0df826103a2249a040c01d06ae0da415980b101e240e416c82dd017a041c0408557161e0f1c06b889b02c6053c3328fad1cc9035e080855703560972019c2b3016203c481c80bd006613dc73782dd0b9a0a2416c8fc902da0acc06b8e07180a30d40af80d10f79035e16c82dd0103041c15986ab06721b72019c2b3016203c481c82d905ba02f41538503006603dc08386ab0dba226c2228081067207442ab82ed1142035c44440f799d2075c6024033817a0b7407882b3016240e416c8bb5193e35b401980f7020e03f40968110820f0acc153810b089e24c4857893281fb0acc16c881f15de41c207bc0bd01e20acc058903905ba35b45da8d3f003a0d1462c8153026203dc4f58b7f01fa35741ad8d6101be1fa207ec0fd0ae903de159881e81630b7405e80f1003a0acc1dc845501ee02c474a81450a2a0f1c76284f7057614a408386a7050a212c0dd83fd0ba61d940b541bb850a399416e884b02d70acc223410785663b1416e8417079208ec22340b181ee007422a82d905ba02f4432810701620fac20b816182d605e2058d0030162145427b82ba820f1ce407b801d08aa0b64159800f087a10fc072816302a205841b681790812105c083802521961ce4159800f13ea01e408f88571925058639c80e508aa003c1e883cb009a3e74348802481ef03c400e82b306ce05140228f2b14ae03da0a2c45516ea3e841ec40f7803a0d9c1ab836308aa0b7476d80f709e2432c73683e707d20e3c59d852e81ef0acc00e836708aa03c407b8fa107b210240a240f78e7200741b1901f06ce11541dc82d905ba02f4159800f0aae1054771874b078e3c3c09380f708662b045538aad13e20a940af837920ca23bc04088ec81ef115438540bd81e20acc07b90390c6a02f42ab82ed0cea10540b041639f26384c0b18e2e82c31ce416c82b3001e0d1c0bf8161099e25b20b0c34702ea060c361813b8c7223ea07bc635017a155c17680c90c6a02f42e6855705da058407b813b03861df209dc635017a155c28a84f709e60bb409d816083573abc1f785ce82771ce44328b0f0566003c0d583e9060e0a040a7822881ef1ce431a80bd02023b6c078801d0566003c14280f721b2389409d811081ef1ce400e80bd205a0b3431a81010aae145427a84f309e20bb40b080f10566003c13e82850cea1aac07b81bb05ee0da42d38eaf0b9d06ee2e68f6503760034631821085ef0bdc0f88c3f18ce08c463e42f796da075c62342cd8e7218d405e81010b9a155c28a84f709e60bb40b08edb01e20074159800f0cea0bdc86c86ab01ee0c1c13e82cd1c4a08446288c57001a08c47b28c36860f0b6415242f78e722c3c159800f05020a140a78d2d10ca06ac1f482298452013432b8691021906ae4cc8b7f022104061f283f50b9d02f617b810106ee25a423382b301e23e8405e8635003a2cec64d870d0bce0b2c22583e907fa0fbc2788515096208a471282850686198c355810b01ee06ac21042f7817a0ddc4b48467056603c47d08635003a2cec64d828307de1df414c8455068104061bb8969017a0bdc1c18635020209b4183438386ee25a415980f11f4202f431a8b3b19361c342f382cb08960fa41fe84f10a2a12c41148e2506861aac08580f703563122114c2b3054a1df4216814f1cda0454114811086ef25a431a84b30a2a13c464d42f792d20acc0788fa1017a18d465d82f705b20ddc65c842d087e13c4317851507d20ff48018e2f0d562374225817703550dde4b482b301e23e8431a82f705b232e474d90b7060e1d1c1598b3b0e1a38247ae8e2513d50c1e0b881ea85ef0b7417b8cbd192213dc737854119690bde28f8edb05ba0b6465e8cb103e21ce4159800f0192121448c42ed8e723b6c28a848b09e2178a0c2c2db05b20612156cc9d03c22eca0c2c185036b06d40ea8680836b33340ed8b8a815f02bc6668b8b03ce339a057c84903c602ba0c2c2db05b22ed464f81e1213d02be0f08c028083335c0f08bf4806b14240da401d855a0ad4229801d030a142c61d401d803a0b6415682b50512114c42f8ebd0069007615682b508a6007442f8e8d006b142418a401d856a0ab422980eb0236010416e82b3003a070c2e681c1006a439c096818104d6112c4a980af00410b9609881351591010639c801d13b2091c00582b3001e00346958041055a00d415a845310be03ac08d826b05ca0b744a942e58e7200744ec824700160acc007800d1a560ab415a885f08a612dc31a82ed05ee19d2156c739003a439c159800f060e18d415684b713b2091c005800d008234ac15a82e505db1ce400782cb215e164c31f42e595e225b2156c2ed006a439c156827d044d0ab615a82ed060e18d401a82b3003a3b1487382270382070c143828502722bc42e6896d0b52119c3868eff19361d1c50983e9055a0d0c355810b05ca256c43442ed8e720c1c31a801d0566003c2ac8e2708f6297c15a896905961c342f38eff193638941f482ed054a07047738f150eb10d066308ee685db012c216814f052a0452113c2ed068235cc1138db486830bb411982191b110c1e01a801d21ce0b74183433f8fd61ea2183cdb7056a0c1c6428233043238846c58201050a2acc7308b1102f1) (ReplayFast.packedGroup 6 0x188e5ff8de703c2338a310cce5180207846f4460d952a272c0f08a1a8c13245447880b911b117f65ab8b5303aa2d6a27ac1d51705131628c84f5098a12bc28b45f98a020a4a0b5c16b136117d606880db15d116ee2dd8bfb178e16f45fe45bb8c1216ec87240f781ee2f240f08cb68bc72e940ea8b788bbf17f46508d950b76366a2e7c519015a208c42f8bd88b6b12ec2d685b5165a365c6638d0b1bd200a409a80db00ae3fb474245b583c2055c57d80db0f4d16b625d8add170a2f245cd8c01026a3a1434686b104e609ec12c85bd17ca0b6c05745a99db63f3a2d3c84d055e207a1d3c3a7175d168e16788928b4316840ee81d5199d168664a81e31aa9167e83881831f5d16667248595807a011409c458fa07a11ec71245818b7e07aa2bcc0fb00163d922bac89b035624d22b9cec50382070c0dc80888adf16fc6df4295880e0a52062c0c51f810b0612982c084cb09943ab4271832a09c2203c407001d15ae51f84ba87830fd41e04561885635e2244c489035115562aa885c8ab32b940ee8ae28aab1d44420455380ce0092297c23f1ed914b67148e528a4f34046d880f91b51125659181dd1611076687b8001152a0764507437b886e10d41bd84951525047e1fd811f04720e3a292c34105451476536821913fd102e4b7897108810dee5588aaf088109c626182708187102c2de85bf06f6030a246c48d0159050e1448142842f1474118821714e11476511821b141113ae01d84ea844b2a1c1128a0c8a0b3174832909c89f70d0470444eb96ee086c5c444e386320c4c590438588ca0e12269c35f0e39113e1d683a90f81017622784d305b20b7425d82b502f227ac77f8fcd12d2142418a805d1191137e070902289a7113c05684bb0566053416c82dd1cfa39fc15a816d0e8e0fac79585d3008e3c4c2ca89690475113e26981c702720acc15382dd0a120ad42e1901b0e8e045c4b6844e89a7071c1e844d19a6e36c40ef8bc689770acc22382b309761f9444d8e8d1f5d12ee15984d109763a3422344d182ba05dc1599070899f3b141b944bb8566237c3f088748287050c6c3441f89661962182c7070dc61bf436589a7118a22f445885211d12107c18243ff87fe22fc1ce88b287ff0ea41cf88ae87070e0c1ff44a580222a7a247c1d716310b1e16385b4891b3bdc1018c6108aa38a2245c439086610fc046870b1d6604e2242c1c501520d0404782a0852b0e0c2e8424b84960a52240c8050c6e1bba23ec207049d119e5998b1903b62b82230c7230142168c463445397da30041e18b6a88433fcc0858e66882b05e4171c5e105c510366ff8d5303ba36fa1ecc045007a0f4609c817881bb037402d42f585ea2ec2138c4fd04e104ee09d88fc85a7259c49a88fb05a62522186c7390619030639c80c087971ce482b43c98e72413a1e3c7390b310f0639c85a687631ce486c43878e7216b215cc73905710e0e39c8e7a86f31ce469543778e7239da1a1c739180d04ae39c812a86831ce432b41278e72049a183c7391e710bde39c85de82531ce409442ed8e721602081c73902050b3639c8e4085771ce472142818e7238c2138c739091d009639c802484cb0b74114ca61204a07641c341b5836a35345da81e1193d07e62cf85d9055609c20e8c67103821db42bc41bb965a04d46cb41ab82b60abc2d84197847e0a6a0c2c47d1ff102de31a80b682d705ac66e81d51ac505ae0f181dd19310516157895480830104360411d8e721a4a020c04103c6079c5c041118c1e00ca083c2b5006500d607e82370426088471280350c5203c201ac237006a01140058213044238942438635020e074c0c24107846e084c01a8009008a0fac02682211c4a00fc07e80f121d2182c08886ab023a17a453e864d0ca218d424080ed0c1a0a8421e836d072e06dc0f581c913be135402e810191962204310889081fb08dc01a8213044201143ab8e2500163fea02ec21300b900d610982370442039c01a810c81ef078c0f38b78806b08dc10982211c4a039c07e803507d6045487484090a2500d639c80fd020e084c0078237044238942f480f701ce047c012810108aa0fac87484290f0e04741fe83fb08a600d431a8b7f016f2cec4b440358e72084c00782370442039c0128e250bd200d404784d1054100d611b8213044238943c380e70eae0a34206803502ee05f40a2861b072a02da0a2c757006a05f40bb828d1e6e07ac39b81f909a5041e39c8213001e08dc11080e7023e318401240fd8e72084c00782370442039c08f80251c4a17a407b80fd0cb6040639c83f707e2110472b809b0ead03f611b8213044238942f480f707ee0fc429482370426088472e8e2481ef1ce4007828f0cae047c2c740b181622a2a06bc0d714162a141128a6281af035c5038a2081af085c1188a6e817b2a2c513821714e502c651382311589020620e85d0807700ec5e68225176d00ee10b8231177900ce05e8edb01e20acc16e82d9016240e40198ec5096621940e0903f032e0f1c278863105660a9c35583990a4e1d240bc813506fe1142019c0f1056602c481c82d905ba02f41538033195a08ec0768e2501d61c343558111089e232c13288c908c2231a019c0f1056602c481c82dd017a00741a2803306d20d8c1b3808119d2384470b803b1c3e129c06b403b894a00ec189852d20d5))) (q (ReplayFast.packedGroup 6 0x16fc0f881db03da09842378dc283e3356469486071565073e6dd81db1a9d06ee09a8073068a0b6c1b183671f32084c0dd8057003e07c413d85b90b7e073a0f8c6af0d661afc336904b21be37ca00fc259003e1d8a0e7c07306ce0d8c1a282db039e11bc6fb84df1bf9073e039836305b6073c6fe85431c09073e7cc8431008e12cc18541bb9f3210c4109807306ce011c1b1813509660d140dc81bb03e209ec2dc85bf039e0c2e25a84f483e31abc35986bf0cda412c86f8d14839f348c2a18d1a837701cc1b18357008e13c420f864d0a6a14c41858f2b071d000e09a8073068a06e404082db05ba000c278841f08de193429884bd03762e445cf822d0b7e09ec35786b30d7e19b482590df172a0d6c5cb41bb826a06ec5e88be9175208b42df827b0d5a1acc1f0866d0d0a437c5ae909917c106ee02b82590ec61a5434c86bf0d62412c1398279042616fc7628bf0800704d403983450372020416d800317522ecc5c681f71c9603e434c869b17561ac4336835b21be0e92001c13500e60d140dc82db05ba073c0018b9117a2015c0f6876304b215cc34c82130a0d000e03981b90382020416d82dd0376000a0e7cb9d17ce015c3b1825903d21a6407c86b117de09cc1098ec4800715dc27480f1026a0d141eb8b9303e2000c5ca835b0a862e5a001c319209600bc35e86c70d3e19bc0e7800300e10f5e09a834503da392c07c86990d361ac433690df074a0d6c5ef825904e609e4109822b045a16e47b68fa116dd0e965f58be11d8a09641098272874307a407c430d8cee083c1d088be80c70c34031433f86023afc08742619b8a15bc6c7424581d6046a039c2db01020704039851905ba06ee14d82e302f214bc09c4073837207040e1808105b60b74122812513b2012c03981bb03ba079c24c8261015a2e92130c135162e2c4c5678aff045a16fc785825904ea2b8c35683e10d0d06ee0dd8d2f03be02b45df41bb826a2c2c0ef80ad15a501ce15e81bb00e6098409a8b4c857b368409a8b3684c301cc09a8261162a07a458240739a0234e45918db103b62f2478580731845098609a822d16922c142df8259097e1222122c1c101020b6c16e824502720cfc13082bd01020e9219fc2bd01020cfc1d2c20105ba0b6c14d433f8382091409c808105b60b7405688231f3614dc2fd885f1e2e114c35542bd848a070409c865e80e7035403942619f3614dc05688230b9e217c5e485a7045a3002122c1b903820b6c025824504c2307411f80e71e4a0432122c08105b60b7414d823f0b1d046e21d8737089a18f415f86f2815710f4150408185b6020459f81b9183a070479281788103070412280ab0b8a06e416d82dd085a020406182bd177e2b4c5c88bd1026a0964285811b10a10af628582db05ba0cfc05080db111a229443d82bd164d0cfe3d687c302ee2002061cb2d17b2342c6e08d9701b6096419f4081874a257416e82db085a07040e18245015617140dc80c303ce02045c98b55159a057c06a850b0f85020616d81b9048a171405581c303820b7421683a512ba030c0f381c103860b6c0bc850b02723c5408d89d9010207ac1eb825921da2fa21ebcbc115a22d640fa815f01aa1eea061c0d101862f246d08c2302ae17d433940c381862b745f28b5f04b207d406a87d0818705e40ab85f502723c544ec8081018607aa068cb9b02ae03421d2c2dd05b610b40e081c3048a02ac2e281b907ae05e409c8f1513b202040f585210c4e0e9432b462797f216fc60043a582ae030c05180db111a2d2c0fb8b3681871ecc3d487ad04b20e940618e008a4336c45918bc91a0236846d984d701b607dc52443d785ba0b6c0dc82450156070c21681e70a160f5c290862702f110b60c88123190e0534216830e8c4f079c08d825917c614ec5f34521978e14ec5e543d7973214ec5ce411b8236250c45283d7021509160e08085048a11542678f2d0a41133e2808579099d14860c882db033a05e4187ce2f190e0d0a122c2dd05b60644122830f02f2048c7178c87029a2cfc1a1842d833a184a187c1c1038604e41818f1513b23ca4040865308b2178430c903b058710c4011424585b6070477384fd1fae321c12284590bc2361c1818178848b0b6c0428ee70132321c00582c303823d1c187853519560ebc0d183011ade09141e8430f83820b6c16e8627053e05e409c823f18c10b0e16e82db010a07040e1830f085a116422a8f4706de12e402783011d7e14844ae82c28a4310ac290833507f218cc329869720923a82290c3e90832414a187c501061e0dc476284f71e8e03ec21885ff0132361c7ff8eaf07da14ca1c9c39700ea0e4c05f439f87420e7c29088128b3f167c15482ab0d4119de10787b282fb05d40be88b28c7f1ff415787aa8b3f167c83887e502ee18fa068cd13182a0344339c15f0f45199628483150d121a0a32dd01b0b86045c43446579a3a16fc68f455387e20fb41df85528c8f0f9c1f580668c87364c6d681e3196516862d08904870328f43b081e3070118b6316864303ba078c64b46439abe075466b463f8f460abc3e6463995ea077457d4381870228f229fc0d902be1f2227ac0ad01520da40468e290bfe0972231c463175e079c6b1446383ba076c5fc40f781ee118a1d3c53f074e076c27a463799222e940f08d2e8c5335a46f381d519c5) (q (ReplayFast.packedGroup 6 0x6a434c86b104e609d409285bf13b22c5a044c2dd0102070416d8073000600b40dc803100722c545868b0b03ce2b3c02381f51e561562036c213045a3cfc58b4039868a00140e081b9006212fc0368b2d164e077c12c81e915a606a402386990d6200e41098f3b1e7e11ec598823304362bb458d853b01ce0844597812b195501b601884bf03ba076c59b8add04b207a402381a90d321adc162815f1e562ba2018cb051602077457f402d85ba0b6c0408073068a000c00281b90382070c016806d03ba076c04480311a262e6c09a8047014e345c81180d51e563052053c1351d8a0d741098d1921be19ac358827b04e616fc12a8d1f048233f2018c1db03ba0d1402b80a7019a07a401880f9042608b45f68f3f1c15033615e80831be9029e02b8ec5042600c415e80a721be3ee41ae8df8814f12fc333866b07c21ac40d6827b04a6095c2df8d8504023802044c1db03ba0d146808da1179207a472585270d363b141ae866d1b5a437c0cb812480db00b416e82db010201cc1a28003000a06e40368d971b1e33fc0ef81e9177e08146c8835d0a92364a036c00305ba020401682db00e60d1400281b90382070c09a806d1a16077c5c880470112341481180d51e56304a044c2dd0372000c685808105b601cc1a2800506ba1524683406d826a0d1402b808300da3b14109801f1f7237041ae85491b7901b66e68dbb03be09640f4801f0ec6022410986991e7e1ac46e885bf04f100b616e82db010201cc1a28003000a06e40168d2f19da350409a8057003e1d8c10986951d8a1afc8258d42805b000c04082dd05b601cc1a28005037200b469c8ceb03ce2e9403685491a6901b6698835d1a66081485a81f51a76394460b402d8006020416e82db00e60d14002813500da015c0168fb91aaa15246a8835d1a9e020e18c904b005e42ea036c003010204d416e82db00e60d1400281b919ea079c5c6806d19de0d742a48cf080db408c07080d519e2304429d8e5119ed00b625f805704b23f7400f8695042608ac11686bf1d8a412c62a89d91ab500160dc81c103861034002802d1a8e33cc69b8463008e01b401581f51e56306a036c213045a3cfc6b2402d805a377c6ca8d0903be04d412c805703d22f5c0d3802b008e1a5434c82130d7e1ac476281a31e7e09e46e584911bc600bc2b882ee805b07742318db11a3a07a40158213045a3cfc70d400596922cac0ee8b12800707040e1808105ba12cc001800516562c4c4ce899b03b6020c56d4005800a000c0e1808105b60b7402b802d01b600a405381db1b2a36fc09a825903d23c4403640a78052036c02b8d471aa634dc0ab813504b201b4333866b07c20c443588687030e09cc60d815d0426296c7b2402d800612cc0e18081005a00045d78a53010500b6002800303860b6c16e802d1eda3e645b48bc717ae2f8c115803183d200aa016c0030966070c16d8431033a00b45f18aa309e900b60ce84310426001400184b3038607a40158bc714fe13d2015c057026a09641398473034d001600184b30372070c04082dd1a1233cc51a8a3703b6020c5cc4003896606e40e0808105ba000c002897916022bfc4bd81db01062b32002c02b000612cc0e0808105b60b740168001161a25fc0028083159d001612c8b0b02ae029c109800513b208fc58b8b070b7e096c389400584b23ecc575801f04e600c40028678814f2c2c7b681391f662bac115881e805b12fc015800303820b6c16e802d03b62c9c12c81e903521a64358803904263db409c90d715da054c40e403984e609d486b85bf13b22cc2016c02b000601cc0e082db005a12fc762836704262b5412c81e903521a64358827304ea0b942df80a6805b00ac00184b300e607040cc82db005a00e4066831313222b5c4c78082807312fc1b18ad504b207a40d486990d621adc162815d02be2b1c52d8f650426135c13a402d897e00ac0018073068a070416d802d06c62b5412c81e903521a5434e86bf0d722b5c24b82eb09b200e42df8ac9014f276456f402d8056000c25981b90382070c04082db05ba0cc40168ad513162634041402d84b207a44838c1d167e3e6c792824b084100ae00184b30382020416e8985163e2c244c181db01062b42001c073068a020416d82dd000600b401580db014e34bc0ab80cf1a660c648258ca500dd033e02b835b1d8a34d4109831b2162292433490b50d6a34ec20f85ed0561029e1a281db1b1e07a407c8a491b220c6c1ad8d92805700b400180730382070c04082db05ba00ac00184b3010200045218ba50107011c27a402b868a020c5e081e901f22f0c1ad8ec5178a0384015819716c9020e1a2836306ce3e641988431014e020c0708da70742367a053c31b09c6369a041c04709661f4c0f48a7909e900b600184b30372020416e8c8b19fe33ac5178a2d033a076c27a8b8e800701cc1a281b901020b7409a81bb0006036c0149023005a020c6828ced06b63b140438d070426437c334866b0caa1ac4053827b02a616fc62689d91a1d020e1a2813501b6408c014815703b633bc1ad8ec506aa33c410990df063619a433580cf0caa0c443588c11014e061c13d808302ba16fc620846f19f100b60398345026a06ec00180db204600a40e1808105b60b7425f805700da199c33583e10d621d8c0d68e4b04ae073c762802d0b72) (ReplayFast.packedGroup 6 0x3e6c1b6843d067605b417e8068805701cc2808005003e00ac1af8fc90c6a0b7416d800301f6006c643842b0886182c750845509ee3b8401b864f00da0e3c1fd83e7203e147c355850302f207ac373813d081e15b40768649076e1b4c5a187030e4e153c1b584d70f5501ce2808005003e00ac1af8fc90c6a0b7416d800301f6006c643842b0886182c750845509ee3b8401b864f00da0e3c1fd83e7203e147c355850302f207ac3738551027a103c2b68f090dfd01b63558edb05fa18cc2ce89e104a203b4036810b0802083c22e86df062a238c0f5406d83d61b9c74f856d1eb22d0c202872700d901a618681eb0dce15b41578dec806f0014015860b1db6007c22a835f05b603ec6438fc90a02140c31a870f072200dc05d8069061a0b6c16e80890dce0abc6e1406985b602246fd403782160c341d183050aa100ae0028fc909ee140400f80371cde3b842f883b308ca00ac21b85e70532194c78c83e71cc500ae00284f70a0200dc2f883b3072e14547708e6f1db603c407d809905b6321c00d801305ba007c7e48503000618d414f8eaf0e4a098c7b183f107de147c3878831005601cc2a886ff0e0238e403485b30dca05e2034c6ab036e08440e4825100d203b403a80a10e46204418e87f880eb232474f88c680e71aac00285030c6a269c37087030aa100de00280fb01320b6c643801b00160b7400f8fc909ee14040ca80030c6a194432685ff0c0e3abc01b90e91ffe098c73a835b07ee10c47eb89ab021a02ec1d1814101d6071c03989c90a862712039c0a10c7a28540f08a8c806f144428186ab11c20e5c1d984650e4a1b441e383f1006e147c0d885510e0e1b8c4d3802b08c201cc31e82c10142229a039c62504c100ae4e889c70b0226da00fc00500060b6c16e85190c16007c01f80390055007e00285190c9a182c16d82dd003e0b8c01540518bc62efa00fc039003d00fe1da81ee8057001428c85ff0c16193400182db05ba00ac1da80bf0ece140407d817901323ddc7578215007e008c1fb83f508623fac372826914f900fe4e181e1152100ae72e8f4d003e0a840bc8151029e01e47ab8379004a04147ba401f94aa140427b8fc91cb21c3c38484b1215a0cc403f8178800b007c00282dd00061d5c280819501ee0b6c0398c87167e0c3c16b8e2f1f2605345778af900120fc452e802b076a26e413180510a12188c0408075007e030c37d86f908a20afc0858842818704c476a8c4503c22daa03ac2dd0006007c16d80730eae2bbc71783f10a02001401583b513723e4c0ca830f001229740a68c8715f2098c02885090c461aac16b8653167e048c30982130c0a0e5c31a81c90b8e292c2d686ff0e0e2d1c37189a700ea08244654075814217743774051a036170c085886880571d5c7c98195061e002452e8b3f024605346438613042618145778ef105ae03dc1d7807d03920c8c27280510206419403a850b0e36030c0158b8703c62f6a015c0cd03c62dcc5be802b159503365698b9117a200ae0fb802a818707940f380db15ed01d607b8623018616b424081570a4619fa039c01f000a0b7400187570a02065441e817900e601d422c85e10c320dcc06683b317ee01e403f830306821102066c5e1032a0ebc35d813913de01dc03d834121a901d616e80030eae1404002801f02f201cc0ca82db0dce1424311860d00ea0ecc04080cd1e52194c044841d08aa3ef42c3869106820e1c11c83fb1e3103361f483f90d22029e11c8394811305e416d8653041a046c160849e8103333c5f281e11b8101d616e80030eae0b6c1d7807f1e2a01d421583590c661da4272865280eb14041b98f2905e202ec08583a280e70ed48568079047100e62808c8715f2058a016c5550ea21f3200fc00305ba1d5c773809905b6321c00580050a0220f40bc802d007201cc655801f08b217847ff90ea803f000c16e875700e615ec12f9045039213f429884c91956001416d8ee7190e05e40168039076604b4005895d0a3e0e5c07b86350ca616e420e82950ace1b9c28489890c1a1bfc1c28b47026e0dac2fb8ff520e20b3c068827b05fe01643578301003e1a2c5b3906b199d01ce002800305ba1d5c16d8ee7190e05e401680390766026400d800b12ba147c1cb80f70c6a3edc32785e703d6098c35586650aa21bfc3838b470dc6269c036825f038e06fc77487650c421e1c2d68115035e17d4408406d8b7e135c459836b12a900e61d7807f1c8e38d4376402d8eae3b9c643817909fa06541da807f1c7a3d5c09c83031e2a11b40e4857b060e3edc55280e901fa0f6c49785b4800b0b740018757000a3b9c04c82db184a179c14f864f1f6e321c00d800b12ba010428080f702f207ac016811f071e23d41f383ed0d1e02fc09e8aa5038e115408a824304be19942df8620805b391c71a807508ee130c0e4836f06e2115403f8300800b000c16e80410eae140416d8031000a0e4c1b88d4b149a11540b68664800b0b7400187570a020b6c0188041000a097c0e3802d0c4500c62808195012a31041878e2f00120fec1c68a5c805b0e4c80f837109da352c186845502da042c0bc80bb1e2a18ca002c5490a86188a001c2dd01020704001802d000a125458f400585ba0b6c0408073068a000c00281c1037200b401884bf00722c2c58a8b0d03ce0964567806d0112)))) (q (q (ReplayFast.packedGroup 6 0x1960a0817880c700fc31a80430382070c0bc8f151f9a1b3a01fc01d0022010c28c80ad00ca1b1401c803f00c615141d38767065618d40bc8f15076a404c367403f8c6a3ac40bc83fd003a23d401f4065815a007428c84a7074e26d4031c0ad003a00442a08a4f0071010e00e82e30a3100e615681db03aa2e1a018c10b02aa02ec640401f98e2376c6ec838b1b9100562578fa10aba198c289401385220a3c3314009848a056c44087331195001600282db015a00246478e490b2a05e401c8f9306c200c2004c005015a007c1b481c500263d8400a8009067631bc23282db05ba0b8c14d8e7d167e39fc0a686530ac60fac1f890a704b9007e00a8005002607147b0808b085e3bdc860800305b60b742d081250df22cfc37d82bf0f1a20740c1884280270b7416d8003000a00240568015003e3e4c7cd8e370676010c03190c91e320054655861b05ba000c0ec82db0b4200140568fb1001211940bc859509160f2400984f90986133432980890706072409b874a80c7001405682dd05b6000c004833b1c6e005400f804306c216847d883e707f60fe40b781790b2a122c347813d00263f4471f81090111010e2d0838102be18b41c780d907f605bc22787c8803f0cec0c4838f203e132c11e401585ba0b6c00f80048013001416d82dd0012005400f40358f0207aa00fc1c51f620b5c1ec811c802b392416b83d8801300144be82db002a0b7416d800500123ec42ca80138bc21212004c009000a000c16d82dd0a6a194c00f8595083a1a447cb8fb11c920ddc01a85090025007e4be80159f2605e2009c5a1070218a40af81fb1fcd0026002800305b60b7431a850314ae14640c28edb06c60d9c329897d1f2614d400980150176002400f80370f9236ac3ec40378e3e235405c88ec806b0e24016802b985a007e60781d5183d005618680eb00d21b9a009c01301d6042c2c38ee3059a162c8514013817600241578326801330b46ec853f1b850016002800305b60b7400a801301d6007c76d8035005605e4004807d036e072427282d70ca500d676d80f1030a01e403f8034803f004c0758015003e001416d82dd0c6a19443268607080e2654355810b080211140218e8d006e186c793830d074607ac226811b11561042021c45900c5004e00a801f000a000c16d82dd0026193422c8607080e010c031c17900720b8a021c45900fe38f47ab83031d860fdc011849f058200dc30d8f270176355c5f381d719a100de20d807f0a1e0a041838ebf06b6419a009c015000a000c16d818501e23b6c009807900fe3d5c01acf15036e072474d84e5060e3c343294013800a3b6c0788185002a007c00182db05ba05e4009802b001201f41798035036e07240a69051060d00d67528e5f1cc2031c21e8f668057001416e82db0006007c00a801302f206141a18e7c802705e42348edb030a004c005814b132e04a41f583f107f606dc01584f309a614a419781c7065900ae1fe83eb1cde145477081c9046a00d42e881d1088d005601b801500060b7401580050a060b6c31a80430dce05e4031865300ca01a424f82c10a360abc44088cb1d2e08244f340698876113408d85d90a46279c30f406585b60b540de8ece80c7010c00182dd005600dc002801505b6193c2d481eb074e135c03180eb11661fe40ba88e680c707ac0bc86e701e206142f382a11eea05440a7837901da0424355806912e605f4473404385ba0b5c16d82dd000600ac00a8767000a00dc0c28edb003e0d7c1a8865300863b842798162808739fc717816307d620c4166403785ba00ac031863505ba0b6c001801f0056005400287670ca219342ff8607082a101c1d986ab008600dc0f58065049e140c15082c704160d04140869100ee06cc0e48a4b0c8e135426186fd0e0e02cc06586e3134e127c160851b0202055c361814717ce148c46a4065800a181c20385ff05b60b741508151029e04541bc40438c9a0b74001802b002a1d9c1d9801f000a01ec347804314b63c6435180650391010e16e82e2806f048c0608126802b000c16e802b003e001416d8397006e17fc3038073002a05e422c839701560db47908043009a04e200ac45911c2101c09180151d7a0de421e836d009a3c8200ac01504a2281200ac0150eda0134520843d0676031c0b6407385ba018e17182dd05b6007c0028607080e17fc0bc8fbd082e1a441a082a0806f00140c2839700060b74015801f00da00dc22a8073222a150c1d381c70b52172473783490c9e171c73684f3073e0bec031880707521fda031c455203e018c2cd40739db613c417e833b0be100de00182dd005601b4002803708de20342e383a70a86445201bc02b05ba0b6c001806d0a3600140c28397006e0e9c0e385a90692193c03486ef01120ea41bb87b30fb21e6c2d882bf08fa3dfa036c073075a0eac0a288b2806f000c16e802b072e0b6c28d80370692037c1d683ab037a2e9c5c881e9121900de01582dd05b6000c28d8037000a061431a806906360e7426b83a90696201c39188110f66193c0d580890d4a19c4060403780060b74015854309aa001476d801f05b601d4039851b00da193c01b87230962135c049865912221f4a03ac0d901be17f2039c63f0752204415787b280db000c16e82db0a363e4c0444037806e1aaa034c7f902161eaa01bc543072e) (q (ReplayFast.packedGroup 6 0x3b8c3d64077804a01da033c0250086013c02c84bb03020a9c15a87b708061e640fc87b500ce01de3908e5b07ba1e92033c2b50f6e176402182a7004a40a478d850d0ace40b43d640598f521c543df81730f21013e021804f00b2045c15a86e680b3010c075804f0086045c02c81770f7d0166012804f0086045c30e84e70e42396c31e86da809f010c25d8025056a3a3407587b70f461ea422481188087009430e815b0f650096012804f00b218d402140598c8201643d9404f809e187402d404f883a190439680250e82013c02cc3d30fc9013e4d282b9003d0096320832080070ee435580250966070400182b3009e068a001c43907e2009403380031f9205a40e08059143a05e2033c1c100b2287421c83f1008e3cac0b481788007016401284b30772000c13b8439086e0ef41f783e300020a8c03390490482165c303807680cf0c5c0ed89c100fe26a202cc04b03820ee41df8303021d00961dc83bf004a016401283b9000609dc0448079048201f404483b9000609dc012807904820c5c03381dd010a000203cc08900ce0ee4001827700f23cfc79d831708f207747a2800080f30efc1de8025042202241f783f100f200040dc828d04d1022601283bd077e0fbc1f882b304fa08440dc826880ff0f0c4e84067804a0ee40018277077a0efc1f783f100ce12ac25b90490482165c108807f03720e6a03fc437084e194430b406787720efc02cc04b047e0452012c067150229b401284bb0a3a086c4ec8aba804b019c5368a810772000c13b8aa9086a109c012837307de0fc454a807f000206e41338a3904ae01640449007114501660dc8a3901162a0412b818f0772000c13b8aa905c2276404984a10ab61c4c354837d0d320cdc02c84e90cfa27b2045c3bd098212fc55c8aaf095a09c202cca3900b206b203fc439086e3aa2033c1b907720efc1f883e3014a012c0e080670566044a033c1c1014a0fbc1f88267086a109c1dc800304ee00941b98439086e019c04580a113b2095c30c807f03ce2a3c54e8987069a086c49f8945124a0c642c4837a80ff0ee40018277138201fc4a282e9128102960e08435084e0ee40018277004a0dcc50e83ef07e2099c1dc800304ee029425d81c3015629ec4db898313ee29fc1a6831901ea2162055c0ab04d602dc05989b2816f086412b89f281670ee4001827714d22604535834d06322162055c3b9000609dc05580b301ea08648668a6881670ee4001827713f627f44ba834d063224fa055c3b9000609dc4e089a901ea4332052ca1d07de0fc41338439086e10d421380670116028412b80a5148e079c4d48133081502961dc800304ee208442890cd014a2702050c9b703ce29d2045ca6703ce26ca033ca3103ce26b2012c191087210dc02380250382019c02e82a30372023c795855280cf00940e08a1d03860ee4001827707de0fc45548a8113fe29b4557899f063204cc0dc8267011628e2012c047032210e421b83bf07da0fc410182a30372023c01281c11e56019a045c257109d01e60458a9503be26ea039c2b31d89000e03c8ec5056601cc2f683b909720ef41f683ef07c614cc0e081c3000609243bb8019016e164404985f31579024e4e881e7157501ce03982b3012501ce0e183ed07c601cc0e0833480e701cc1dc807909720ef41f783e30142164400185d281430ee403c8f1706b610dc0018eaa81273b1403c4073812601cc03c82071d8901ce0e18093142608fc03c83b907da0fbc1f883e30ba23a64050807314fe14cc0028a810a8e2a22050c079077210dc1f6842707c614cc30c4073877201cc35580a10216259a050c3b9021602840798868814328042df89fc812701e421b83b907da0fbc1f8842707c6024c76286970a6616240dc8619150229b42518267014228e2049c09314ea01e476281e70b12070412489b6812710dc21385030c3201e41f783f11d8a1a5c2c481c103720924133809303ce000c252409393a226cc4e380931359028612b894c8127095c2df894c811707740ed89ca8113272c54a815913fd01fe4dd85f313a101f603f8317095601f40f389d080ff0ee4355407d862e12ac0f389a90786270203cc1c307da0f8c0e08332809f0c0c1de83bf0342011c027804b033a01e403e8a0113462a144e8812f02a6207c10c8a6f104e03ac108407d87721aac03e83bb078604c411989c102a6207a03ec3ef07c626a44fb897501b604d400281c31406172c238879c80f30ee41de83ef07c60f7c2cb865100ef070c2e94075831200cc25283e3084e10e421b843507e201d403b86e7055e05042ca90c11c9200040ea803f042a275c23580d90f6501de1f88f8d060501d673e8178802f005c0f9405180a2076c31b4073919a22a4137882880d3411c45b80a30f6500ee275803b16f100fe5128a27088100c62ef85bb03c242dc0188ce90b82337a018c5bf0b7a338200fc519003a00142628069007e13dc28b84b1095e26d42e28fc901f6293c73c800b00362aac856839308ae045400f803105be08dc164907080d3001401f84f70a2e12bc2e2801d05be0a3412740438f8e05e201cc039222900fe01f804314aa3d3400e8519015a00140da84b303820bdc0e188e902f23c5409c87691f9a276405f83b50eba07aa031cf1502f100fe02185190c6a00fc25986c500c63ac41f483fd0382) (ReplayFast.packedGroup 6 0x3212021c01f09660d1402e80a708b2010a02ec00708ce2ed46ae8d3f19f60134825805700ee1af404183e104de42f2029cbf303b63572026cd6703b62ff2021c0030966029c16184ce807b014c0414011800e0042019c007144a075454f4029800e336c6ee81d51ac100960038097191e02ba010c0071fed007615482ab1191006e00a8d6b03ce2ed200ac1db03ba300a003c007002a07040028b3b0e8e018a003c007056a25a415a8007009a19d400e8346802b0ad416c800700360acc0078005002a01344b48b3b0bce0fa44f58f150d2202ac03d84fa802b001c16c82b50126041c00d82b3004200543ac8ef7156e2ad45dd8179003a095459f87148043001c0028287043a0076003800502f205fc3a3896c802b041c00d84bb1d9a088c02e822f156a08645dd4009969e383470e8c031a42019c03b4007802a0024003801b000a03dc1144015802a009415982a7004200a41bf844c800f0054004803d000a001c5708bcf003a04d44328c0300e6070c5f980c117f9007609c8043026a254a003c01d000e00cc0344007803a0054037801500120b640e18073003600140dc8033000e383470e8e031a42096405c401d838601cc00a80090036001425d801d00d206e40378d21000e383470e80b904da01da037c073003600140ef8d5d0386359c82686c70cde0c640dc806f19f501a601e801b000a2c640ef8b4e803b01cc01282b31eda183c69e90cf0ddd005601e801b000a12ec1598015003a036c58c81df169e3db45798033164a183c1198b50803b0054004800503862ff40398bf3007a2b845e7813503722e8400e8057008b0d140414015801200f400d8005013e08a400a80330012001425d860f180a08c45e74015807a006c00280db091d00260568069007a0acc0048f3f1d8a394c0638138801302b46378069009a00f400284bb0566022c0228ef71f5a0244046841708aa3c940a083f7211632b400a8008811701a401e813880d30acc637865d02f201a400284bb056608ec42582851cc23172034c2b3001e011c16c80cc807b01a400d8005097600f45e781c1171609941188111180900f60e0808b007a001425d82b31d660024058823b195a0a1c2464009800a0acc00782d9019a05e4046809118de12ec04e905518c20f3c04d80bd0ad611042f380088137001414380b301350276026800509760acc4258c5d056a0482045c01f06d20d9c0888005097608ec05d8cac80d3001404e81c10036041c11440158566183c0d28014807716ac1ba401b820e001425d82b3050609fc144828b003603bc07882b501ae1df465680a1091a03cc01d863102e23b9c37381eb0116318432283cd1c5601a200dc01d056a006c1598f3f099e091c22a800b1c1e074a00dc01d056a0a24159800f003611fc24385931c1e0ec4026846902f1006e00e82b504fe0a0c25d82b30cfa3d140e98f9300361b9c2848ecc81ef26d401940f58c9623ea079c365069e060c0ba817f20de3af417a40f1856a0a0c25d81c101e204e411381790a12196a078c2b31d8a389c00e80c703a503be13f8289009a0014587816081d337640f18cd881cf1f8c3f240e5811e184a070c4af014d021e04381b481bf06d405380ae81b3137417640a789ee1452052c5410a8e188a04fcb8b01b62bf200dc01b18c21754715404d809a0014040c76521850136002841d014a174c2d283f507fa027c7269065009a00cc04482b3001e0b6400e8691053a23d41e5807b0d76318470783410102074c6b782a4814b027c0268033000a022420e82b3001e13940e384e10d760b3459a82d90eaa00743488ecf053a1a3c28283f7091a16341b79027054a0ecc214870f014d027e00285cd161e0292026c2b30b061844307809f009a10f407285d506e60072026c6110b06180c04f860f000a0224159800f05da007419e83730d76013480990550f0901961f2846907ee019206ac35b067d03465ba8ee30b161972067c2c9053503367958126819708fc80440c78eb210246304077892e01da061c0030a590306285902281770acc88b90c50cc102e6017831900ae264c85e409b82a238a4220809b045102de1dc9020816712ec05e8abf144e0a0c39740ab8566039c13e89e10c5d02960e3829c8143085c1128a64813f0acc88840938cea3cdc2254077863212fc03b84d8811709fc14181428113107426e4087807215041d3408187fa0fa47598ef7027d01fe31c81e303aa2c5203ec4a5144a078c55e40799b6e079c5e74055810201540f381e316f901564458cbe80a301442d74029804a1ee2010c0251025001e26880070a8e00140104007956a34e45e4818d03b6021c6cb84bb038201cc02a8da9063200a4170849700f236d44ec81b918d6340402b80070d2a027c35f80ef0925001e02b84bf031a42f47258253039a08046b981fd03fe001a03cc1db1b2e01cc6d484970632076c6cb84bb05c206340dc8d01097e01dc26c85710ad2124c35e83e108ea0734725407786321bc437a86bf0cda412c051806e80cf019c71085bf1c39019e2e085bd1c35016618f81c880871e24021878b02ee1e6a027c00505bd010e3cd81170f11009602180eb009e010c0128789022e245a012c0250086013c02c82b509760acc153817b03021e8c3db85d903f2100c3da87991f0e019c086804d00ee40a478d850d0ace))) (q (q (ReplayFast.packedGroup 6 0x6140028557059a029c32c801f000616147e683f5010e0da43858080800f005459a85b90006001400d801d000e002c0ca802102ba11a41648377029a008c064867512da0aa4157811701a625ac169852b0a460afc02a808f191e3bdc63d40238a02024c03e8f4506c213fa010c005003600540058501000e000c0118093004201f41b082930065008e00e8b350cea0abc373400b966a00540028003011a0d1c00d800700d20d4c1b0801d001619d415482af01a610c41928023087e0b341e0808909b62b9c22f896d021601fc03589548047000c05c80691c521104054814d14b6008a003c01d000a00540018007004e00b42a6806d09ca02ba016cb35003a30942a6806d0a9615142728e18804f0234049808f1d6613bc036401d800a000c0088019011a41b40494007800a001c0088050800f16e400180410156323c04780b1000a3acc7248ef7004e012466a80071f8a335c0c9819a800f078c003853d19b5006e0028003003a11fc26e84db20c6006c05f8f4501550076056801c801300241a34023800602340398347019202d41e2813a803b001459a8003012600740344015966a000c32885e1002a027c056809300d2006c26e801d8e1e029403c84e5017e0ed4020401b8832418c05f8040802b194400f850f002e11640ca8e7901b20f8c1f28022801706547d88068801300b401b863b0c11000e01981c100120b240428e53015a0544001805d0016115406583d08017002400181c100ca030a001c033000a00240568e5302a2000c16481c10032167c01982cb000a00240568e5302a2000c1648085038607040bc812d00961b9c284813901da0a442eb8191033e01c47968089006a1aaa001c003008e116404e85e50bc210c43314009808601140058431033a067c01982c90382001400c8015003a070c00182cb0322012c0bc80ff1e5a04e400480a30036013400f825d068a03541a0803d00a50026347813900163cb421880050032005400e8003039617e4004845b06b21c44209404b92d212a44b64045838200cc0028019002a0b2c0228969008626fc4b689d90101011604b8ae11e8e079c5a74043825a131c019403b812a310200ac00b033a067c4da8005038607043d88019007617940378fbb13b2005409c80dd090500ee00281c1003a1784045801f08b239e44ec83d0803b00cc005823f059207041e8400d81d60072005c00b000a070400c81c31d8a064400680150076024422b80430af2179201dcec50382070c0028019001a005401d8b350cea0aa4069403b801a00140e08019003a070c762801508960aa4184400d800a070400c8ec500963db44ec809d137e013c00e82a906120312005c005038200640e18ec5017a178404e81b900960054006808b0016010c0c581788017001404e85e10116012c00581c30af2074c0378149218605e2006c09d001a002c0228579052e0a34037809900763912022c04300f61dcc10840158372001400481cb03b6005404b8053009a2e845e78b71003e015c0998044817b1aac00281c100323b1400e80eb021602f48249009137e112c004839903b6059c19c8c04817b00140e08019003a042c0278579017a167a027c00503820064762804f018b0054004404f800a19d4027844a800f001c0744087800e021a060c00701c9029600380a4817b001c06740bb800e037a01cc007007101f6003807c8063001c01840b9800e076205bc0070b4502ce00381b480ab001c02a40b1800e190a057c00702d502ae003862c8147001c2b040a1800e149204fc0071d5502760038f6a8137001c5144099800e184a04bc00708cd024e00380ae8083001c0204091800e0312046c007012d022e0038f948107001c1944019800e006203dc0070bdd01e6003825e80ef001c1104073800e0e02038c007057501be003849a80d3001c3ab4067800e2a82031c007153d017600382a280a3001c6ee404f859642ba00ec01d126a0abc44d401b800e006c8394043936a017200bc007136a010c002801700a210c422c805d012e00042f08663009e0a3c385824c80a3116475b4017800e001402184590eae06d428880630bb63edc16882b70c2a15fc028817903d617041d38017038e3c547584063800e00140da804308b23adc02ec00709060b8c211817500b500ce003804e8057001c015400180660002021c007136a01741719071008615f462d810b00d1010e003804300ba0014031860105c641c422c81b506ae019c034c84711bd019e003803f036a0b8c0858fff091620ba031c00508b239e202ec00700c6010c22c85e1000a06d41ab803f00ba0aa400c8a9f1c523aca02ec00708b2178402182e3000a018c0da8357007e0d8c0148e790a22017405b8e2900ce3bdc1b3835706c61c141ea83ff07ce07148154067800e165c77b855f043d0176003804305c6001422c8e790a1e003c02e82ec80c7001c4da8043001e18d431584830bde0b8c14080070c56120c31a805d811205e2021c5e1000e0014755403f800e10cc29c803e805f001c0da80fb0132140422c85e1007e07844ea89d3004500260e181b9008601e402e806303ce2d3c7068e1d1a420024017831900ae27640418071190a028c33380e30172362c129820080c72fcc6018bfd15c22e8424e8319005e015c830405d80ba079c09a8ae080bb2d3c004813313b2) (ReplayFast.packedGroup 4 0x2c00480b68017000400385e50852115c0018427084a01bc4da867d12ba025401d823900c2017c7b8847908fe121c0a482e70b6e0162004c05b084602d449040018002007c001800700660b2c1648009002e1164367802f00c6019c2fc400980660b2c0038001000625a405980bb09ee0a3407084a70136093c01887e68003002400f800314ae005c1ab836900660b24005828f052200042cf8010801700cc16481c51ec20b2c004800f000e007c0018a5706c6002c1ec80a08017005c2f582f900ee3b6c4b485750a6200a41d6901f01cd0026001801f14ae005c00480330f8e10c4003836900ea1c2c2f48291049e35fc0848178801300cc218801f049a01d40094001800200fc2204007800e007c0018015000a155c32c80a71db60614166800b00360d9c1b485cd0b0a00240b28c6f038a0344707843120b238a40db8eb30391006e00280868017005400380050aae029c32c8b350006071c00c800b016600e406486750036148c157811712d5002e00281c700320024003801f002a155c0538b3500060d8c272806d1aee00a2004c007003e00540028557014e196459a80031d1a002c0e384e5003200741b181c500da3d84014901f0192002400d802a803b3a3459a8003016600e4064801b966a19d429182af120605dc4b5400b9db6)) (q (ReplayFast.packedGroup 2 0xc00682cb0aca25746478025016e247c2258919010602d407a400d8012002c0bc80070002000c4b485990125002e00480070002000c23482c902e205344b4807d0126023c0568c6f1dee3acc00c8af90a023d14220847908aa0fcc00680c08013002416480328013000c00085e1013e02b404989b5000e) (ReplayFast.packedGroup 1 0x280030002001c004808d001625a41658032801701a400b80ac8013002c00480070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24662 : (runProg 6 (evenMask 217) (s24662,get4 s24662 0) p24662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h78 h84 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u72 := (R u96 (R u88 (R u84 Z1244 84) 88) 96)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4878 u72 72) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1275 u29 29),Z6226,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2243 43),Z7032,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3189,Z7813,Z3189,Z3189⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z5068 u78 78) u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1495 93),(R Z6554 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z7280,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨Z489,Z5311,Z489,Z489⟩,⟨Z1781,Z6797,Z1781,Z1781⟩,⟨(R u113 Z2726 113),(R Z7527 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3828⟩,⟨⟨(R u16 Z790 16),Z5986,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z2021,Z6940,Z2021,Z2021⟩,⟨Z2983,Z7703,Z2983,Z2983⟩,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4909 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1314,Z6342,Z1314,Z1314⟩,⟨(R u45 Z2300 45),(R Z7128 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3234,Z7851,Z3234,Z3234⟩⟩,⟨⟨(R u22 Z261 22),(R Z5126 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u93 Z1516 93),Z6600,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2530 49),(R Z7434 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3519⟩,⟨⟨(R u107 Z548 107),(R Z5585 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1870,(R Z6842 u92 92),Z1870,Z1870⟩,⟨(R u56 Z2795 56),Z7563,(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3873⟩,⟨⟨(R u84 Z925 84),Z6016,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u56 Z2059 56),Z6958,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u43 Z3009 43),(R Z7744 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4967 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1342,(R Z6410 u92 92),Z1342,Z1342⟩,⟨(R u109 Z2328 109),Z7195,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u56 Z3272 56)⟩,⟨⟨Z341,(R Z5177 u78 78),Z341,Z341⟩,⟨Z1591,Z6708,Z1591,Z1591⟩,⟨(R u49 Z2588 49),Z7454,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5678,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u109 Z1931 109),Z6870,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2845 56),Z7597,(R u56 Z2845 56),(R u56 Z2845 56)⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6074,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2155,(R Z6993 u92 92),Z2155,Z2155⟩,⟨Z3070,Z7772,Z3070,Z3070⟩,(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5037 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1407 u92 92),Z6448,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7246,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3326⟩,⟨⟨(R u16 Z371 16),Z5244,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6730,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u84 Z2669 84),Z7482,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3761⟩,⟨⟨Z750,Z5852,Z750,Z750⟩,⟨Z1984,Z6899,Z1984,Z1984⟩,⟨(R u113 Z2934 113),Z7622,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4234 u112 112)⟩,⟨⟨(R u22 Z1112 22),(R Z6132 u92 92),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u43 Z2225 43),Z7010,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7788,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4826 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4887 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1286 93),Z6308,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2247 43),Z7069,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3197,Z7819,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z5102 u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1500 93),(R Z6566 u92 92),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2516 113),Z7292,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩,⟨⟨Z501,(R (R Z5527 u87 87) u112 112),Z501,Z501⟩,⟨(R u107 Z1818 107),(R Z6808 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 (R u22 Z2749 22) 56),Z7534,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5996,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2035,Z6944,Z2035,Z2035⟩,⟨Z2987,Z7728,Z2987,Z2987⟩,(R (R Z4733 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4919 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1318,Z6350,Z1318,Z1318⟩,⟨(R u109 Z2315 109),Z7140,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3246⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z5136 u78 78),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u22 Z1536 22),Z6638,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u113 Z2550 113),Z7441,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3561⟩,⟨⟨(R u107 Z557 107),Z5622,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1880,Z6850,Z1880,Z1880⟩,⟨Z2813,Z7580,Z2813,Z2813⟩,Z3877⟩,⟨⟨(R Z958 u20 20),Z6034,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u56 Z2066 56),Z6963,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u107 Z3033 107),(R Z7750 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4756 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4986 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1352,Z6418,Z1352,Z1352⟩,⟨(R u45 Z2332 45),Z7200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u56 Z3281 56)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z5185 u78 78) u112 112),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z6714,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u113 Z2612 113),Z7458,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3654⟩,⟨⟨(R u109 Z657 109),(R Z5700 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1956,Z6874,Z1956,Z1956⟩,⟨(R u56 Z2852 56),Z7601,(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z4104 u112 112)⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z6084,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2195,(R Z6997 u92 92),Z2195,Z2195⟩,⟨Z3095,Z7776,Z3095,Z3095⟩,(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5049 u112 112),Z141,Z141⟩,⟨(R Z1411 u92 92),Z6506,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7251 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3352⟩,⟨⟨(R u65 Z446 65),(R Z5287 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1742,Z6744,Z1742,Z1742⟩,⟨Z2681,Z7488,Z2681,Z2681⟩,Z3767⟩,⟨⟨(R Z772 u80 80),(R Z5867 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1989,Z6912,Z1989,Z1989⟩,⟨Z2950,Z7627,Z2950,Z2950⟩,Z4252⟩,⟨⟨Z1159,Z6148,Z1159,Z1159⟩,⟨(R u107 Z2229 107),Z7014,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7792,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4896 u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1304,Z6316,Z1304,Z1304⟩,⟨(R u43 Z2252 43),Z7082,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3203,Z7832,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1505 93),Z6578,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2522,(R Z7413 u92 92),Z2522,Z2522⟩,Z3496⟩,⟨⟨(R Z508 u78 78),(R (R Z5567 u87 87) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1840,Z6812,Z1840,Z1840⟩,⟨Z2777,Z7538,Z2777,Z2777⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6004,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2046,Z6950,Z2046,Z2046⟩,⟨Z2993,(R Z7734 u92 92),Z2993,Z2993⟩,(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4925,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,Z6366,Z1322,Z1322⟩,⟨(R u109 Z2320 109),Z7144,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3261⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z5159 u78 78),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1542 u29 29) u32 32),Z6676,(R (R Z1542 u29 29) u32 32),(R (R Z1542 u29 29) u32 32)⟩,⟨(R u113 Z2554 113),(R Z7445 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3585⟩,⟨⟨(R u16 Z577 16),(R Z5638 u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1886,Z6854,Z1886,Z1886⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7589 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z3882⟩,⟨⟨(R u84 Z971 84),Z6050,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R Z2099 u72 72) u112 112) u120 120),Z6967,(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R (R Z2099 u72 72) u112 112) u120 120)⟩,⟨(R u107 Z3042 107),(R Z7759 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R (R Z4762 u72 72) u78 78)⟩⟩,⟨⟨⟨Z87,Z4994,Z87,Z87⟩,⟨(R Z1359 u92 92),Z6430,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2338 45),(R Z7217 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u16 Z355 16),(R Z5192 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u96 Z1608 96),(R Z6721 u92 92),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2617 113),Z7465,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5791 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1972,Z6883,Z1972,Z1972⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7606,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩,(R (R Z4136 u78 78) u87 87)⟩,⟨⟨(R u93 Z1088 93),Z6094,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2201,Z7001,Z2201,Z2201⟩,⟨(R Z3102 u92 92),Z7780,(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R (R Z4814 u72 72) u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5056,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1429,Z6528,Z1429,Z1429⟩,⟨(R u49 Z2496 49),Z7259,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3373⟩,⟨⟨Z471,Z5297,Z471,Z471⟩,⟨Z1768,Z6760,Z1768,Z1768⟩,⟨(R u113 Z2708 113),Z7495,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩,⟨⟨Z776,Z5956,Z776,Z776⟩,⟨Z1993,Z6916,Z1993,Z1993⟩,⟨Z2962,(R Z7691 u92 92),Z2962,Z2962⟩,(R Z4450 u112 112)⟩,⟨⟨Z1163,Z6168,Z1163,Z1163⟩,⟨(R u107 Z2234 107),Z7020,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3173,Z7796,Z3173,Z3173⟩,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4903 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1310,Z6328,Z1310,Z1310⟩,⟨(R u107 Z2276 107),Z7098,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3209,Z7843,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z237 65),(R Z5119 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1510 93),Z6590,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u49 Z2526 49),Z7418,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3503⟩,⟨⟨(R u43 Z531 43),(R (R Z5578 u87 87) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1853,Z6817,Z1853,Z1853⟩,⟨(R (R Z2784 u86 86) u120 120),Z7553,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,Z3861⟩,⟨⟨Z883,Z6008,Z883,Z883⟩,⟨(R u56 Z2052 56),Z6954,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2997,(R Z7738 u92 92),Z2997,Z2997⟩,(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4932 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1326,Z6386,Z1326,Z1326⟩,⟨(R u109 Z2324 109),Z7191,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u56 Z3266 56)⟩,⟨⟨Z310,(R Z5169 u78 78),Z310,Z310⟩,⟨(R u96 Z1558 96),Z6690,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2558 113),(R Z7450 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5650,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u45 Z1892 45),Z6863,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2839 u87 87),(R Z7593 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z6064 u92 92),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6983,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3052,(R Z7768 u92 92),Z3052,Z3052⟩,(R (R Z4767 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5021,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1365,Z6438,Z1365,Z1365⟩,⟨(R u109 Z2363 109),Z7226,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320⟩,⟨⟨(R u16 Z362 16),(R Z5234 u87 87),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u96 (R u88 Z1653 88) 96),Z6725,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R Z2652 u20 20),Z7476,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3719⟩,⟨⟨Z688,(R Z5830 u112 112),Z688,Z688⟩,⟨Z1980,(R Z6891 u92 92),Z1980,Z1980⟩,⟨(R u49 Z2898 49),Z7610,(R u49 Z2898 49),(R u49 Z2898 49)⟩,(R Z4184 u78 78)⟩,⟨⟨(R u22 Z1102 22),Z6112,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2205,Z7005,Z2205,Z2205⟩,⟨(R u45 Z3108 45),Z7784,(R u45 Z3108 45),(R u45 Z3108 45)⟩,(R (R (R Z4821 u72 72) u87 87) u112 112)⟩⟩,⟨⟨⟨Z176,(R Z5064 u78 78),Z176,Z176⟩,⟨(R (R Z1438 u20 20) u32 32),(R Z6538 u92 92),(R (R Z1438 u20 20) u32 32),(R (R Z1438 u20 20) u32 32)⟩,⟨(R u113 Z2507 113),Z7264,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3413⟩,⟨⟨Z480,(R Z5304 u112 112),Z480,Z480⟩,⟨Z1774,Z6787,Z1774,Z1774⟩,⟨(R u113 Z2718 113),Z7499,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3818⟩,⟨⟨(R u16 Z782 16),Z5974,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z2006,(R Z6936 u92 92),Z2006,Z2006⟩,⟨Z2973,(R Z7696 u92 92),Z2973,Z2973⟩,Z4506⟩,⟨⟨Z1167,Z6198,Z1167,Z1167⟩,⟨(R u107 Z2238 107),Z7027,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3181,Z7804,Z3181,Z3181⟩,(R (R Z4871 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4880 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1276 u29 29),Z6230,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2244 43),Z7033,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3191,Z7814,Z3191,Z3191⟩⟩,⟨⟨Z194,(R Z5070 u78 78),Z194,Z194⟩,⟨(R u93 Z1497 93),(R Z6556 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),Z7288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩,⟨⟨Z495,Z5312,Z495,Z495⟩,⟨Z1782,Z6800,Z1782,Z1782⟩,⟨Z2734,Z7531,Z2734,Z2734⟩,Z3829⟩,⟨⟨(R u16 Z792 16),(R Z5990 u92 92),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z2026,Z6941,Z2026,Z2026⟩,⟨Z2984,Z7704,Z2984,Z2984⟩,Z4724⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4913 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1315,Z6344,Z1315,Z1315⟩,⟨(R u45 Z2309 45),(R Z7133 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3235,Z7852,Z3235,Z3235⟩⟩,⟨⟨(R u22 Z263 22),(R Z5129 u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u93 Z1517 93),Z6610,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2531 49),Z7435,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3553⟩,⟨⟨(R u107 Z551 107),(R Z5586 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1875,(R Z6844 u92 92),Z1875,Z1875⟩,⟨(R u56 Z2796 56),Z7564,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3874⟩,⟨⟨(R Z934 u86 86),Z6022,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u56 Z2061 56),Z6960,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u43 Z3018 43),(R Z7746 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R (R Z4751 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4974 u87 87) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1343,(R Z6412 u92 92),Z1343,Z1343⟩,⟨Z2329,Z7196,Z2329,Z2329⟩,(R u56 Z3275 56)⟩,⟨⟨Z344,(R (R Z5178 u78 78) u112 112),Z344,Z344⟩,⟨Z1592,Z6710,Z1592,Z1592⟩,⟨(R u113 Z2602 113),Z7455,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3637⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5682 u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1939,Z6871,Z1939,Z1939⟩,⟨(R u56 Z2846 56),Z7598,(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z6078,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2175,(R Z6994 u92 92),Z2175,Z2175⟩,⟨Z3073,Z7773,Z3073,Z3073⟩,(R Z4776 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5042 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1408 u92 92),(R Z6494 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7247,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3328⟩,⟨⟨(R u1 Z414 1),Z5245,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6735,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u84 Z2670 84),Z7483,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3762⟩,⟨⟨Z761,(R Z5854 u112 112),Z761,Z761⟩,⟨Z1985,Z6902,Z1985,Z1985⟩,⟨(R u113 Z2937 113),Z7623,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4236 u112 112)⟩,⟨⟨(R u22 Z1113 22),Z6134,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u107 Z2226 107),Z7011,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),Z7789,(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R Z4831 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4889 u72 72) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1287 93),(R Z6310 u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2248 43),Z7073,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3198,Z7828,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5103 u78 78) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1501 93),(R Z6568 u92 92),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2517 113),(R Z7401 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨Z505,(R Z5552 u87 87),Z505,Z505⟩,⟨(R u107 Z1827 107),Z6809,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 (R u22 Z2750 22) 56),Z7535,(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,Z3843⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5998,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2038,Z6945,Z2038,Z2038⟩,⟨Z2988,Z7729,Z2988,Z2988⟩,(R Z4734 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4920 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1319,Z6352,Z1319,Z1319⟩,⟨(R u109 Z2316 109),Z7141,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3252⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5137 u78 78),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u22 Z1537 22),Z6656,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u113 Z2551 113),Z7442,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R u107 Z558 107),(R Z5627 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1882,Z6851,Z1882,Z1882⟩,⟨Z2827,Z7584,Z2827,Z2827⟩,Z3878⟩,⟨⟨(R Z959 u20 20),Z6044,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u56 Z2068 56),Z6964,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3035 107),(R Z7753 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4759 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4988,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1353,Z6420,Z1353,Z1353⟩,⟨(R u45 Z2333 45),Z7201,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3291⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z5186 u78 78) u112 112),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u96 (R u93 Z1602 93) 96),Z6716,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u113 Z2613 113),Z7459,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩,⟨⟨(R u109 Z659 109),(R Z5701 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1959,Z6878,Z1959,Z1959⟩,⟨(R u56 Z2854 56),Z7602,(R u56 Z2854 56),(R u56 Z2854 56)⟩,Z4116⟩,⟨⟨Z1042,Z6086,Z1042,Z1042⟩,⟨Z2196,(R Z6998 u92 92),Z2196,Z2196⟩,⟨Z3099,Z7777,Z3099,Z3099⟩,(R Z4781 u72 72)⟩⟩,⟨⟨⟨Z159,(R Z5050 u112 112),Z159,Z159⟩,⟨Z1416,Z6514,Z1416,Z1416⟩,⟨(R u16 Z2455 16),(R Z7253 u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3355⟩,⟨⟨Z455,Z5290,Z455,Z455⟩,⟨Z1754,Z6751,Z1754,Z1754⟩,⟨(R u49 Z2682 49),(R Z7491 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩,⟨⟨(R Z773 u80 80),(R Z5868 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1990,Z6913,Z1990,Z1990⟩,⟨Z2956,Z7629,Z2956,Z2956⟩,(R (R Z4402 u87 87) u112 112)⟩,⟨⟨Z1160,Z6152,Z1160,Z1160⟩,⟨(R u107 Z2230 107),Z7016,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7793,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4841 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4897 u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,Z6318,Z1307,Z1307⟩,⟨(R u107 Z2270 107),Z7086,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3206,Z7836,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z5112 u78 78) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1506 93),Z6582,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u49 Z2523 49),Z7414,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3498⟩,⟨⟨Z509,(R Z5570 u87 87),Z509,Z509⟩,⟨Z1849,Z6813,Z1849,Z1849⟩,⟨(R Z2781 u120 120),Z7542,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6005,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2047,Z6951,Z2047,Z2047⟩,⟨Z2994,(R Z7735 u92 92),Z2994,Z2994⟩,(R Z4742 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4928,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1323,Z6368,Z1323,Z1323⟩,⟨(R u109 Z2321 109),Z7149,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨Z300,(R (R Z5160 u78 78) u112 112),Z300,Z300⟩,⟨(R u96 (R u93 Z1546 93) 96),Z6680,(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨(R u113 Z2555 113),(R Z7447 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3586⟩,⟨⟨Z579,(R Z5644 u112 112),Z579,Z579⟩,⟨Z1887,Z6855,Z1887,Z1887⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7590 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z3883⟩,⟨⟨(R u84 Z972 84),Z6058,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R (R Z2100 u72 72) u112 112) u120 120),Z6968,(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R (R Z2100 u72 72) u112 112) u120 120)⟩,⟨(R u107 Z3044 107),(R Z7763 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R (R (R Z4763 u72 72) u78 78) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4997 u112 112),Z88,Z88⟩,⟨Z1360,Z6432,Z1360,Z1360⟩,⟨(R u45 Z2339 45),Z7218,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z357,(R Z5228 u87 87),Z357,Z357⟩,⟨(R u93 Z1610 93),Z6722,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2626,Z7467,Z2626,Z2626⟩,Z3712⟩,⟨⟨(R u16 Z682 16),(R Z5802 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1973,Z6886,Z1973,Z1973⟩,⟨(R u56 (R Z2865 u24 24) 56),Z7607,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩,(R Z4138 u78 78)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6098,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2202,Z7002,Z2202,Z2202⟩,⟨(R Z3103 u92 92),Z7781,(R Z3103 u92 92),(R Z3103 u92 92)⟩,(R (R Z4817 u72 72) u87 87)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5059 u78 78) u87 87),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1434 u20 20) u32 32),Z6532,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u49 Z2502 49),Z7261,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3375⟩,⟨⟨Z472,(R Z5298 u112 112),Z472,Z472⟩,⟨Z1770,Z6763,Z1770,Z1770⟩,⟨(R u113 Z2712 113),Z7496,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3797⟩,⟨⟨(R u16 Z778 16),Z5960,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1994,Z6932,Z1994,Z1994⟩,⟨Z2965,(R Z7693 u92 92),Z2965,Z2965⟩,(R Z4452 u112 112)⟩,⟨⟨Z1164,Z6178,Z1164,Z1164⟩,⟨(R u107 Z2235 107),Z7021,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3176,Z7797,Z3176,Z3176⟩,(R Z4848 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4904 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1311,Z6334,Z1311,Z1311⟩,⟨(R u107 Z2277 107),Z7102,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3210,Z7844,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5122 u78 78) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1513 93),Z6592,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u49 Z2527 49),Z7419,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505⟩,⟨⟨(R u107 Z542 107),(R (R Z5579 u87 87) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1856,Z6830,Z1856,Z1856⟩,⟨(R Z2785 u86 86),Z7555,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3863⟩,⟨⟨(R Z907 u20 20),Z6010,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2054,Z6955,Z2054,Z2054⟩,⟨Z2998,(R Z7739 u92 92),Z2998,Z2998⟩,(R (R Z4746 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4934,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,Z6392,Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R Z7192 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3267⟩,⟨⟨Z320,(R Z5171 u78 78),Z320,Z320⟩,⟨Z1572,Z6694,Z1572,Z1572⟩,⟨Z2574,(R Z7451 u92 92),Z2574,Z2574⟩,Z3620⟩,⟨⟨(R Z613 u80 80),Z5651,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u109 Z1918 109),Z6866,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2841 56),(R Z7594 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u84 Z1019 84),Z6066,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6988,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3063,Z7769,Z3063,Z3063⟩,(R (R Z4770 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5024 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,Z6440,Z1368,Z1368⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7238 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3322⟩,⟨⟨(R u16 Z364 16),Z5235,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u96 (R u88 Z1660 88) 96),Z6726,(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨Z2662,Z7478,Z2662,Z2662⟩,Z3756⟩,⟨⟨Z696,Z5842,Z696,Z696⟩,⟨Z1981,Z6892,Z1981,Z1981⟩,⟨(R u49 Z2902 49),Z7616,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4186 u78 78)⟩,⟨⟨(R u22 Z1103 22),Z6116,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2206,Z7006,Z2206,Z2206⟩,⟨(R u109 Z3134 109),Z7785,(R u109 Z3134 109),(R u109 Z3134 109)⟩,(R (R Z4823 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5065 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1439 u20 20) u32 32),(R Z6542 u92 92),(R (R Z1439 u20 20) u32 32),(R (R Z1439 u20 20) u32 32)⟩,⟨(R u113 Z2508 113),Z7269,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨Z483,(R Z5305 u112 112),Z483,Z483⟩,⟨Z1775,Z6789,Z1775,Z1775⟩,⟨(R u113 Z2719 113),Z7500,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩,⟨⟨(R u16 Z784 16),Z5976,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z2017,Z6937,Z2017,Z2017⟩,⟨Z2975,Z7700,Z2975,Z2975⟩,(R Z4700 u112 112)⟩,⟨⟨Z1168,Z6206,Z1168,Z1168⟩,⟨(R u107 Z2239 107),Z7029,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3182,Z7805,Z3182,Z3182⟩,(R Z4873 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4882 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1278,Z6298,Z1278,Z1278⟩,⟨(R u43 Z2245 43),Z7036,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3193,Z7815,Z3193,Z3193⟩⟩,⟨⟨(R u1 Z195 1),(R Z5071 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1498 93),(R Z6562 u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),Z7289,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨Z499,(R (R Z5516 u87 87) u112 112),Z499,Z499⟩,⟨(R u43 Z1789 43),Z6802,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 (R u22 Z2747 22) 56),Z7532,(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩,Z3830⟩,⟨⟨(R u16 Z795 16),(R Z5992 u92 92),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z2028,Z6942,Z2028,Z2028⟩,⟨Z2985,Z7708,Z2985,Z2985⟩,Z4728⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4915 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1316,Z6346,Z1316,Z1316⟩,⟨(R u109 Z2313 109),Z7137,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3236⟩,⟨⟨(R u22 Z267 22),(R Z5130 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u93 Z1518 93),Z6620,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2532 49),Z7438,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3555⟩,⟨⟨(R u107 Z554 107),Z5590,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1876,(R Z6847 u92 92),Z1876,Z1876⟩,⟨(R u56 Z2797 56),(R Z7578 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3875⟩,⟨⟨Z936,Z6028,Z936,Z936⟩,⟨(R u56 Z2063 56),(R Z6961 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u107 Z3028 107),(R Z7747 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R (R (R Z4754 u72 72) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4978 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1350,Z6414,Z1350,Z1350⟩,⟨(R u45 Z2330 45),Z7198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3276⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5182 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1593 u29 29) u32 32),Z6712,(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨(R u113 Z2603 113),Z7456,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3639⟩,⟨⟨Z618,Z5685,Z618,Z618⟩,⟨Z1943,Z6872,Z1943,Z1943⟩,⟨(R u56 Z2848 56),Z7599,(R u56 Z2848 56),(R u56 Z2848 56)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u84 Z1031 84),Z6080,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2176,(R Z6995 u92 92),Z2176,Z2176⟩,⟨Z3075,Z7774,Z3075,Z3075⟩,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5044,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1409 u92 92),(R Z6496 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7248 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3333⟩,⟨⟨(R u65 Z437 65),(R Z5253 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6739,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u84 Z2674 84),Z7484,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3763⟩,⟨⟨Z764,(R Z5855 u112 112),Z764,Z764⟩,⟨Z1986,(R Z6907 u92 92),Z1986,Z1986⟩,⟨Z2942,Z7625,Z2942,Z2942⟩,Z4244⟩,⟨⟨(R u22 Z1114 22),Z6136,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z2227 107),Z7012,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),Z7790,(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R (R Z4833 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4891 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1292 93),(R Z6312 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2249 43),Z7078,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3201,Z7829,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5107 u78 78) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1503 93),Z6572,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2519 113),Z7402,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3493⟩,⟨⟨(R Z506 u78 78),(R (R Z5554 u87 87) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u107 Z1828 107),Z6810,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u22 Z2754 22),Z7536,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6000,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2043,Z6946,Z2043,Z2043⟩,⟨Z2989,Z7732,Z2989,Z2989⟩,(R (R Z4737 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4923 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1320,(R Z6362 u92 92),Z1320,Z1320⟩,⟨(R u109 Z2317 109),Z7142,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3258⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z5157 u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1538,Z6672,Z1538,Z1538⟩,⟨(R u113 Z2552 113),Z7443,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩,⟨⟨Z565,Z5629,Z565,Z565⟩,⟨Z1884,Z6852,Z1884,Z1884⟩,⟨Z2830,Z7586,Z2830,Z2830⟩,Z3880⟩,⟨⟨(R Z960 u20 20),Z6046,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u56 Z2069 56),Z6965,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u107 Z3037 107),(R Z7755 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R (R Z4760 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4989,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1354 u92 92),Z6422,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),Z7206,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u96 Z3294 96)⟩,⟨⟨(R Z352 u87 87),(R Z5190 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u96 Z1604 96),Z6717,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2614 113),Z7460,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3683⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5705,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1962,Z6879,Z1962,Z1962⟩,⟨(R u56 Z2857 56),Z7604,(R u56 Z2857 56),(R u56 Z2857 56)⟩,Z4120⟩,⟨⟨(R u22 Z1046 22),Z6088,(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨Z2199,(R Z6999 u92 92),Z2199,Z2199⟩,⟨(R Z3100 u92 92),Z7778,(R Z3100 u92 92),(R Z3100 u92 92)⟩,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5054,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1417,Z6518,Z1417,Z1417⟩,⟨Z2456,(R Z7255 u92 92),Z2456,Z2456⟩,Z3357⟩,⟨⟨Z459,(R Z5293 u112 112),Z459,Z459⟩,⟨Z1755,Z6755,Z1755,Z1755⟩,⟨(R u49 Z2688 49),Z7492,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3774⟩,⟨⟨(R Z774 u80 80),Z5872,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1991,Z6914,Z1991,Z1991⟩,⟨Z2958,Z7632,Z2958,Z2958⟩,(R (R Z4404 u87 87) u112 112)⟩,⟨⟨Z1161,Z6154,Z1161,Z1161⟩,⟨(R u107 Z2232 107),Z7018,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3158,Z7794,Z3158,Z3158⟩,(R (R Z4844 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4901 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1308,Z6320,Z1308,Z1308⟩,⟨(R u107 Z2271 107),Z7091,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3207,Z7839,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5114 u78 78) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1507 93),Z6586,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u49 Z2524 49),Z7415,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3500⟩,⟨⟨(R Z510 u78 78),(R Z5571 u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1850,Z6814,Z1850,Z1850⟩,⟨(R (R Z2782 u86 86) u120 120),Z7546,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6006,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2048,Z6952,Z2048,Z2048⟩,⟨Z2995,(R Z7736 u92 92),Z2995,Z2995⟩,(R Z4743 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4929,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1324,Z6382,Z1324,Z1324⟩,⟨(R u109 Z2322 109),Z7172,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3264⟩,⟨⟨Z308,(R Z5164 u78 78),Z308,Z308⟩,⟨(R u96 (R u93 Z1549 93) 96),Z6682,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R u113 Z2556 113),(R Z7448 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3599⟩,⟨⟨(R u16 Z582 16),(R Z5645 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1888,Z6857,Z1888,Z1888⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7591 u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z3884⟩,⟨⟨Z982,Z6060,Z982,Z982⟩,⟨(R (R (R Z2101 u72 72) u112 112) u120 120),Z6970,(R (R (R Z2101 u72 72) u112 112) u120 120),(R (R (R Z2101 u72 72) u112 112) u120 120)⟩,⟨(R u107 Z3045 107),(R Z7764 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R (R Z4765 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4999,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1361,Z6434,Z1361,Z1361⟩,⟨(R u109 Z2360 109),Z7220,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩,⟨⟨(R u16 Z358 16),(R (R Z5230 u87 87) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1611 93),Z6723,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2628,Z7468,Z2628,Z2628⟩,Z3713⟩,⟨⟨(R u16 Z683 16),(R Z5809 u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1975,Z6887,Z1975,Z1975⟩,⟨(R u56 (R Z2866 u24 24) 56),Z7608,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u22 Z1100 22),Z6100,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2203,Z7003,Z2203,Z2203⟩,⟨(R Z3104 u92 92),Z7782,(R Z3104 u92 92),(R Z3104 u92 92)⟩,(R (R Z4818 u72 72) u87 87)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5060 u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1435 u20 20) u32 32),(R Z6534 u92 92),(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨(R u49 Z2505 49),Z7262,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩,⟨⟨Z475,Z5300,Z475,Z475⟩,⟨Z1771,Z6780,Z1771,Z1771⟩,⟨(R u113 Z2713 113),Z7497,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩,⟨⟨(R u16 Z779 16),Z5962,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1995,Z6933,Z1995,Z1995⟩,⟨Z2968,(R Z7694 u92 92),Z2968,Z2968⟩,(R Z4494 u112 112)⟩,⟨⟨Z1165,Z6182,Z1165,Z1165⟩,⟨(R u107 Z2236 107),Z7023,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3179,Z7799,Z3179,Z3179⟩,(R Z4868 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4907 u78 78) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1312,Z6336,Z1312,Z1312⟩,⟨(R u107 Z2278 107),Z7103,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3211,Z7845,Z3211,Z3211⟩⟩,⟨⟨Z247,(R Z5124 u78 78),Z247,Z247⟩,⟨(R u93 Z1514 93),Z6594,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2528 49),Z7420,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩,⟨⟨(R u107 Z545 107),(R (R Z5580 u87 87) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1862,Z6833,Z1862,Z1862⟩,⟨(R (R Z2786 u86 86) u120 120),Z7557,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,Z3866⟩,⟨⟨(R u84 Z923 84),Z6012,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u56 Z2055 56),Z6956,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2999,(R Z7740 u92 92),Z2999,Z2999⟩,(R Z4748 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4935,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1338,Z6400,Z1338,Z1338⟩,⟨(R u109 Z2326 109),Z7193,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u56 Z3269 56)⟩,⟨⟨Z321,(R Z5172 u78 78),Z321,Z321⟩,⟨Z1589,Z6698,Z1589,Z1589⟩,⟨Z2575,(R Z7452 u92 92),Z2575,Z2575⟩,Z3632⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5652,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u109 Z1924 109),Z6868,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2842 56),(R Z7595 u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z6068,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6990,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3065,Z7770,Z3065,Z3065⟩,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5031 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,Z6442,Z1369,Z1369⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7242,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3324⟩,⟨⟨Z366,Z5241,Z366,Z366⟩,⟨(R u96 (R u88 Z1666 88) 96),Z6727,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨(R u84 Z2663 84),Z7479,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3758⟩,⟨⟨Z724,(R Z5844 u112 112),Z724,Z724⟩,⟨Z1982,Z6893,Z1982,Z1982⟩,⟨(R u113 Z2924 113),Z7617,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4188 u78 78)⟩,⟨⟨(R u22 Z1104 22),Z6118,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u43 Z2213 43),Z7008,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3137 109),Z7786,(R u109 Z3137 109),(R u109 Z3137 109)⟩,(R (R Z4824 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5066 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1493 93),(R Z6548 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z7270,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3418⟩,⟨⟨Z485,(R Z5306 u112 112),Z485,Z485⟩,⟨Z1779,Z6792,Z1779,Z1779⟩,⟨(R u113 Z2720 113),Z7518,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3826⟩,⟨⟨(R u16 Z786 16),Z5978,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z2018,Z6938,Z2018,Z2018⟩,⟨Z2978,Z7701,Z2978,Z2978⟩,(R Z4704 u112 112)⟩,⟨⟨Z1257,Z6214,Z1257,Z1257⟩,⟨(R u107 Z2240 107),Z7030,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3184,Z7806,Z3184,Z3184⟩,(R Z4874 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4884 u72 72) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1281 93),Z6306,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2246 43),Z7051,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3195,Z7817,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z200 1),(R Z5072 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1499 93),(R Z6564 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z7291,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3472⟩,⟨⟨Z500,(R Z5523 u87 87),Z500,Z500⟩,⟨(R u107 Z1815 107),Z6807,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2748 56),Z7533,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3831⟩,⟨⟨(R (R u16 Z798 16) u32 32),Z5994,(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨Z2032,Z6943,Z2032,Z2032⟩,⟨Z2986,Z7711,Z2986,Z2986⟩,Z4732⟩⟩,⟨⟨⟨Z35,(R (R Z4916 u78 78) u112 112),Z35,Z35⟩,⟨Z1317,Z6348,Z1317,Z1317⟩,⟨(R u109 Z2314 109),Z7139,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3239⟩,⟨⟨Z269,(R (R Z5133 u78 78) u112 112),Z269,Z269⟩,⟨Z1519,Z6628,Z1519,Z1519⟩,⟨(R u113 Z2549 113),Z7440,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3559⟩,⟨⟨(R u107 Z556 107),(R Z5593 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1879,Z6848,Z1879,Z1879⟩,⟨Z2807,Z7579,Z2807,Z2807⟩,Z3876⟩,⟨⟨(R Z957 u20 20),Z6032,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u56 Z2065 56),Z6962,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u107 Z3031 107),(R Z7748 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R (R Z4755 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4982,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1351,Z6416,Z1351,Z1351⟩,⟨(R u45 Z2331 45),Z7199,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u56 Z3278 56)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5184 u78 78) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u96 (R u93 Z1599 93) 96),Z6713,(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R u113 Z2604 113),Z7457,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3641⟩,⟨⟨(R u45 Z622 45),(R Z5699 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1955,Z6873,Z1955,Z1955⟩,⟨(R u56 Z2851 56),Z7600,(R u56 Z2851 56),(R u56 Z2851 56)⟩,(R Z4052 u78 78)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z6082,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2178,(R Z6996 u92 92),Z2178,Z2178⟩,⟨Z3089,Z7775,Z3089,Z3089⟩,(R Z4778 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5048 u112 112),Z139,Z139⟩,⟨(R Z1410 u92 92),Z6498,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7249 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),(R Z5280 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1731,Z6742,Z1731,Z1731⟩,⟨(R Z2675 u120 120),Z7485,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3765⟩,⟨⟨Z767,(R Z5866 u112 112),Z767,Z767⟩,⟨Z1988,Z6910,Z1988,Z1988⟩,⟨Z2946,Z7626,Z2946,Z2946⟩,Z4248⟩,⟨⟨(R u22 Z1115 22),Z6140,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u107 Z2228 107),Z7013,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7791,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4835 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4895 u72 72) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1293 93),Z6314,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2250 43),Z7079,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3202,Z7831,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5108 u78 78) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1504 93),Z6574,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2521 113),Z7412,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩,⟨⟨(R Z507 u78 78),(R Z5566 u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1837,Z6811,Z1837,Z1837⟩,⟨Z2768,Z7537,Z2768,Z2768⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6002,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2044,(R Z6949 u92 92),Z2044,Z2044⟩,⟨Z2991,(R Z7733 u92 92),Z2991,Z2991⟩,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4924,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,(R Z6364 u92 92),Z1321,Z1321⟩,⟨(R u109 Z2319 109),Z7143,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3260⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5158 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1539 22),Z6674,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u113 Z2553 113),(R Z7444 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3582⟩,⟨⟨(R u16 Z576 16),Z5630,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1885,Z6853,Z1885,Z1885⟩,⟨(R Z2834 u120 120),(R Z7588 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3881⟩,⟨⟨(R u84 Z970 84),Z6048,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2076,Z6966,Z2076,Z2076⟩,⟨(R u107 Z3041 107),(R Z7758 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R (R Z4761 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4993,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1355 u92 92),Z6426,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2336 45),Z7216,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u96 Z3297 96)⟩,⟨⟨Z354,(R Z5191 u78 78),Z354,Z354⟩,⟨(R u96 Z1605 96),Z6718,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2616 113),Z7464,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5789,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1970,Z6880,Z1970,Z1970⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7605,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩,(R Z4124 u78 78)⟩,⟨⟨(R Z1068 u29 29),Z6092,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2200,(R Z7000 u92 92),Z2200,Z2200⟩,⟨(R Z3101 u92 92),Z7779,(R Z3101 u92 92),(R Z3101 u92 92)⟩,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5055,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1423,Z6526,Z1423,Z1423⟩,⟨(R u49 Z2490 49),(R Z7256 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨Z469,Z5296,Z469,Z469⟩,⟨Z1756,Z6758,Z1756,Z1756⟩,⟨(R u49 Z2694 49),Z7494,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3793⟩,⟨⟨(R Z775 u80 80),Z5954,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1992,Z6915,Z1992,Z1992⟩,⟨Z2959,(R Z7688 u92 92),Z2959,Z2959⟩,(R Z4418 u87 87)⟩,⟨⟨Z1162,Z6160,Z1162,Z1162⟩,⟨(R u107 Z2233 107),Z7019,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3171,Z7795,Z3171,Z3171⟩,(R Z4846 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4902 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1309,Z6326,Z1309,Z1309⟩,⟨(R u107 Z2272 107),(R Z7097 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3208,Z7842,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z233 65),(R Z5115 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1509 93),Z6588,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u49 Z2525 49),Z7417,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3501⟩,⟨⟨(R Z511 u78 78),(R Z5576 u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1851,Z6816,Z1851,Z1851⟩,⟨(R (R Z2783 u86 86) u120 120),Z7548,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6007,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2049,Z6953,Z2049,Z2049⟩,⟨Z2996,(R Z7737 u92 92),Z2996,Z2996⟩,(R Z4744 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4930,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1325,Z6384,Z1325,Z1325⟩,⟨(R u109 Z2323 109),Z7189,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3265⟩,⟨⟨Z309,(R (R Z5167 u78 78) u112 112),Z309,Z309⟩,⟨(R u93 Z1552 93),Z6686,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2557 113),(R Z7449 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3610⟩,⟨⟨Z593,(R Z5646 u112 112),Z593,Z593⟩,⟨Z1889,Z6859,Z1889,Z1889⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7592 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R Z3976 u72 72)⟩,⟨⟨(R Z988 u87 87),(R Z6062 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6982 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3047,(R Z7765 u92 92),Z3047,Z3047⟩,(R (R Z4766 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5001,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,Z6436,Z1362,Z1362⟩,⟨(R u109 Z2361 109),Z7225,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩,⟨⟨Z360,(R Z5233 u87 87),Z360,Z360⟩,⟨(R u93 Z1614 93),Z6724,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u56 Z2645 56),Z7475,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3715⟩,⟨⟨(R u16 Z685 16),(R Z5818 u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1979,Z6888,Z1979,Z1979⟩,⟨Z2893,Z7609,Z2893,Z2893⟩,(R Z4180 u78 78)⟩,⟨⟨(R u22 Z1101 22),Z6110,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2204,Z7004,Z2204,Z2204⟩,⟨Z3105,Z7783,Z3105,Z3105⟩,(R (R Z4819 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5061 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1437 u20 20),(R Z6536 u92 92),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u113 Z2506 113),Z7263,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩,⟨⟨Z478,Z5301,Z478,Z478⟩,⟨Z1772,Z6784,Z1772,Z1772⟩,⟨(R u113 Z2714 113),Z7498,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3800⟩,⟨⟨(R u16 Z781 16),Z5964,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1996,Z6935,Z1996,Z1996⟩,⟨Z2972,(R Z7695 u92 92),Z2972,Z2972⟩,(R Z4496 u112 112)⟩,⟨⟨Z1166,(R Z6194 u92 92),Z1166,Z1166⟩,⟨(R u107 Z2237 107),Z7026,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3180,Z7801,Z3180,Z3180⟩,(R Z4869 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4908 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1313,Z6340,Z1313,Z1313⟩,⟨(R u45 Z2299 45),Z7104,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3232,Z7848,Z3232,Z3232⟩⟩,⟨⟨Z251,(R Z5125 u78 78),Z251,Z251⟩,⟨(R u93 Z1515 93),Z6598,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2529 49),Z7422,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3517⟩,⟨⟨(R u107 Z547 107),(R Z5584 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1869,(R Z6839 u92 92),Z1869,Z1869⟩,⟨Z2787,Z7562,Z2787,Z2787⟩,Z3868⟩,⟨⟨(R u84 Z924 84),Z6014,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u56 Z2057 56),Z6957,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u43 Z3005 43),(R Z7742 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4936,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,Z6406,Z1341,Z1341⟩,⟨(R u109 Z2327 109),Z7194,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3270⟩,⟨⟨Z323,(R (R Z5173 u78 78) u112 112),Z323,Z323⟩,⟨Z1590,Z6700,Z1590,Z1590⟩,⟨(R u49 Z2579 49),Z7453,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩,⟨⟨(R Z615 u92 92),Z5672,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u109 Z1925 109),Z6869,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2843 56),(R Z7596 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6072,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6992 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3067,Z7771,Z3067,Z3067⟩,(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5034,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1383,Z6446,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7244,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3325⟩,⟨⟨(R u16 Z368 16),(R Z5242 u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z6729,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R u84 Z2664 84),Z7481,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3759⟩,⟨⟨(R u16 Z732 16),(R Z5846 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1983,Z6897,Z1983,Z1983⟩,⟨(R u113 Z2928 113),Z7619,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4202⟩,⟨⟨(R u22 Z1105 22),Z6120,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u43 Z2222 43),Z7009,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3139 109),Z7787,(R u109 Z3139 109),(R u109 Z3139 109)⟩,(R (R Z4825 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5067 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1494 93),(R Z6550 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z7279,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩,⟨⟨Z488,Z5310,Z488,Z488⟩,⟨Z1780,Z6793,Z1780,Z1780⟩,⟨(R u113 Z2725 113),(R Z7522 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3827⟩,⟨⟨(R u16 Z788 16),Z5980,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z2020,Z6939,Z2020,Z2020⟩,⟨Z2979,Z7702,Z2979,Z2979⟩,(R Z4706 u112 112)⟩,⟨⟨Z1258,Z6218,Z1258,Z1258⟩,⟨(R u107 Z2241 107),Z7031,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3186,Z7808,Z3186,Z3186⟩,(R Z4876 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24662 ok24662)
