import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s43618 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3457321) (lf 1107996569342918682) (lf 1106053)) (node (lf 52231030431767) (lf 7895918118056491204636) (lf 52231030431767) (lf 52231030431767)) (node (lf 516157) (lf 9150666037728258162766) (lf 516157) (lf 516157)) (node (lf 121510733439131) (lf 1062960573539254346) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 24740957921293) (lf 3375473) (lf 1126015366704611410) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 7527091324072197799966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 1157509776025010188) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105561) (lf 135251071434764) (lf 2105561) (lf 2105561))) (node (node (lf 44531361898505) (lf 7895909104260166680592) (lf 135255501193298) (lf 44531361898505)) (node (lf 105015105904783) (lf 918828890305691692) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854107422429315212) (lf 108862456889364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1040463) (lf 135249862508564) (lf 1040463) (lf 1040463))) (node (node (lf 84628054252200188107210760) (lf 5829873772398985314328) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 1080962875072053300) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206611) (lf 1157562553523453978) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732084845) (lf 15570616342) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 135251071631396) (lf 13221798021)) (node (lf 1319069) (lf 7600842270470639566876) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 1080983765658763354) (lf 1515697) (lf 1515697)) (node (lf 9224362949183415074970) (lf 141304023285882) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 112709673787525) (lf 3473785) (lf 7748542331546732412970) (lf 112709673787525)) (node (lf 102816082649227) (lf 8855364983772758523934) (lf 102816082649227) (lf 102816082649227)) (node (lf 181424653697099) (lf 1062938032141598732) (lf 181424653697099) (lf 181424653697099)) (node (lf 16443547845) (lf 135255500619788) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638256168252850316) (lf 6862963493724590800912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7583703081) (lf 1116987273910353964) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 90170758299670) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727597867061) (lf 127554490105876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107160603) (lf 8855148807692109463576) (lf 6107160603) (lf 6107160603)) (node (lf 16711622825) (lf 8043699252721969889338) (lf 16711622825) (lf 16711622825)) (node (lf 48934106587159) (lf 93469629751338) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105593) (lf 135253084110870) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92918464454791) (lf 3424585) (lf 135255500816420) (lf 92918464454791)) (node (lf 125906229502117) (lf 927827293601644572) (lf 125906229502117) (lf 125906229502117)) (node (lf 178126521466949) (lf 141303082745889) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832738461) (lf 9224254817156718952456) (lf 14832738461) (lf 14832738461))) (node (node (lf 43432789811215) (lf 3383707) (lf 1108000970208067652) (lf 43432789811215)) (node (lf 90673421238059478307651596) (lf 7379481348182792060968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 91270270795790) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 7748371179367729233934) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46731190542357) (lf 810727106220032016) (lf 46731190542357) (lf 46731190542357)) (node (lf 1491124) (lf 8043699246124900122670) (lf 1491124) (lf 1491124)) (node (lf 14027448465) (lf 129753177489430) (lf 14027448465) (lf 14027448465)) (node (lf 16645021910) (lf 945864783331737620) (lf 16645021910) (lf 16645021910))) (node (node (lf 981886983818403978) (lf 7822230218754297856024) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12550758555) (lf 102263038115898) (lf 12550758555) (lf 12550758555)) (node (lf 1777753) (lf 1157532867782803498) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 16510681110) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7379454313395251101828) (lf 3359067) (lf 135253084913732) (lf 7379454313395251101828)) (node (lf 1333096279248805896) (lf 6862963501421172195358) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 118210990497927) (lf 909815644542287880) (lf 118210990497927) (lf 118210990497927)) (node (lf 778333) (lf 135249325637644) (lf 778333) (lf 778333))) (node (node (lf 113810124955787) (lf 7526956208386795044880) (lf 135254024699986) (lf 113810124955787)) (node (lf 6936768500368374268044) (lf 7379508371979579588652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 1157559254183215118) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873069) (lf 135253218934798) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087250813060) (lf 7822338300747308433424) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148056213) (lf 9150666020136072118318) (lf 12148056213) (lf 12148056213)) (node (lf 1744981) (lf 141300532985882) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 909811792090447894) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 103914386137229) (lf 918817895189413912) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 954875279644983372) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 1157540566109143108) (lf 14564368537) (lf 14564368537)) (node (lf 3375389) (lf 945847191548346394) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 1099005862762938394) (lf 1597575)) (node (lf 86441664369572614550765582) (lf 6641584557038233780252) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 113258154393678) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 141303754604618) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 1206988891270283277) (lf 3482023) (lf 1099008062591500396) (lf 1206988891270283277)) (node (lf 32438747504683) (lf 8043618172535514284062) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 141298385387532) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 7748515293456293724172) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849072136) (lf 702640715162943504) (lf 1099008067020685420) (lf 82209907429036952849072136)) (node (lf 792729753094504590) (lf 927836089560449068) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5302214671) (lf 1157540562887917588) (lf 5302214671) (lf 5302214671)) (node (lf 1974385) (lf 7748326146669990330388) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635262088) (lf 7526974227183351070744) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639541) (lf 900819989488533558) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319253) (lf 882795697723179044) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658419772) (lf 137450094542870) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 1107993271479074852) (lf 13355786375)) (node (lf 29140078370853) (lf 7527082315773431414812) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 1117024657305698416) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 141303754948724) (lf 8389369947) (lf 8389369947))) (node (node (lf 95118293049477) (lf 3219847) (lf 1108000968463237162) (lf 95118293049477)) (node (lf 1053937981860438154) (lf 954849990877544478) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129206509478091) (lf 135250735890444) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789388489) (lf 91268994744334) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 221205) (lf 8043555114444149587984) (lf 221205) (lf 221205)) (node (lf 11879702673) (lf 810743598894448686) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 93469293232150) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 891806194640175124) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 102815008792731) (lf 7379454317788934766616) (lf 102815008792731) (lf 102815008792731)) (node (lf 67623924883483) (lf 8043708259921224646714) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804250415315) (lf 17248600230) (lf 135804250415315) (lf 135804250415315)) (node (lf 3318163) (lf 15570878486) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111943) (lf 3162443) (lf 108863061016618) (lf 110512261111943)) (node (lf 1026919682362613892) (lf 8855419025868775440412) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377215173) (lf 725157614459142152) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087583) (lf 1062977064535949320) (lf 6376087583) (lf 6376087583))) (node (node (lf 1216014782356914191) (lf 107214598553654) (lf 1126027463345782852) (lf 1216014782356914191)) (node (lf 130304007577771) (lf 918826691416653864) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 882794047180668942) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 909818393724010510) (lf 16846250187) (lf 16846250187))) (node (node (lf 99516339658901) (lf 7600896307069098344464) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 918829989951537198) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 16510099478) (lf 16174948553) (lf 16174948553)) (node (lf 2039929) (lf 1044950572203655188) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 819738703521300504) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 8043735289215570313288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 945849391041364010) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 135256305729558) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597722763) (lf 3375457) (lf 15570878630) (lf 9597722763)) (node (lf 92919941079177) (lf 8855211861385427648542) (lf 92919941079177) (lf 92919941079177)) (node (lf 927851487757353094) (lf 141302814539784) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 729169) (lf 747687707492515852) (lf 729169) (lf 729169))) (node (node (lf 113811198697607) (lf 8043465042451602014224) (lf 16510681286) (lf 113811198697607)) (node (lf 8707709974640019669132) (lf 819749698637578284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 88520618328084) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307497500845) (lf 1062977064938602510) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838675991) (lf 7822347307946563190800) (lf 5838675991) (lf 5838675991)) (node (lf 103915996881045) (lf 95665968349230) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158293) (lf 1157540563290570778) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979451) (lf 765702099425329174) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8117414157133615939732) (lf 9150666008041444212760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341791) (lf 981896877275037772) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 141303754555460) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 891806195042828314) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 10000343173) (lf 3326251) (lf 1108019659087446042) (lf 10000343173)) (node (lf 8191210140627843104910) (lf 7600833263271384809500) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 1080980467123880020) (lf 1564857) (lf 1564857)) (node (lf 138003407855819) (lf 1157554860700041298) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 86321394720907) (lf 3228021) (lf 891820489767944234) (lf 86321394720907)) (node (lf 163831125213227) (lf 900806795349000222) (lf 163831125213227) (lf 163831125213227)) (node (lf 128107132035209) (lf 1157532865769537548) (lf 128107132035209) (lf 128107132035209)) (node (lf 15705342146) (lf 1062958373106712588) (lf 15705342146) (lf 15705342146))) (node (node (lf 114908697059469) (lf 7379409277394614468624) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288719405) (lf 8043744281021662281772) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 1157554856539291668) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856689) (lf 891802896105242644) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 702645113209454616) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 954863185017077814) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 945846092506480676) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833439) (lf 127554757672982) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 891803995215036551) (lf 3547567) (lf 1062958374717325348) (lf 891803995215036551)) (node (lf 160532187643941) (lf 837755300919853084) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630403) (lf 141296371245064) (lf 1630403) (lf 1630403)) (node (lf 8389369933) (lf 91268592091144) (lf 8389369933) (lf 8389369933))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 9003074050948594499626) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 981871588507598878) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243915) (lf 725160913396727822) (lf 129206375243915) (lf 129206375243915)) (node (lf 136905372803241) (lf 1098956382188781582) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 679963) (lf 7527055287578597376016) (lf 679963) (lf 679963)) (node (lf 16174686381) (lf 8043618181331607306286) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 13288874006) (lf 7583965261) (lf 7583965261)) (node (lf 134705544077493) (lf 8707628896098669903892) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 120409073885339) (lf 7527046284777389129752) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 8043735281518988918842) (lf 12685107355) (lf 12685107355)) (node (lf 135804116164807) (lf 141301338390610) (lf 135804116164807) (lf 135804116164807)) (node (lf 3482023) (lf 137452242026518) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370117) (lf 3342667) (lf 1062942981688754218) (lf 110511187370117)) (node (lf 100617059360903) (lf 9150666010240467468316) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840311429) (lf 88519813021704) (lf 125907840311429) (lf 125907840311429)) (node (lf 6375989279) (lf 6272559594774731063308) (lf 6375989279) (lf 6375989279))) (node (node (lf 96216999387275) (lf 136352529105016) (lf 945866985710436426) (lf 96216999387275)) (node (lf 130303739125901) (lf 92367433465896) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 909815644944941070) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 891806194237521934) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 837748703984304144) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716799950966136852) (lf 9150512897748741242926) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1728595) (lf 738678859909857306) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125068344) (lf 1062977065341255700) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85837127663781805736280084) (lf 7822320290746845429784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 109959619510344) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 1157559256062263338) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 891802896507895834) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403045515) (lf 3514795) (lf 137452242387066) (lf 10403045515)) (node (lf 101716168335497) (lf 7600842271570151194654) (lf 101716168335497) (lf 101716168335497)) (node (lf 1477229061658452036) (lf 1157562552315494408) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1827025) (lf 7748371178268217606156) (lf 1827025) (lf 1827025))) (node (node (lf 7600842263877932630150) (lf 6420169578360718196752) (lf 1108000970610720842) (lf 7600842263877932630150)) (node (lf 4228243499) (lf 8043618180232095678508) (lf 4228243499) (lf 4228243499)) (node (lf 130306960629957) (lf 738678859507204116) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 693635708220522516) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3691241495) (lf 954842294296150032) (lf 3691241495) (lf 3691241495)) (node (lf 1396149973103861782) (lf 8855355988668131672116) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 64327135043605) (lf 1157554856941944858) (lf 64327135043605) (lf 64327135043605)) (node (lf 1702429936633724986) (lf 127554354970646) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 17044242358287) (lf 1116976278928293912) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 1080976069211586636) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 115462009790546) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522847) (lf 1107993270807986202) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 11074117765) (lf 3391797) (lf 909818395200405540) (lf 11074117765)) (node (lf 270365) (lf 774704906136551452) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 1080981566635507798) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675210) (lf 141303083761772) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 112710479093899) (lf 3375481) (lf 945864784808132650) (lf 112710479093899)) (node (lf 129204361732267) (lf 8855355976573503766558) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262142083443753096) (lf 945844441829752844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 8707809035685718540300) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316510998665) (lf 711647914417700880) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288703017) (lf 981879285223211052) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 1125988427461771284) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011328954544) (lf 882796796362391572) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 3959660571) (lf 7379409281792660979736) (lf 3959660571) (lf 3959660571)) (node (lf 12416622761) (lf 1080963974583681078) (lf 12416622761) (lf 12416622761)) (node (lf 9002984002601856041108) (lf 1157559255659610148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1056895) (lf 108864805044246) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 8707809048879858073636) (lf 40134926016521)) (node (lf 125905692598437) (lf 8043699236229295472668) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 10805583894) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 945847190340386824) (lf 14832853197) (lf 14832853197))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 945864786552963140) (lf 7527046286980775231620)) (node (lf 33538124849165) (lf 1080950780444147742) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043708269824413548682) (lf 725164211931660302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621449384) (lf 891797398144368654) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3557007381) (lf 6862999522521609830416) (lf 3557007381) (lf 3557007381)) (node (lf 8855234388183685070992) (lf 7600959373956556062766) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 115459526115350) (lf 7583965201) (lf 7583965201)) (node (lf 1117027413064843444) (lf 7748515297854340235284) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 120409073868939) (lf 7600842268271616311320) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325099) (lf 981886981804605498) (lf 12819325099) (lf 12819325099)) (node (lf 1108007568621101266) (lf 141303620092020) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211529) (lf 1098993765584617494) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261177481) (lf 3391829) (lf 909834888009039940) (lf 110512261177481)) (node (lf 100066833784966) (lf 85770363699228) (lf 100066833784966) (lf 100066833784966)) (node (lf 8412670170696942895236) (lf 765700456466169864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070879) (lf 91268860526604) (lf 14967070879) (lf 14967070879))) (node (node (lf 113809185431687) (lf 6346364587667236257808) (lf 1126010970805583946) (lf 113809185431687)) (node (lf 103915460010125) (lf 8043564137036567134252) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 141302814588942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 9224254820455253835790) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283269) (lf 9150485859658302554128) (lf 117110136283269) (lf 117110136283269)) (node (lf 16443187381) (lf 954858786970566702) (lf 16443187381) (lf 16443187381)) (node (lf 981902380739748034) (lf 1157518573057687578) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641238745) (lf 1108015260638216212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 103914386186389) (lf 7822338305145354944536) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 8043735291414593568844) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 108864805806148) (lf 16711885015) (lf 16711885015)) (node (lf 3408153) (lf 765703206453198874) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624369291) (lf 3260781) (lf 127557443043410) (lf 13624369291)) (node (lf 128104447385737) (lf 7379508364282998194206) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 1157506477490077708) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 909818393589792780) (lf 1810641) (lf 1810641))) (node (node (lf 1187857) (lf 7379400270195359711248) (lf 9003074068540780544074) (lf 1187857)) (node (lf 97318524510351) (lf 7822338316140471222316) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 765700457271476244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 925743) (lf 108861583441940) (lf 925743) (lf 925743))) (node (node (lf 31337759301641) (lf 981863892060422160) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292327) (lf 8855392017465150701620) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530437) (lf 135250736005146) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846110906) (lf 107763280150550) (lf 16846110906) (lf 16846110906))) (node (node (lf 52228882915343) (lf 7379409283991684235292) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 8855392031758801862734) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 16510402689) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309861) (lf 1062958374046236698) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1138821) (lf 3506473) (lf 1044950572606308378) (lf 1138821)) (node (lf 86441664234464075638292494) (lf 8043492070646436053020) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516145) (lf 1080977168588996686) (lf 516145) (lf 516145)) (node (lf 121510733373595) (lf 1157554860163170378) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 42333143965709) (lf 3408241) (lf 129757942693996) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 8043600158137004769310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 738678858970333196) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 891806194103304204) (lf 1777825) (lf 1777825))) (node (node (lf 44531361882121) (lf 8043483056850111528976) (lf 9003074072938827055186) (lf 44531361882121)) (node (lf 105015105872015) (lf 918828890439909420) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 141300532936724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1040431) (lf 747682210471165972) (lf 1040431) (lf 1040431))) (node (node (lf 84628054252200188107194376) (lf 6346382606463792283672) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 1116991672091082804) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785941) (lf 141298385584164) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727732084797) (lf 129753513033750) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 1125991177314582564) (lf 7231862348606289805445)) (node (lf 1319065) (lf 7822203199355556839452) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 1080983765792981082) (lf 1515681) (lf 1515681)) (node (lf 9224371956382669815962) (lf 1157559260491448428) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 95118293082253) (lf 3506553) (lf 1044950573680050218) (lf 95118293082253)) (node (lf 129205167055019) (lf 927828392979054622) (lf 129205167055019) (lf 129205167055019)) (node (lf 181425459003467) (lf 1157554856002420748) (lf 181425459003467) (lf 181425459003467)) (node (lf 16443547813) (lf 9003074034455920082956) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638256168252850312) (lf 7527046280379342618640) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7583703057) (lf 1116987274044571692) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 141298250317846) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528305913909) (lf 1062940781457539092) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 711652312464211992) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 8855355991966666555450) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897046) (lf 141298654036010) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2105585) (lf 1126007667169984534) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110510650499207) (lf 3457353) (lf 9003074047650059616292) (lf 110510650499207)) (node (lf 810742502202318980) (lf 954848891365916700) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 141303619682337) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 1044950571398348808) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863553039) (lf 3539327) (lf 1062977068562481220) (lf 43433863553039)) (node (lf 90673421238059478307602444) (lf 7822230227550390878248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 141298385403918) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846266603) (lf 8707601871202370748430) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 8043600150440423374864) (lf 46732801155093) (lf 46732801155093)) (node (lf 1523892) (lf 8855355985369596788782) (lf 1523892) (lf 1523892)) (node (lf 14027432137) (lf 141303082745878) (lf 14027432137) (lf 14027432137)) (node (lf 16645021878) (lf 127556637589524) (lf 16645021878) (lf 16645021878))) (node (node (lf 981886983952621706) (lf 7379517368183718068248) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16845856939) (lf 918844283602698312) (lf 16845856939) (lf 16845856939)) (node (lf 5973401685) (lf 108863060975658) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 1099008059235991574) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7379454317793297612932) (lf 3391835) (lf 1126007670123216964) (lf 7379454317793297612932)) (node (lf 10920724719606218129416) (lf 7527046288075924013086) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 118211393151111) (lf 945844441561317384) (lf 118211393151111) (lf 118211393151111)) (node (lf 778329) (lf 6051225687487578062860) (lf 778329) (lf 778329))) (node (node (lf 113811198697611) (lf 7600743184681767469072) (lf 1126015368852095058) (lf 113811198697611)) (node (lf 8707709976289488486564) (lf 7527082324569524437036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 135250735906830) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 1044950571801001998) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519248516) (lf 8043699229632225706000) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16443154597) (lf 1080959576402952238) (lf 16443154597) (lf 16443154597)) (node (lf 48933972369477) (lf 909815645750247450) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854496202495295672) (lf 945840589646282774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572181645) (lf 918817895323631640) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 963882478765523020) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 141302815031364) (lf 16711885001) (lf 16711885001)) (node (lf 3391773) (lf 127554490155034) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597579) (lf 3244331) (lf 135255500734490) (lf 1597579)) (node (lf 122606218076303) (lf 7379454319987958022172) (lf 122606218076303) (lf 122606218076303)) (node (lf 401441) (lf 8855419056655101018196) (lf 401441) (lf 401441)) (node (lf 122610245066907) (lf 1157562556744679498) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1207006483456327693) (lf 3506545) (lf 135255769268332) (lf 1207006483456327693)) (node (lf 1342104577880981547) (lf 837756400431480862) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455598217) (lf 765700456734605324) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925349) (lf 1107993269868462092) (lf 1925349) (lf 1925349))) (node (node (lf 82209907429036952849055752) (lf 6346391609265000529936) (lf 135255769809004) (lf 82209907429036952849055752)) (node (lf 855780697969082510) (lf 927836089694666796) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 6375989263) (lf 127554154561556) (lf 6375989263) (lf 6375989263)) (node (lf 7584194641) (lf 1107970180660805652) (lf 7584194641) (lf 7584194641))) (node (node (lf 972878685320454292) (lf 7895909108658213191704) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 3825541145) (lf 918834387863830582) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 1157532867380150308) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852675792889672658288700) (lf 882798990016725014) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 909835987386449956) (lf 11208351879)) (node (lf 1315079681447624741) (lf 7822230220953321111580) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 1117024657439916144) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 1157562559563251828) (lf 6241869853) (lf 6241869853))) (node (node (lf 112710479093893) (lf 3244411) (lf 1062977066817650730) (lf 112710479093893)) (node (lf 1053944578930204810) (lf 8043744273325080887326) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 113813212455051) (lf 141303754096652) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835899561) (lf 882783596853772302) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 679957) (lf 774698309066784784) (lf 679957) (lf 679957)) (node (lf 16174686383) (lf 7600878309163263246382) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 141298653020182) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 7453250299084138692628) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120407194837147) (lf 6420241640352802766872) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584834534455803985946) (lf 8855364999165921312826) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 135804250415303) (lf 111061815795786) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 129755660517398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 909820594357878826) (lf 92918464454789)) (node (lf 1026919682631049348) (lf 9150566931048665137180) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111478853765) (lf 1157503178686709768) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054863) (lf 1099005861554978824) (lf 6376054863) (lf 6376054863))) (node (node (lf 1216014783430656015) (lf 112163273293900) (lf 9003074065242245660740) (lf 1216014783430656015)) (node (lf 95119232770189) (lf 1080956277868068904) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625469003) (lf 1157532865903755278) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 945847190743040014) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108525703317) (lf 7822257235954015617040) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325524299813) (lf 7822347324439237607470) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 17248993302) (lf 14027399313) (lf 14027399313)) (node (lf 66528305946681) (lf 8707809040083765051412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51129237020685) (lf 7379535382582227583000) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124077) (lf 1080973870054113352) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 1157540564364312618) (lf 8120901717) (lf 8120901717)) (node (lf 3375377) (lf 137455463251990) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10403029131) (lf 3408225) (lf 129755660992620) (lf 10403029131)) (node (lf 128104447402149) (lf 774706005648179230) (lf 128104447402149) (lf 128104447402149)) (node (lf 963880284776317062) (lf 1157554855733985288) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 106390194915959185433296928) (lf 7231862344203410636812) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113811198828687) (lf 684626316653428752) (lf 1099008064738984044) (lf 113811198828687)) (node (lf 8707709976289488437388) (lf 7379535393577343860780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 141297176461332) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 1099005861957632014) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 30238650343447) (lf 8043708236831480463376) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 819754096684089396) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 127554154610714) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727731871803) (lf 882795691481792534) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615939724) (lf 1080947481775046680) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 981896877409255500) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978123) (lf 1157562556342026308) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522845) (lf 7748398207562563272730) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 11074084997) (lf 3391789) (lf 1126035157108604954) (lf 11074084997)) (node (lf 999903581619609742) (lf 7822194192156302082076) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564849) (lf 1080980467258097748) (lf 1564849) (lf 1564849)) (node (lf 120410684874907) (lf 1157559258746617938) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 95117487743115) (lf 3277173) (lf 7748515309948968140842) (lf 95117487743115)) (node (lf 163831125229611) (lf 7600977379558972555294) (lf 163831125229611) (lf 163831125229611)) (node (lf 8560262142083443769540) (lf 108862456823820) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 135253218918412) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 7526983229984559317008) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288719401) (lf 963864886713696300) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 1157559254585868308) (lf 122609439695047) (lf 122609439695047)) (node (lf 132506789224625) (lf 7748371182666264117268) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080612379) (lf 6346391613663047041048) (lf 2080612379) (lf 2080612379)) (node (lf 12416639145) (lf 8043744286519220420662) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 127554355994660) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833407) (lf 1062942977795899414) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 1122313) (lf 3178821) (lf 135253219115044) (lf 1122313)) (node (lf 160532187676709) (lf 837755301054070812) (lf 160532187676709) (lf 160532187676709)) (node (lf 1663171) (lf 88520082333708) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 135249057202184) (lf 6241755165) (lf 6241755165))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 1108019660161187882) (lf 7526974222789667537028)) (node (lf 59926403964965) (lf 981871588641816606) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314800843) (lf 1157506477624295438) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789159081) (lf 135249459855374) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 8043564121643404345360) (lf 1220629) (lf 1220629)) (node (lf 11879653521) (lf 8855274920576303972398) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 17248600086) (lf 5436448785) (lf 5436448785)) (node (lf 136355885383892) (lf 9002776801278559600660) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 102815008776331) (lf 774702707113295896) (lf 102815008776331) (lf 102815008776331)) (node (lf 16845873339) (lf 8855419042361449857082) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068487) (lf 15570616481) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 135253486813206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111941) (lf 3391821) (lf 135251340083242) (lf 110512261111941)) (node (lf 819750800968704134) (lf 1080949680798302236) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412670172896167502018) (lf 141296371154952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 7748299120674179547148) (lf 8523603999) (lf 8523603999))) (node (node (lf 113809185431691) (lf 13087260796) (lf 127556906434634) (lf 113809185431691)) (node (lf 97318390243469) (lf 6862972516317008347180) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 1157536164438687758) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 7748515294555805351950) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626117) (lf 7822320286348798918672) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593222676) (lf 927837189072076846) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 1157515274522755098) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554793) (lf 1099005862360285204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280076) (lf 7896107267041817853976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 8855365009061525962828) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 135251340042282) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 1044925283838492698) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11476787339) (lf 3539297) (lf 945866983562952778) (lf 11476787339)) (node (lf 128105521160359) (lf 8043564129339985739806) (lf 128105521160359) (lf 128105521160359)) (node (lf 1477229061658451976) (lf 725157614727577612) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2105567) (lf 765703205513674764) (lf 2105567) (lf 2105567))) (node (node (lf 7600842271574581174410) (lf 6641530507245635469328) (lf 1062977068965134410) (lf 7600842271574581174410)) (node (lf 3154468879) (lf 837764097147093036) (lf 3154468879) (lf 3154468879)) (node (lf 121509793800333) (lf 1157515274120101908) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 91269397397524) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838725143) (lf 8043744265628499492880) (lf 5838725143) (lf 5838725143)) (node (lf 12416639143) (lf 918833288352202804) (lf 12416639143) (lf 12416639143)) (node (lf 102762089264516544363790356) (lf 1098966830100152346) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138004481663163) (lf 135250936365078) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696870935) (lf 83571340443672) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 1117004866096398412) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 17248878790) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178789) (lf 909835986715361306) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 13221601413) (lf 3424565) (lf 945847192219435044) (lf 13221601413)) (node (lf 270361) (lf 774704906270769180) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 1080981566769725526) (lf 1548465) (lf 1548465)) (node (lf 8191345281055680184474) (lf 134155989164148) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 112711552835723) (lf 3408249) (lf 127556637769770) (lf 112711552835723)) (node (lf 102815948431499) (lf 918821193724297246) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 1157540562351046668) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1108000966449971212) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697043081) (lf 6420223621556246741008) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288702993) (lf 9150666019036560490540) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 1157562553120800788) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9445818463007429755056) (lf 108862792433684) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6107144219) (lf 7526983234382605828120) (lf 6107144219) (lf 6107144219)) (node (lf 12416622745) (lf 1116992771602710582) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 141303754293284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056893) (lf 945863679390810134) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 1108000968060583972) (lf 40134926082057)) (node (lf 99517145063557) (lf 8855355975473992138780) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857270853) (lf 88521021857818) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853149) (lf 127554490007560) (lf 14832853149) (lf 14832853149))) (node (node (lf 7527046286980976582788) (lf 3506557) (lf 135253219377220) (lf 7527046286980976582788)) (node (lf 59927477723173) (lf 1116979577463177246) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 1157509776159227918) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992018976014504) (lf 8707556835206096961550) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5704491029) (lf 7379508356586416799760) (lf 5704491029) (lf 5704491029)) (node (lf 12550856885) (lf 8855337970971087274030) (lf 12550856885) (lf 12550856885)) (node (lf 14027448525) (lf 141301337702422) (lf 14027448525) (lf 14027448525)) (node (lf 134705476960436) (lf 8707745989688981749780) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 837756402579759242) (lf 783709906502271000) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325083) (lf 1080966173472718906) (lf 12819325083) (lf 12819325083)) (node (lf 1108004270019068102) (lf 17248993446) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178765) (lf 135254023749654) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261243017) (lf 3424597) (lf 945863685028069444) (lf 110512261243017)) (node (lf 100067236438150) (lf 7379454321087469649950) (lf 100067236438150) (lf 100067236438150)) (node (lf 8412670172895966150788) (lf 882794046778015752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967038159) (lf 765688905285681164) (lf 14967038159) (lf 14967038159))) (node (node (lf 96217938927759) (lf 6420151563962208682000) (lf 127557443305554) (lf 96217938927759)) (node (lf 130304812884133) (lf 8855220876281263800364) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 1062938032275816462) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441600868396) (lf 945864782929084430) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 810733705035423876) (lf 900799098633388048) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12685058213) (lf 8855419035764380090414) (lf 12685058213) (lf 12685058213)) (node (lf 117661972979906) (lf 882794047985975322) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905641238713) (lf 91269800083478) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572230805) (lf 7896125281440327368728) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107381) (lf 8855392030659290234956) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 141300533329988) (lf 14564384921) (lf 14564384921)) (node (lf 3424537) (lf 882796796765044762) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624500363) (lf 3309933) (lf 1062964971921309778) (lf 13624500363)) (node (lf 6789194545579406164104) (lf 8043591150937750011934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 88520081457164) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 945847190608822284) (lf 2105565) (lf 2105565))) (node (node (lf 9346855575561) (lf 7526974222785304559632) (lf 1108019662308671562) (lf 9346855575561)) (node (lf 97318524477583) (lf 8043699245025388494892) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1157518572655034388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751503) (lf 945837291111366676) (lf 8523751503) (lf 8523751503))) (node (node (lf 48929945346057) (lf 1080943083862753296) (lf 48929945346057) (lf 48929945346057)) (node (lf 16577454263) (lf 8043744285419708792884) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771155) (lf 135250266038298) (lf 134704738771155) (lf 134704738771155)) (node (lf 138004414546106) (lf 13288914966) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 52231030431771) (lf 7526983236581629083676) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292335) (lf 8855419053356566134862) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 17248993478) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326245) (lf 135253219033114) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1597573) (lf 3522857) (lf 1108000967389495322) (lf 1597573)) (node (lf 86441664369572614550798358) (lf 711654511487467548) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499769) (lf 1080977168723214414) (lf 499769) (lf 499769)) (node (lf 138003542139035) (lf 1157559258209747018) (lf 138003542139035) (lf 138003542139035))) (node (node (lf 42334217707533) (lf 3441009) (lf 134155989205108) (lf 42334217707533)) (node (lf 8560118009301034107016) (lf 819742002056183838) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125705) (lf 1157515273583230988) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 7748398199865981878284) (lf 2105553) (lf 2105553))) (node (node (lf 82208726765350394861289480) (lf 8855139796094808195088) (lf 1108015264798965842) (lf 82208726765350394861289480)) (node (lf 7010555477762724118670) (lf 8043708252224643252268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 909815645347594260) (lf 1695823) (lf 1695823)) (node (lf 647215) (lf 6272586620770541846548) (lf 647215) (lf 647215))) (node (node (lf 101715094446217) (lf 6862891440528599253016) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 98964503232564) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319301) (lf 765702107411333156) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329235005) (lf 134151559610390) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 891806195713916964) (lf 9597689991)) (node (lf 1319057) (lf 8855220867485170778140) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 1117012562812010586) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 141303754883180) (lf 6241869909) (lf 6241869909))) (node (node (lf 112710479126669) (lf 3539321) (lf 8707809052178392956970) (lf 112710479126669)) (node (lf 129204361715851) (lf 927828393113272350) (lf 129204361715851) (lf 129204361715851)) (node (lf 181425459019851) (lf 1098966829160628236) (lf 181425459019851) (lf 181425459019851)) (node (lf 15369543845) (lf 1108015260101345292) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638256168252833928) (lf 7600833256674315042832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 94566456721452) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 11141390358) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329169461) (lf 135251071500308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107389979) (lf 6420223625954293252120) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 918836586887086138) (lf 1531963) (lf 1531963)) (node (lf 1540282755513507862) (lf 141300398866500) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3187075) (lf 111063962566678) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325703) (lf 3490121) (lf 1108015261711958052) (lf 92919001325703)) (node (lf 1026919682631073957) (lf 8043744272225569259548) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907840344261) (lf 725156514947497992) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 8707809033486695284744) (lf 6376087631) (lf 6376087631))) (node (node (lf 43433863667727) (lf 981891931754414110) (lf 1099005865581510724) (lf 43433863667727)) (node (lf 97318390292645) (lf 819747499614322728) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162635) (lf 765700456868823054) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726091) (lf 882796795959738382) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 819734305474789392) (lf 46732801187861) (lf 46732801187861)) (node (lf 1523894) (lf 9150503890549486485550) (lf 1523894) (lf 1523894)) (node (lf 16174948557) (lf 134151224066070) (lf 16174948557) (lf 16174948557)) (node (lf 136356019486902) (lf 135253218983956) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1286173) (lf 7527091320773662916632) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 8855365006862502707272) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 909820594022334506) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 135255768793110) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7379454317793767399558) (lf 3539291) (lf 111063963320394) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 7600833264370896437278) (lf 97318121824421) (lf 97318121824421)) (node (lf 963883583378350274) (lf 1157540562082611208) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778321) (lf 6272586616372495335436) (lf 778321) (lf 778321))) (node (node (lf 96217938911367) (lf 7822104113566684741648) (lf 129757942956140) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 8855247897879028072492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 141303754113038) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 9002956941965119864846) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 918813497142902800) (lf 2080579607) (lf 2080579607)) (node (lf 16443154581) (lf 1080959576537169966) (lf 16443154581) (lf 16443154581)) (node (lf 64327135158341) (lf 1157536165243994138) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 135250265194518) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730837) (lf 954846692342661144) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684992669) (lf 963882478899740748) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 1157554859760517188) (lf 14564270233) (lf 14564270233)) (node (lf 3440925) (lf 1062940781860192282) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 106661890015364) (lf 3260715) (lf 9003074042152501477402) (lf 106661890015364)) (node (lf 999887088878043278) (lf 6862963500321660567580) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 96718788214909369626001440) (lf 981901275321548884) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245001371) (lf 141302815146066) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1207006484530069517) (lf 3539313) (lf 135256306139252) (lf 1207006484530069517)) (node (lf 1342104577880981547) (lf 837756400565698590) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107668906181) (lf 1157518572118163468) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876163) (lf 9224254819355742208012) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 6420178585559972954128) (lf 79724190736521) (lf 79724190736521)) (node (lf 855780697969049742) (lf 8043735273822407524396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 141302814638100) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 747687708029386772) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 972878685320454280) (lf 8043483061248158040088) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8120639529) (lf 918834387998048310) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771093) (lf 909817295487451172) (lf 134704738771093) (lf 134704738771093)) (node (lf 114852675792889672121417788) (lf 108863060000790) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 945864784405479460) (lf 13355835527)) (node (lf 1315079681447624741) (lf 819740902544556060) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 131949852065904) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369941) (lf 137455463571578) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552835717) (lf 3277179) (lf 1099005863836680234) (lf 112711552835717)) (node (lf 1053944579064422538) (lf 8855419026968287068190) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314784459) (lf 1125988426924900364) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108474212521) (lf 108861180788750) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 221207) (lf 774698309201002512) (lf 221207) (lf 221207)) (node (lf 11879686313) (lf 819750798149206062) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 107762944606230) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205941) (lf 7748398204264028389396) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 102814874558603) (lf 6715389545532692463640) (lf 102814874558603) (lf 102814874558603)) (node (lf 11585104751533025091610) (lf 927843786141843514) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122609976631495) (lf 141300801519690) (lf 122609976631495) (lf 122609976631495)) (node (lf 3416479) (lf 134153707094038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110510650499205) (lf 3244363) (lf 945849391376908330) (lf 110510650499205)) (node (lf 100617059377319) (lf 981870488995971100) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 725160912994074632) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604055) (lf 9003074032256896827400) (lf 8523604055) (lf 8523604055))) (node (node (lf 1216014783430770703) (lf 117660831432790) (lf 9224434994127162933316) (lf 1216014783430770703)) (node (lf 130303739125925) (lf 1080956278002286632) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 108862456840206) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 127554490056718) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190661) (lf 8043618164838932889616) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 8043708253324154880046) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 137449758998550) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710125068344) (lf 9002956945263654748180) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85835946946058649289785356) (lf 8043618169236979400728) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 1080973870188331080) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 141302814818346) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 747687708432039962) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11476770955) (lf 3440993) (lf 134153707503732) (lf 11476770955)) (node (lf 97318121824393) (lf 774706005782396958) (lf 97318121824393) (lf 97318121824393)) (node (lf 963883583311200390) (lf 1157559253780561928) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1827037) (lf 891802895568371724) (lf 1827037) (lf 1827037))) (node (node (lf 6420178585566483398790) (lf 5829873768000938803216) (lf 135255769530476) (lf 6420178585566483398790)) (node (lf 1433647) (lf 7527109346167288709164) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 725164212334313492) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152620) (lf 135255500636174) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47830836387863) (lf 8855364976076177129488) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 8043618184630142189620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045637) (lf 141302814687258) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827243499579) (lf 108862657298454) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615890572) (lf 1080947481909264408) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309039) (lf 9150666036628746534988) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 111063963279434) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359007) (lf 1107978977156612122) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221568645) (lf 3457325) (lf 882796797436133412) (lf 13221568645)) (node (lf 1318945) (lf 8043555121041219354652) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 1117009264277127252) (lf 1564833) (lf 1564833)) (node (lf 138003407855771) (lf 141303754670162) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 112709673787531) (lf 3309941) (lf 9002893906963499352106) (lf 112709673787531)) (node (lf 102816082665643) (lf 7896125284738862252062) (lf 102816082665643) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 909815644810723340) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 1107996568403394572) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 7895918111459421437968) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288719377) (lf 8855419034664868462636) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 135250735955988) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011597586640) (lf 1107975678219026452) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 32437673631771) (lf 6420178589958019465240) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639129) (lf 963870384271835190) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 141302814769188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093889002893577273406) (lf 135251339067414) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 1107996570014007332) (lf 22541666230281)) (node (lf 99517413531813) (lf 7600977378459460927516) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 141296773898254) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 882796795557085192) (lf 8389369885) (lf 8389369885))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 1126035158182346794) (lf 7527046280383705464964)) (node (lf 59926403964941) (lf 9150666011339979096094) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416439435) (lf 88520215674894) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835670185) (lf 6051225688587089690638) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1946361877) (lf 8855220860888101011472) (lf 1946361877) (lf 1946361877)) (node (lf 16174686377) (lf 837765196524503086) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 111061479538710) (lf 7583965257) (lf 7583965257)) (node (lf 136355885383860) (lf 1107978976753958932) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 120407194820747) (lf 774702707247513624) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916399583387) (lf 9150566947541339553850) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571270) (lf 17248878758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 127557442355222) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001391241) (lf 3457357) (lf 1125993376472055850) (lf 92919001391241)) (node (lf 100067236446375) (lf 1080949680932519964) (lf 100067236446375) (lf 100067236446375)) (node (lf 7822338331541218279556) (lf 725164211529007112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070935) (lf 1107966881589002252) (lf 14967070935) (lf 14967070935))) (node (node (lf 87420906365063) (lf 5756068777307456864272) (lf 1098989373041311818) (lf 87420906365063)) (node (lf 130304007577765) (lf 7527055302971760164908) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 945844441963970574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 1044942875219492878) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670533) (lf 7896107262643771342864) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622757) (lf 927837189206294574) (lf 12416622757) (lf 12416622757)) (node (lf 6107603027) (lf 91270270894106) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456473) (lf 135255500685332) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736230924) (lf 900803496679899160) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 927853681746493516) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 141303754342442) (lf 14564384981) (lf 14564384981)) (node (lf 3522833) (lf 8707601877799440515098) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13624270987) (lf 3178861) (lf 127556906172490) (lf 13624270987)) (node (lf 128104447402121) (lf 8855220868584682405918) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101460473106039078920) (lf 1157503178955145228) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1826977) (lf 882796795825520652) (lf 1826977) (lf 1826977))) (node (node (lf 7600842271574581174406) (lf 6715317483540607893520) (lf 1099005865984163914) (lf 7600842271574581174406)) (node (lf 4228243471) (lf 900814491930394668) (lf 4228243471) (lf 4228243471)) (node (lf 130305886822541) (lf 91270270844948) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 765693303332192276) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1253401) (lf 963849493550907408) (lf 1253401) (lf 1253401)) (node (lf 16577405111) (lf 918833288486420532) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400632852) (lf 1157559254988521498) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846242010) (lf 1125990074983677974) (lf 16846242010) (lf 16846242010))) (node (node (lf 52228882915351) (lf 6346391615862070296604) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325111) (lf 1117004866230616140) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 141303083483244) (lf 67626072629275) (lf 67626072629275)) (node (lf 3195173) (lf 945864783734390810) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 11074183301) (lf 3359031) (lf 127554490236964) (lf 11074183301)) (node (lf 270353) (lf 7379481341585722294300) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 1117010363788755030) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675162) (lf 141303620632692) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 86321394720901) (lf 3424633) (lf 1062958375119978538) (lf 86321394720901)) (node (lf 129205167038635) (lf 918821193858514974) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 127554154496012) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676933) (lf 1062977064804384780) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559501) (lf 6420241635954756255760) (lf 114910844559501) (lf 114910844559501)) (node (lf 7583703085) (lf 1080958476891324460) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 88521021014038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 909818394126663700) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 7822131139562495524888) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 100064014860342) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834291348) (lf 1125990077601628196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1056889) (lf 127556502716438) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1188989886728962057) (lf 3375433) (lf 1062977066414997540) (lf 1188989886728962057)) (node (lf 125906229469349) (lf 918820094212669468) (lf 125906229469349) (lf 125906229469349)) (node (lf 178125984563269) (lf 17248600097) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832804045) (lf 1062940780652232712) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3539325) (lf 1044950575424880708) (lf 1171471)) (node (lf 59926403915789) (lf 86869875327006) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058123378647646346) (lf 738678859104550926) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117020815994978472) (lf 747687707626733582) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5704687637) (lf 7527082309176361648144) (lf 5704687637) (lf 5704687637)) (node (lf 12483739828) (lf 900815591442022446) (lf 12483739828) (lf 12483739828)) (node (lf 14027448521) (lf 15570575382) (lf 14027448521) (lf 14027448521)) (node (lf 1117027413064843444) (lf 1107993270405333012) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 981871590655615114) (lf 7379508360984463310872) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16845889723) (lf 1080966173606936634) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568621101254) (lf 141304022745210) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3244301) (lf 129757942218774) (lf 3244301) (lf 3244301)))) (node (node (node (lf 6198790635083801870468) (lf 3473749) (lf 127556503519300) (lf 6198790635083801870468)) (node (lf 1384489) (lf 8043537107742221467678) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 1157532865501102088) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 108861046571020) (lf 14967038111) (lf 14967038111))) (node (node (lf 113810124972175) (lf 6862873421732043227152) (lf 1062964974068793426) (lf 113810124972175)) (node (lf 130303739076749) (lf 783720901484331052) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 1157554856136638478) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639371844329504812) (lf 127556637540366) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 954848893111279748) (lf 900799098767605776) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12685058197) (lf 981880384600621102) (lf 12685058197) (lf 12685058197)) (node (lf 119860996235458) (lf 1157532866709061658) (lf 119860996235458) (lf 119860996235458)) (node (lf 9445854497302812360920) (lf 882790193923571734) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572230797) (lf 8043699234030272217112) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107373) (lf 9150539935839179931724) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 909834887673495620) (lf 14564368585) (lf 14564368585)) (node (lf 3473689) (lf 108862792482842) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7453250302387237781643) (lf 3342701) (lf 1098993768940339282) (lf 7453250302387237781643)) (node (lf 8560118009301034123428) (lf 810734802801426462) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 141296639590412) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 127554490040332) (lf 1810593) (lf 1810593))) (node (node (lf 26939175854093) (lf 7600761199080276983824) (lf 1062977069502005330) (lf 26939175854093)) (node (lf 105015105904807) (lf 8855355984270085161004) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707800064226900869260) (lf 882794047583322132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751471) (lf 127553281114132) (lf 8523751471) (lf 8523751471))) (node (node (lf 48932092846101) (lf 1116971880881782800) (lf 48932092846101) (lf 48932092846101)) (node (lf 16577388711) (lf 963869284760207412) (lf 16577388711) (lf 16577388711)) (node (lf 119311307530389) (lf 141303754211354) (lf 119311307530389) (lf 119311307530389)) (node (lf 138004414546106) (lf 111061815083030) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 34636696838159) (lf 7600770212876601507868) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292319) (lf 981897976786665550) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439179) (lf 1157540566511796298) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408169) (lf 1126008768829538330) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 1138823) (lf 3162411) (lf 1062977065743908890) (lf 1138823)) (node (lf 86441664369572614550798350) (lf 6346436651858344083484) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 1117005965742243918) (lf 499761) (lf 499761)) (node (lf 122610245066955) (lf 135253487525962) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 42334217805837) (lf 3457393) (lf 16510681254) (lf 42334217805837)) (node (lf 1400875) (lf 7527109338470707314718) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 91270270779404) (lf 128106595147913) (lf 128106595147913)) (node (lf 1712289) (lf 1107978976217088012) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849072140) (lf 702640715028725776) (lf 1126035160866701394) (lf 82209907429036952849072140)) (node (lf 855780697969082534) (lf 8855364991469339918380) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 6375989323) (lf 945844442366623764) (lf 6375989323) (lf 6375989323)) (node (lf 8523472943) (lf 891797398547021844) (lf 8523472943) (lf 8523472943))) (node (node (lf 119307280490633) (lf 7379400274593406222360) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639449) (lf 837769594705231926) (lf 3825639449) (lf 3825639449)) (node (lf 117112149942421) (lf 1157518573728776228) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658419804) (lf 16510140438) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 1107978977827700772) (lf 11208302727)) (node (lf 1351717) (lf 783712105525526556) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 119855224160346) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 1157562559026380908) (lf 6241869901) (lf 6241869901))) (node (node (lf 112711552868493) (lf 3187075) (lf 9002956957358282653738) (lf 112711552868493)) (node (lf 837765199746654346) (lf 8043735266125826129950) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410416455883) (lf 1157559254048997388) (lf 120410416455883) (lf 120410416455883)) (node (lf 9003074085041038983332) (lf 1107966881723219982) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 188437) (lf 7822194185559232315408) (lf 188437) (lf 188437)) (node (lf 11879702697) (lf 7600869301964008489006) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 17248337942) (lf 5436465229) (lf 5436465229)) (node (lf 1675407239156768820) (lf 7231889370199221420052) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 87421711769739) (lf 6641584554839210524696) (lf 87421711769739) (lf 87421711769739)) (node (lf 67624059232299) (lf 918836587021303866) (lf 67624059232299) (lf 67624059232299)) (node (lf 119311441748167) (lf 13288915105) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 115462009143318) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370119) (lf 3539273) (lf 882798996593606698) (lf 110511187370119)) (node (lf 1026915284316102788) (lf 963856090620674076) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 112713432342661) (lf 1157502079175065608) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604059) (lf 1108000966181535752) (lf 8523604059) (lf 8523604059))) (node (node (lf 1215997190170869775) (lf 927848737299611694) (lf 135255501078596) (lf 1215997190170869775)) (node (lf 97318390292621) (lf 8043618178033072422952) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 1157518572252381198) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 108862792384526) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 7527109330774125920272) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 918829989817319470) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 141303619682326) (lf 14027432081) (lf 14027432081)) (node (lf 16577642678) (lf 1107996568940265492) (lf 16577642678) (lf 16577642678))) (node (node (lf 15944730714125) (lf 7600878297068635340824) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260044443) (lf 927851482857455688) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973401625) (lf 1157536166317735978) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 1126029657402867734) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7379454317793767399556) (lf 3318163) (lf 115462009831506) (lf 7379454317793767399556)) (node (lf 101716168335525) (lf 8043555122140730982430) (lf 101716168335525) (lf 101716168335525)) (node (lf 7896134315035445444742) (lf 127554154463240) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761937) (lf 1107970180123934732) (lf 761937) (lf 761937))) (node (node (lf 113810124955783) (lf 7895891089861657165840) (lf 134155989467252) (lf 113810124955783)) (node (lf 8707709976289488486540) (lf 810742499382820908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629963) (lf 1157562552718147598) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 1108000966584188942) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691192343) (lf 918813497277120528) (lf 3691192343) (lf 3691192343)) (node (lf 101716973625493) (lf 1116988373556199470) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 945844442769276954) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827377979483) (lf 91270471254038) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117288054694580748428) (lf 8043744270026546003992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228341807) (lf 8855419052257054507084) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 1157559257807093828) (lf 16711884953) (lf 16711884953)) (node (lf 3473693) (lf 135251071549466) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 9463472261) (lf 3309867) (lf 1108015261040869402) (lf 9463472261)) (node (lf 999903581619609754) (lf 7527046286976412385308) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564861) (lf 981901275455766612) (lf 1564861) (lf 1564861)) (node (lf 138003676356763) (lf 1062964971585765458) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 1207006484530167821) (lf 3178869) (lf 137455463612538) (lf 1207006484530167821)) (node (lf 163830319906859) (lf 8043681222930297585694) (lf 163830319906859) (lf 163830319906859)) (node (lf 128106595131529) (lf 882794047046451212) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 945864782794866700) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015053) (lf 6862900443329807499280) (lf 97316511015053) (lf 97316511015053)) (node (lf 855780147877691534) (lf 954857687458938924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858300559) (lf 1062938032678469652) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 7231862348601457147924) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161560200) (lf 702645113075236888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8120639513) (lf 927841587252805686) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 1157536165915082788) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792886373586534460) (lf 945849385739436054) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 127556637720612) (lf 13356032135)) (node (lf 160531650773029) (lf 8043618171436002656284) (lf 160531650773029) (lf 160531650773029)) (node (lf 1614019) (lf 136347898577016) (lf 1614019) (lf 1614019)) (node (lf 6241820701) (lf 141304023400570) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552966797) (lf 3342715) (lf 135255500865578) (lf 112711552966797)) (node (lf 1417261) (lf 9150566932148176764958) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 1157562552583929868) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803273) (lf 127552878460942) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 679959) (lf 7379481334988652527632) (lf 679959) (lf 679959)) (node (lf 11879686289) (lf 7600896323561772761134) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 141300398063638) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 1044928581970771988) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407060603019) (lf 6862963498122637312024) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107371) (lf 927843786276061242) (lf 12685107371) (lf 12685107371)) (node (lf 135804653068499) (lf 115459862306898) (lf 135804653068499) (lf 135804653068499)) (node (lf 3449251) (lf 16510402582) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001325701) (lf 3293515) (lf 127554758688810) (lf 92919001325701)) (node (lf 96218610196615) (lf 981870489130188828) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 1157506477221642248) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 747678911399362572) (lf 6376054815) (lf 6376054815))) (node (node (lf 87420906365067) (lf 131954482593904) (lf 1108019661906018372) (lf 87420906365067)) (node (lf 130304812884139) (lf 1116985075021316136) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388872717) (lf 141300532887566) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126029664986939562) (lf 1062940781054885902) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 117108257235077) (lf 837748703850086416) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716799950966136868) (lf 8855364992568851546158) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8855378520966094717072) (lf 141304022384662) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1693423836756377656) (lf 1108000966986842132) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85837127537679366701088780) (lf 7600959361861928157208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 1117002667207360584) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 1157554858015686698) (lf 8120901705) (lf 8120901705)) (node (lf 3440913) (lf 6272631660065350516762) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624254603) (lf 3473761) (lf 16510402726) (lf 13624254603)) (node (lf 128104984289447) (lf 7379481342685233922078) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 141303754063880) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 7453223273088327909388) (lf 1827033) (lf 1827033))) (node (node (lf 7600770206283894702214) (lf 6346382602065745772560) (lf 8707809069770579001418) (lf 7600770206283894702214)) (node (lf 34637770743823) (lf 7600896322462261133356) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323533) (lf 1157509776561881108) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 9003074035555431710734) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447000599) (lf 927820696531877904) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 7822338320538517733428) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 1062938033081122842) (lf 64327672045589) (lf 64327672045589)) (node (lf 1702428837122097210) (lf 945846087204503574) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1302559) (lf 1116976278794076184) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1080976069077368908) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 141300801781834) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408159) (lf 891820488694202394) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 10000375941) (lf 3506477) (lf 108862792564772) (lf 10000375941)) (node (lf 270367) (lf 8855211860285916020764) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 116556689277012) (lf 2105535) (lf 2105535)) (node (lf 138003407790235) (lf 1157562557281550418) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 95118293049483) (lf 3252619) (lf 909835987789103146) (lf 95118293049483)) (node (lf 96218878664843) (lf 8043699237328807100446) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769480) (lf 1157536164304470028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 1044950571666784268) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559503) (lf 8043492064049366286352) (lf 114910844559503) (lf 114910844559503)) (node (lf 7583703087) (lf 981879285088993324) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 141303754162196) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011597390000) (lf 765703206050545684) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 50029859676187) (lf 6862900447727854010392) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 981884782781349942) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 1157554857613033508) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105473) (lf 1125993373518610454) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 1044950573277397028) (lf 40133852274697)) (node (lf 95119098552453) (lf 7822338307344378200092) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 88520619204628) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 909818393321357320) (lf 14832853205) (lf 14832853205))) (node (node (lf 7527046286980976582794) (lf 3441021) (lf 909835989533933636) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1080950780309930014) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456770) (lf 141296773808142) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621449416) (lf 747682210068512782) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5704458261) (lf 783705508455759888) (lf 5704458261) (lf 5704458261)) (node (lf 16174686353) (lf 837765196658720814) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 141300800765974) (lf 5436416017) (lf 5436416017)) (node (lf 136355885252788) (lf 9224137730163476873236) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 120409073901723) (lf 7379481339386699038744) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 981886981670387770) (lf 138001394393243) (lf 138001394393243)) (node (lf 999917878962176198) (lf 141303083221100) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3383707) (lf 1062964968028782614) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187435657) (lf 3490125) (lf 108864805847108) (lf 110511187435657)) (node (lf 95668787273862) (lf 1116978477951549468) (lf 95668787273862) (lf 95668787273862)) (node (lf 8412634141899923931268) (lf 738678858701897736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070927) (lf 738667307118805004) (lf 14967070927) (lf 14967070927))) (node (node (lf 96216999387271) (lf 5829855753602429288464) (lf 135253487829066) (lf 96216999387271)) (node (lf 130304007577741) (lf 7600842279266732589100) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 1157540562485264398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 1107993270002679822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136348821) (lf 8043681215233716191248) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622741) (lf 8855392014166615818286) (lf 12416622741) (lf 12416622741)) (node (lf 120410953392339) (lf 765700457674129434) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775456441) (lf 9003074038853966594068) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86322065875085) (lf 900803496814116888) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 927853681880711244) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1157562554597195818) (lf 14564384969) (lf 14564384969)) (node (lf 3375385) (lf 1107975678621679642) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11476885643) (lf 3244397) (lf 135253487566922) (lf 11476885643)) (node (lf 97318121808009) (lf 783713205037154334) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 725160913262510092) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 108862792368140) (lf 1810649) (lf 1810649))) (node (node (lf 7600842271574514024582) (lf 6862891436130552741904) (lf 135255501127754) (lf 7600842271574514024582)) (node (lf 97318524510375) (lf 7600977387255553949740) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629901) (lf 141298385453076) (lf 130306960629901) (lf 130306960629901)) (node (lf 1040497) (lf 882786895388655636) (lf 1040497) (lf 1040497))) (node (node (lf 13745439023113) (lf 981863891926204432) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 927840487741177908) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 135250265251866) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846241978) (lf 93469628776470) (lf 16846241978) (lf 16846241978))) (node (node (lf 34636696870927) (lf 6862900449926877265948) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 112158642765900) (lf 12819325103) (lf 12819325103)) (node (lf 104575551798932480008470554) (lf 141303620354164) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3227941) (lf 127556637638682) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 13221666949) (lf 3359035) (lf 1062940782531280932) (lf 13221666949)) (node (lf 1319071) (lf 7527055294175667142684) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 117656200904790) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029609626) (lf 17248993512) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 95117487743109) (lf 3449251) (lf 135253219164202) (lf 95117487743109)) (node (lf 129204227498123) (lf 8043708244528061857822) (lf 129204227498123) (lf 129204227498123)) (node (lf 1486237360290627659) (lf 141302814572556) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15906676901) (lf 1099005861823414284) (lf 15906676901) (lf 15906676901))) (node (node (lf 7674566190327676371080) (lf 6715389541134645952528) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288670225) (lf 1080958477025542188) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 141297579147286) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867093) (lf 945847191145693204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959676955) (lf 8043492068447412797464) (lf 3959676955) (lf 3959676955)) (node (lf 12416524441) (lf 8043681238323460374586) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 1157562554194542628) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 1062957271447273494) (lf 1056881) (lf 1056881)))) (node (node (node (lf 84122371432583) (lf 3408201) (lf 1099005863434027044) (lf 84122371432583)) (node (lf 99517413499013) (lf 918820094346887196) (lf 99517413499013) (lf 99517413499013)) (node (lf 178126521434181) (lf 17248878625) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832803997) (lf 135251071401992) (lf 14832803997) (lf 14832803997))) (node (node (lf 25840603766799) (lf 3359103) (lf 8707809066472044118084) (lf 25840603766799)) (node (lf 59927477723149) (lf 7527046293573482151976) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634058124478159274122) (lf 1157515273717448718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621220008) (lf 891802895702589454) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 29139004497941) (lf 7822230214356251344912) (lf 29139004497941) (lf 29139004497941)) (node (lf 12483739828) (lf 7600977388355065577518) (lf 12483739828) (lf 12483739828)) (node (lf 16174948559) (lf 17248878614) (lf 16174948559) (lf 16174948559)) (node (lf 136905775308983) (lf 909835986312708116) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983952629915) (lf 7527082313574408159256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610971) (lf 1116994970625966138) (lf 138001528610971) (lf 138001528610971)) (node (lf 1108007568553951430) (lf 882798996258062378) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293453) (lf 134155988795414) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379382255801213173892) (lf 3359063) (lf 1062957275339915332) (lf 7379382255801213173892)) (node (lf 10920724719606218129416) (lf 756691607272882206) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 113812943986823) (lf 141300532838408) (lf 113812943986823) (lf 113812943986823)) (node (lf 14966972575) (lf 945832893064855564) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198713999) (lf 7379382255796850196496) (lf 1098993771087822930) (lf 113811198713999)) (node (lf 130304812884109) (lf 783720901618548780) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 1098966829294845966) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441399271468) (lf 1098987170259959822) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 954862087519273109) (lf 7600977371862391160848) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16443220149) (lf 981880384734838830) (lf 16443220149) (lf 16443220149)) (node (lf 119861130453186) (lf 108862456938522) (lf 119861130453186) (lf 119861130453186)) (node (lf 9445854497302812229816) (lf 108861986127894) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719730843) (lf 8855355973274968883224) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107357) (lf 954875279510765644) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 945863684692525124) (lf 16711885013) (lf 16711885013)) (node (lf 3490073) (lf 909818394529316890) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155085) (lf 3285391) (lf 135254024437842) (lf 1155085)) (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 725164211797442572) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 1062940780920668172) (lf 1777873) (lf 1777873))) (node (node (lf 44531361898509) (lf 7822122127965194256400) (lf 1099005866521034834) (lf 44531361898509)) (node (lf 96218744414351) (lf 9150503889449974857772) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 1157532866306408468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7583948847) (lf 1062930883167830036) (lf 7583948847) (lf 7583948847))) (node (node (lf 84628054252200188107210772) (lf 79173293932560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1107989974287311014) (lf 981883683269722164) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510330785989) (lf 1125988427864424474) (lf 121510330785989) (lf 121510330785989)) (node (lf 138004414546106) (lf 115459861659670) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 52228882882575) (lf 7822131141761518780444) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 981897976920883278) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 141302815080522) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424553) (lf 7748542322750639390746) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p43618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49363b58d80a49704cc36186c70d161e845cd8b9d0d0a10ac2148425083e105c38f872117222dac0a8815702b20d144e48a2d0792086c1c785d30c6a0f640c881d10fc61eb43ec81830066492491f8125050a251401a8ac4a4931e845cd85d3071e04cc10d8b9d145a18d41ec819103a21f8c3d687d9030600cc43587a3173223243cb8685085610a4035800d24921b8c5c680b30a62048c33580d901aa2e3c3288a84a49300cc363868b0f461a143408429084a1bd492084f509320a14923cb8900762b12922c815002e1a2c16e924386c2092a906c63503a92056345807f0da21e845cd87a317322e743cb86810cf6448c11382dd15d21bd418e83d7058613d440a859d0f622e4445c871f0c5a1e3a891c425083e448a2dac7a3173214c45ce863100fe1e845cd87970cf610ac20f85b5241a28b405181e9128a08741918345036206a49198b97150a272432485d30cd621bc3d887d1020e02f491c520d8c621e5c20f841704320f643c788bb0f661fa40e9819107920d122dac7a10e6a1ccc5cd8b9d0f2e1a0433d8673026644fc0a881570c3227245168b970436174c1ec9205241a19145ca8b8f08ba16d2920d23f00fe04cc3d08b9b173a1e8c3cb8ae90dda1bd41eb86c30d721adc3a192411c521ccc39a815102ae2724516821b071e174c31a875103aa462c44d52418f422e6c5ce88c90d0a1a042158429083e105c38f872117222dac0ab8345079201ac8eb800d00b2048c01691eea47f1e845cd8b9d0f461a1433d8429083e0b8437686f50d8a1adc27d84430e662e4438f922aa47b373c65182b11b2d48ee3d186850cf61a7c01086ed0dea1b1427d52398f462e6434286730852105c1858521246f2cb437f8b8ea46b344c20f867b085607b45169233026a2722919c681085610940c5523187820cf2915cdd1194e10a420f922b1b3148be00e922d80ee0032915c2e105622ba2914c3c50689489e351913aa44b01c40e152239c2248860978d42a43f0f140dd521d80d6003290dc6850d02006c0078498a433132415880fb1245485e2148417005e00b4182521580e20032909c34d046548463d186c70dd5483e31d81af03d5483631586432409482e196823504f5482690483cf07962862904ca0d07ae28c2903c79d0b8a190c335446d886211b28f7c54323dd48168e681d4a40719cc2915201882e19cc10851ff835a00328fec69708b547ee03580b4a3f319ac3ca88bf10d147de40c8352a3eb08841ef83f5085947ce34c8248a3e30c9417351ef888612528eec42f0a7a195c8f591dd0d12129c2ee845a9923323c648842ca3db110c31e84fa8e371e8c38d51eb8c6e18e422d4cf399e633c421651e9894e14728f3c8270819477629e91dd0d11479603c8520a3c7096c13d51e1885e11628efc2350509477623c851ca3b710c422f800ca3b31b3c34851d780d602c28eac7b510e5474e3d7889ca39b19ac3f188b510d5189631291cca34346840e651d1916a204a8e6c6432399473e1108641015e07aa8e6c5c30aa619ac2b9886b239722d442c48178c621b6416184d9102e215e4388856917f230445f51c9850600bc24b51c78bc61d826c5cd8b1b1210b28e2c69708b10cfe1bc833ea3871b0c37951c1877a46fe1bc8344a37b1ad43b151bb865a0f8411a91b9990a320c21651b7865a0f8411a82e09b3b36746cf842ca36b088c8ca8681085946ce35a8732a36307541a987e5113e206a8d7c6cb0d2146b63498690a3570f84196842ca3531a7c35284f88313088c0c451a78bba150c8d2c4430931468e3618690a3431fa420687b3105933d667a8cf7085936866d08da30859467e017800c86cf0d9c1338248a31310bc8c4519d8bc246528cdc36102b533ee67c8cfb085946662509135a26a0a428cbc2230bca06328cac22303191f163e288a9109546361ec918c8f8f225c3e3519388661b3425f518f8d96463a8c8c8c1103d463e1e182ac88cb10c4232518d8f3618d420681d5104e462e45a87e2a313161c2ae5187916a220a455c897115546163358861118221a28c1c42f08f611928c0c06d059602c28bfc6a30d2121d64538874a2fb201c3d288750dbd45ee1b5824aa2f31e8c60486fd180545de56e8b46a2eb1e8c5b48b650da62d22405c429083e008400d82ea8f4f1e9c405517385da0a4a8b8c02501dd452e034914a8f571eac408516f902210f48b6c7ab107545ae2529169a26a0a4a8b3c8a90f89459600e800ca2c7005488c484d912e21328b0c7ab0ff5453e3d1914ea2bf10cc00d84e508b54576119915ba286201a8acc5650881454e3d19152a2af05640065155810a328a8a9c2cd0dd9454623d86b6a29f138c375514d9c5215946f4514b803600328a4c1431a25451e340867b003a00842ce51458b0a1cca8a1c8a70fe51eee45387baa283007c2c38162a27f1e842c48732a27b01a4078513b8f420d8c39a5125909e129256ec7a3224a2b7289cc4c7094644de894843ca26b203c427c867109d44ce0349131805a0032897c4c7225b128c895c44122532124419c8a71065449e3d085b10e8144963d186d70db22d8a56ecadd0da62b6a891c36d0681448615e84cd223f071c047511d801e1a3c88dc06922330094006511780d2003288ac4c70881202e4058290a227225c40551118b6e1d02887c6d70db23082886c37d0e85) (q (ReplayFast.packedGroup 6 0x1fc26c88530f5a220c3868323128a49ee8a58122a4ef08d41b64b95a4be2e3439e80330d0a10ac214812524ee2512542c7a317322e7492f8b8d0da61cf401985b50d0a1a042158429092a2e549408a85024a328c4a2808324ee05545164a85a5022a1493d52818e7a00cc34087a317322e7492f8b8d0da616d4215842525112a163d18b99173a497c5c686d30b6a10ac0358069240235c466e8a8503e2350a93dc0170e7a00cc3408685092a2e54464800c972b1e8c5cc8b9d24be2e34369873d006616d4339842b0852109420f8417005a118410991b51a862e54542816d1391497e39e80330b6a23243d187a10d0a1a0433d842b0852109420f841724be2b1493d844323de13e4281849900de1ae434a859d002e00340168123236a251401a89c8a4f71e8c5cc925f158a1cf40198b9d0d02109494086d515d2491c4a2803524f54a065ce87a117362e4438f85b51c32388c93ac6952509497e92f85b524ea388c342867b1c321ab494284432502140a942c7a10e654a062da925f0e7a00cc34286810cf610ac212844323de13e40379281250a4a26688818f13924a1e0bb8d42a50b2324941c01700194a062da802f1b6d49d639e80330b6a1e845cd8b9d11921a14340867b085610a4212871d0e3e1c845c88b6b088647bc2ce815709f2140c00b806f001a00b40178123241602c292fc73d006616d43d08b9b0f462e645ce88c90d0a1a0433d84250daa49d45749247128a497c27c8503092a01bc03f80ad015e28b4940927d0e422dac8cf920aa5031e845cd88c90b8a2e54230800ca4fb2e741ec86350f462e6429c8323043a1e845cd8797085649f293fcb9d07b218d43d18b990a720c8c10e87a117361e5c215871f0b9649f63a8889b113a1eb43d787e30f9e21b40e981070cd606440fc80bd24022a1292fc7a317322e7436a8ae924ea1cf401987a117361e5c340867b0856109420f843708862e4438f85cb0c5a1d4444d87ad10b215dc099818f1392050492f52778f462e645ce86d30b6a232433d842b0852107c6518083010a28b457481eb245a0b9a937c1eb24db01e4006525581320032100cb9d0f2e19cc21584170c6a0f6433581d3081a08040c8820f15091cf62da87a117361e8c5cc8b9d0d0a1a0433d842b084a49dc36a86d315d22e3493a873d24de140c03f80a7015e2514516821d064618d41ec92690f9a1eb43f181d303aa04cc92a926ca4eb1e845cd8681084a0e3c93a927ba32a272293cc09b00191cf63d08b9b17222e7438f873d18d231b4939c6950e651cf63d08b9b1722172c5ce871f0f2e1d4445087b1100222743d787cf0f462e6493b86d3171a1b5457485b50d0a19ec214841f24e649a428182eb088a123c1138e1d04c61cf411a8ac4a4d301fc0538945043a49a293bc5b518d638642438df4a4eb0e341c78ac500b62722939c32106462b1402c8944a4e31a042129194a4df16d43d18b99173a110c5c686d318d6123c70c526d832216d43d08b9b0f462e645ce87970d0a1a0433d842b083e04cc2ce81e90e3a28b43a8925d038e227436a86d30f5e2ba45c687cf0a06029c4a2926b864649a629c810a8b6b1e842da86930e86387a933c3230e1949962f98dfd8bea37f2931c3230a721c32930c3d30f1d497e51680af03d949761ec863524b71d443c792599136495e45a88b2a4ab174c929c18b139149460a8818ea48f1a142158429014e049291fc71f0b9618b43a891cb8aea472c44d5239a47211023f9c7a10f461ae23d2c7a50fe608ca21dc43b247320ec8b6d1610465448e3fc87fb90ce20e2116cd951bc608b43fd916d088116d646485b50d212e3e44f88b6970f08d413e481588861cca2dad23f102a2e1c34587a10d8e1b0c89187330e3a1d0c36286d10f461a0433d92390d721adc5c7859509ea1bd42da8b8c971f01fc38e88c9083e105c2c28345079201ac5c78049248b014c0064b8f83221e845cd8b9d0f2e1a14340842b084a063c24a89c904360e3c2e98751113622743d687af0fc622cc4428b8f036228b45cbc63507b2074a5c7c7a317322e744648797172e157c314845d0f1e2e3c203852b0e1948e6212868b0f42448c39986850d0210ac2149239248a161488e818f050a12646349247139149166ff8e210cf619cc30c8e0d0bde2e5a91fc68b0f421b1c3618b87102a448c39986c50f461a1433d86730852107c170923f0dea13ec2c28619172e3884920cdff0bde383240ac7a10e862e6c5ce9241102a1c7438f92451722387c925c6c50d161e8c3d086850d721adc11a91ed0de920569258b87244e2052925cb87244e48d2920cb870d161e845cd8b9d16d61cd4390924524692e1e34586d10f422e6c5ce879702662e1c113801d24822dac125872107a60e243718353171a206c31887af116e1e3a920c361170d48ae34587a106d61cd25c3c1330da21e845cd8b9d0f2e48ac5c38b6b0e420f4c1c492410dc62e34318878f116e1ebc40d8350a4831e845cd8b9d24562e1c5b587210d161cd400b86c724823872915c6c50d8e1a2c3d187a10d0a19ec214841f05c21bd427d922b24931644399522b8d8e492c9154b878d861b143638681084a107c20b8017170e0d1491c83c9223a075c8ca815c970f005c36186c50d8e2e7433d8673083e105c0a88157139228b492483c90c3e2e1c5cb924f833a) (ReplayFast.packedGroup 6 0x1c74100816b045a11bc0b788c902660e040ba86810ce610ac20b820f0d820d043989227068a06dc4e489450abe16f46378673082e10ac109802d0f461e8421484250d6e11a407580dd04b609f403249c98f421d0a4a2c7a10f2e1a0433d86730b2a16e421b8c1d119b1d4423a88a1107b222442146c1a4ea1e84399869b1c31036e100816b045a05bc09986730856105c06d86c1107a084a360c46f02661e8c3d08425083e2af455d8aa90e3e050c7118c6d1c3a29f434986c104f20db241ec4170ce610ac1078071040204cc0b788c9084a107c1a0836d107a0034012802d18bd23263408673086210d42db88cc907b006411f8013247631aa116c7a30ce610ac20b85350a6e14a455c897b180a037410940db8d0219ec2ce842f0b2e0e043d186850ce610ac2148417045a036c1098ab9063a0c841918a6d14be246409181210126003c020800c81b71a0433d859d085e1e8c342842b0852036c55c8317064629dc48c80d701a200348a580150249036e340867b0b3a10dc3d187a108ea210c3d888a10e7a30ac18b832316ce036c4be473d8f2e1d3a116c4370ce610ac20b873d045a084a39ec7a30f2e2ae423a870d1082227c442422d817a154421b838104361e8c3d087970ce610ac20b820f032211d441e884110861edc3d787b110c21f3c44288a102121c344bd8c2d1856306c11680dd0ea2155c3c18785180a308c32285f88b6b008400a828487db10a4212827d0506004c88c422d817a0e0410d87a30f2e1f3c4148109081a25ec1f680db16c908063d187a10f2e1a0433d8b9d17322e6c39e8b890a6a173c542822d1722272410d838f11922ba418e86d50e1a22143d787db108208040c1924708e90806100807f1722272439e8b890d0a10ac2148033006e04944a242018f462e6439e8b890a6a1e845cd8b9d11922ba436a8797063a1c3444387b110de20ac44287af0fb6220c3d688130fc608b42da8e230e422dac1eb8b9113920e3c10d8a850b9e109420f82c3044e0db4099815702fe080451648c9972227241168a850f462e643d08b9b0e7a2e242da8b9d11921a142158429084a107c91a872116d647dc5c686d31c3249a41b682e305d605640ab806d165a003405980330076048c562802b241549a63d187a1048208d43604b2d8b6a1e8c5cc8b9d0da631ac3d08b9b0e7a2e2470c8631172227241c7822d150a173c29a87970852105c03f92690e1a0c5c1908323165a2b144a28275021a0c32934c21b0d0219ec44188850f5a1ebc42987db09b2060c923c437026616728fbc7a117362e444e4838f04361cf45c485cf0f462e6429a91f7248e01fc05780a7145a251419192690f9a1f3c3e887ad0f5e1ec43f187db105621bc1008180a48f47dc3d08b9b173a48d43908b6b172227241c787a317321cf45c485cf0a6a16d4342867b0852107c28182eb086e089c11a8475158a211c19082630f6a201291ac7a117362e444e4838f045a1e8c5cc873d1712173c29a85b5173a1e5c342867b1c461d4436988a1171a1ec442191f708ea48d421b8502a3ef2e444e4873d171200cc01b924712892e4654287a117361cf45c485cf0b6a2e743cb8429083e49f493f9233026605440a58b6b145a0f4c1c487511722226c17587ad044e47da93fca850f422e6c5ce8721246e2daa93ec22d150a1e8c5cc87a1173616d45ce86810cf610ac212841f15d21b5470c8e230e422dac0a8859d06da063c34b801524a709e4123422d845a1a543d087a30e7a1ada91bc151246548d603f87a317321e845cd873d1712173c29a8797071e1d4444e87af1722086c3e78a2d01462514191810a972301fc3d18b990f422e6c39e8b890b9e2e743cb925d24fa1b4c4a280a7171908b638e8a850ac21e8c5cc87a117361cf45c485cf0b6a2e74342867b1c321b543698ae9171a2e44281807f014e02bc4a28a2d24fa0e341c48ac516d608d41164b918f462e645ce85b50f422e6c39e8b891c321b4c5c686d515d21c7454285cf0d0210ac2128591172201fc05380af128a28b493e838f24a52e463d18b991a1a2e742da8e190daa2ba4340867b085610a4212841f05d607b45169253044e1e8c5cc87a117361cf45c485cf0f2e0e3c09f875116d6228411a87b1158a2004190803b04c52a163d18b990f422e6c39e85b5173a23245c8871f150a48dc00d801f101648d4574927524e71b5470c523788b247143508e1c950b2e743d08b9b17221c7c3d18b990e7a2e242da88c90d0a1a0433d8425150a2e3427c850300de01fc91b92751c461b5457480a7015a02bc4a28a2d24fe0e341c78ac51392003492fc045232948de33d86850b6a2e743d18b990e7a2e245428b8d0a0601fc27c806f0f422e6c4648429084a386436a8ae9014e02b40578945145a49fc1c6838f07122b144e48b6b046a0a14022800c950b1b4c21c8de48e7b16d43d08b9b0f462e645ce86850d021cf4019925f171a1b4c5428b910e3e388c5ca927309312e563d086a10e652a163d18b9924be2e342988b9d0da618c42da87a117361e5c33d842b083e2a1421b8b95246e2514191870d11061eb442984d900fe020c51681ed02ae16445b587211c4548de3d18b990e7a00cc342842b0852048c06b80d9246d2e56342873d00662a1422584370f462e6492f8b8d0a622e74369863111921e5c2158429172a))) (q (ReplayFast.packedGroup 6 0x1c8492551b185ea006417887a117ea2fdc3d18bf10d0210ac21291b10e421c7c5ba8be1046a2c0c36a8c6b241a055c93e520d8d0a10ac21480bb017201a409151b185ea006403f82270f422fd45fb86850d0210ac2148425241a259c091806924fe28fc05c863507b208d45ba8389236204cc09f9250a36308648d8527f88560bd400c82f117ee1e8c5f88681084a028c58186d51c4631ac351824b06d649f60c78d11250e278a906c2f500320bc45fb87a317e219ec215841f01f2483411a8b03017602d436a806b1c460dac0f4520d8f462fc429c8323043a0bd403f82270f422fd45fb87970d0210ac2128b7507a60e2492589e3031e04cc1a9881910361eb43d787cd104e1f94083840d24fa483451f527d817a1e8421581d70296480439b8a9d03ee35d2925c7a117ea0e245fb83d3044e174c925834f8f5a20641a7524b8f422fd41c4879723ef226c3a851c98d0a1a042148425009247225ebc02f05052006342842b0852016409242f585e21e845fa8bf70f462fc433d842b083e47dc5ba82f5100208d49258b03147e1b540f68e2302ae1c7c5f0480197ae1a643f942f597ae491c8fb8b75044e1e845fa87a30cf610ac20f871d06d607b451f924b15921afc1c68bf7083e19ec21581ed147e0f6431a82190d021094400896705ea00cc01a9251831e278a17ac7a317e214e41908bf70f2e10a420b82630ffa1ffc3d687af11661f3c414878f0212103405e82f5061a45d2400c7a317e20c843d08bf50f2e1a142158429024a00cc02b826313c620042e987b111421d42925d1f716ea2f5c1788bf70f462fc4342842b085208d411d8279160604944648966a48f1a643d187a104d61ae28fbc7a1068e2f5c34c873517ee1e845fa872117ae1a643d187a10d7209ac6dc4bd7883e0bc421487a317e22fdc70c86d516060b9c9138e1d0f022ba67108a858d96297e1e1877685e31e8c214841f0de22ba4178869b24221e0e91382e085e3297c1a38ae90f461bc415787a117ea2fdc214841f150a1c7c17882e124221a4c34e8d952472378a178c7a117ea2fdc38f8be114be2ba43d186f10da22fc43cb8429082e089c11a82cd04822b24375838d06421b0c9258dcd187e38843c191f70066098c3ff87af10522214206870d05e214ac29c8b4917ae259c06f830aa3ef2ba452f87a30de20904375924b046a2b243428681085610a4212812518d2259c01a925113c52a1652f8ae90f461bc43d091f7046a090435c8e1c94bf2ba452f87a30de2232c3d08bf517ee1a14215842916ea2e343908ca723ee0b3434f86eb04921b0c3628e2b150a36e4134812518da259c07d8ce1247701c491ac02b001947de3d186f10852107c17092110d2638725f5c43d1737448c1174b8d8f421a6c39a4ae98f461bc457482d117e21a143398429082e2e3434d86eb0d8a4474185852116921bfc5eb4b8d80fe1e8c37882dd15d200cc5cc8b8d1c392e663d08bf517ee109420f871d0e421c7c5ba8be106da04cc0ab8151147e278c10c863507b207542e9838f03062cb63f188b50fb12ba63d08bf517ee2cb43908ae916e92cb63d186f105a20b743d08429084a2e341428ac91c3a1a6c37586c30d8a1cd47108b2d00d62a125c6c7a30de20b4403f86d117e21e5c34286730852105c34986eb0d861b145c68a3f0146259c10e83230a721c3444587b30fa6041c05e830b0a422e465a480c317ad2e365fb87970cf619cc20f8417043218d41ec878f11761ecc3f481d303220f2430f8ba7033a2faa596c7a30de21b443d08bf517ee2fc43cb838d06422cb40518a3f0c6a0f6492e878f0cd22e2645c870d16d71ec44434b2d8f422fd43d18bf106420e3452f86d10f2e1a04215842512ce02cc29c870d110a1ebc44e87510b96174c5f089e302ae063a574c7a30de20b7403f8a5f0da2232c3d08bf517ee2fc43cb8685085610a4212841f0e3a1c7c1b68be10266055c0a88a3f13c6086431a83d903aa174c1c787e30f5a1f64441818315d22b2419080350e1a259c295809302462f5c06c800c95d32fdc3d08bf50e3e2f8421287a30de20b7420f871d06da055c51f83d90da218d43cb8219026601fc0ea87e90f6622ec3c682d114be232c342842b08520a1490586930dd61b14542806b001a02cc562c02b02452a163b28bf70cf619cc20f84170792187c53ecba70ed62faa52fc7a30de21b443d08bf517ee1e5c340842b084a107c52f80a9002e28fc007818f14fa278c5ba85d3071e497438e86f580320db2378c6f50d161bc253ec7a117ea0e245fb87210da21e5c340842b084a297c0548017147e063c92e85d313c5297e36887a117ea2fdc3cb86810cf610ac212841f14be004c11f801d16ea063c0f687210712278c51f85d324b9297e36887a117ea2fdc214841f05c24844349869b14be2dd43908e1c94bf1e845fa8bf70f2e109420f836d029a05640a989e317c228fc2e9838f0e3e4972516c429083e28b411f800f05d528b6342842b0852107c0068945046a0184049812100e60b9a4a2c429083e0bac03682e29193071415786d5010202ec65146c18f461e8435c805b0d6d05d63d187a11c3a366413c86be81b708040b5822d02660e043d187a10f2e19ec215841f01b61c740ba8abd15722aec92e8751140a22740f687af110a1c3418e832314da028c48c417581b6) (q (ReplayFast.packedGroup 6 0x28fc05189670a720c8c10e8be503ae04cc03f87a117ea1e5c339842b082e492c5f085cb0e3e31043a88d7516ea227445181490f5e1ecc4f187cf0fbe05fc08381f1041e2a7251fc7a905ea0bc43d18bf117ee1e1436a8b03128a232c5f2800d02660eac03f834f0f422fd43cb8685085610a451f80b3043218d41ec81d50fc62b143d68ac90d7e209c19080430246035c06a8b49153a0fc41c6840c97cb2f9417a8bf70f422fd4340867b084a107c1b692330b2e2dd44f18be122931c848a44be585ea0bc43d18bf117ee1e1436a8b03083e10a417187a9069e232c3d08bf50f2e19ec215842517ca1a5c22d858724660db44f18b750686174c1c783c1188207a409f8a3e97cb1ea417a82f10f462fc45fb87850daa2c0c4a288cb001a0eac1a787a117ea1a14340867b085610a492f8ac90d7e0e345f28be10b3a492c0598043024600b424a524b82661e845fa8bf70f2e492a92fc7a905ea0bc43d18bf117ee1e1436a8b03128a232c00683ab0f422fd43cb86810cf62e9c5f28be10b3a04cc56280b32497052c0ab89e316ea174c6204ac58d0a10ac214842500822b1413d4c418e420f4c1a88c318ea2206445a889a97cb0bd45fb85510f422fd43cb8425083e48fc099923306da278c0a18b74974f1e845fa8681084a0e3c92f89e29733123c22b48c98882220689182308f0b0bc41a7878505ea0eac03f80331732388c34a8db7103f1e8c3d082750d711e1640f83ab0f52232c88b8784903f207c440802b0f0922061788db68f0b1e8c5f88685085210ac091896706461e5c29c870d110e1ec4437882b110a1ebc44e82f119ba31043d08bf517ee19cc212841f082e350c8da821313c62a742e9838f03fe07f43a8866b0f0a103240fc007075601fc1a782f505e21e8434086730856105c0198029004a2e646a18cdd0426388c54e869503e21cd43998d7106ca48cc4f1816b02da08045f2833b0b6e155c0e143ab8f520bd417888cb17ee1e8c5f887970cf619cc2158429083e105c1758b03063a1b541eb923d18820a1c6188967119214e451f870d03d62204445819100ee00343db87b3103e1f4c9258033004a04246a1821307822a745d381fd0755492e3d482f505e21e8c5f88bf7083e10a41758b030daa48f433d842b1862259c4648a3f03d601dc465800d194631ac07d8cdd005636da618c2f505e21e8c5f88bf7083e10a41758b030daa48f43d488cb0d0a10ac5e1c1250242229603991188f530d3c17a82f117ee1e8c5f887a10cf610ac214841f0f5222941758b030daa328c635801103da28fc04089670096013435f48a58f520bd417887a117ea2fdc3d18bf10f2e1a04215842500fe003c00b8b9918d630c40c786d513c62c0c2e9838f013e1d444b388a5064614e408588398f6a1f523d4c2f505e21e845fa8bf70f462fc43cb86810856109420f803324e6005c0c789e30ba60e3c3d48967013e02745818a3f0daa344492e813f0e3a0db45ba47a98f422fd4215842500661a049398017031e278c1c785d30436006c03f834f24962b241788bf70f462fc41918539006e2f0c35687a9160602a451f83d910722dd4409927d8e4204fc6894839883e0bc421482f505c6232c3d08bf50f2e10941b6871d0ea21a4444e8299053a1ebc5a48ba710520f9c20647a98f2e1b54161870d1bca221421e87af107222743d487510ff21c8411852738066109421482f524962b2413d800300020bc45fb87a317e21a1433d842b083e0bac0928b0312ce1b5491e8ca3010203ec51f8cdd03d60bfc15381a901d9492e01982f505e22fdc3d18bf10d0a1a042158429084a107c92582eb024a2c0c4b386d5006a365c65189e3045202040c78b7502a628fa925c7a117ea0e3412e8033069e0bd45fb87a317e21e5c340842b084a107c00b818f13c61ae42e980350d2a259c1b6809f013a2dd45818a3f0e421b5492e434f85ea0bc4214841f069e0bac9258ac924e6486c007809f178631a401c8966a4e749f468682f505e20d3c4a288cb001a48cc4f18d3f24e605dc0128c68a4e72fdc20f82f108520bd41a782e324fa1e845fa924b15922514465800d24e635b41e08ba7079e48cc4f185d31a1a0e3414382eb00fe1e5c339842b082e34fc1098177153a2e641f487510756464444c527d85ea0bc41a78945083e10a417588cb002e003493e9273832249cc6da527d85ea0bc41a789451196107c21482eb002e003417186730856105c6b681d7078202cc0dd80d5042549ce6b686730856105c0158d3f041e33640f88a9ca4a300d4634524b85ea0bc41a78945083e10a417588cb084a0a1413e80272363003c006518783e233621a7c2f117ee1e8c5f8927316050bd61788bf70f462fc417a8019069e461c58182470daa1a6470c518785ea0b2c00c88cb230e37348d88b490852105c183830b0056445a8d8c34f05da0bcc66c8db50056095a8c3c7a1230e09043d1834f0d71461e3d08bf5069e0bd400c8bf716ea092439086a30d3238721a7c2f500fe089c3d08bf517ee1e8c5f8879723622f0c2e7853505862c0c11a8b750e420f4c1c48751069e226a409c7a10e690b0e18e86d507ae0b0c3869187102546c617a807f044e2fdc3d18bf1236200cc02c8967043a0c8c29c810b0f9a1eb4409924b16ea08d458186d507ae0b0a925d1b100b6278c3d08bf517ee) (ReplayFast.packedGroup 6 0x32ec6038121018225f2958c7a10f4630ac03f809b012a0754591897d0fce0c7429c810b255f1ec43e852ad8f421e8c61587970d0a1a0433d8673092a2f3c2e48535255213ec03f8069240a14743288c06a55301e45c78d60a53310a4212841f082e46d43d092ab1576001c52b86850ce600949548c070a3a129c27581bd25314aae34086730856109420b9195004a084a94cc6850cf613ec24d87a125322aec9558c07094e30940cb86491aba07442b287eb0bee1ed443252ab8852109420f8417236a4aa63d087a3007e0094023804512fa1afc953c0c119b14a66339842b082e083a621c7a10ac237dc60ec69b0e652e3e0c887a1085612bc03a8c252402065c55d45c38f4249fc0a48b830e4a37da2a9c7a10432086c52b89f124fe05246218725170506d634785610f421a142158429085e007c34e84f508b24a640da821b043a27c44be8057024906d63d09299003e10bc2b0869d08b21a3c27a84e30c5a04cc34286810ce610ac212841f0aa6198c2e185cd183a27c45c781910b6e465402380570aba00344be81b5241e06e40388abb14ae2efc28e83e907b2074460387e101821edc952c7ed040d2e3e94c87a10aa6170c60e842f0ac21a7434784e30cf619cc5c792a3a346187a5c7c6810ce615742db462591821fb22a9c7a125321e8c615868f09c6007c21b842f0c5a04cc3cb86850ce618942a98b8f254619aa5c7c1330d1e10bc21b801f09c64a6431285610d3a11645c787a10d0a19cc9528c25036a2aec328851b180d06d63408425036a06ac006815d008e4652952c7a10d0a19cc3228649180e2aec28e80e701c200325c7c62d02661e843cb867b0ce64a94612861b0c3e15443b285730f1a2e3c42d52a58f4219cc21584170c92083c55d52a38a5614e49508c0712fa1474069800c8aa718b409987a10f2e1a0433d867310d61eb442c88b30ae61e342a887650c3230942a985b7183918963d0862d0f2e1a04339841f07b20f3c1eb8a57177e2c8c8e781b1035247fc6128abb0c924a84335862510d630743d688590ae615442db52a18f421e8c61586850ce614ac29c8c0712fa036428e52998ac21a743d0871f0e6637da347c5610d1e10bc94f468f97e20bd4347869325321c7c6fb46c180f60032347cbf10f461bc417a85610f421bac908868f1bee1c7c3928b830d824a6694c8dda8d831e8c3d086850d021ae435b91b7092a003c360804902ba025c006529f8d3a4a6a94ec7af113a1d3a94dc01f08b547f600f91fca5331e843428681086e10e42498bcea52f060c59681d497e32fc4346928c97e3278c5f8801116060bd49138365251a2e349398695069e386294ac06b24014a4e939834ea523024c0064bf197e22fd46f951118d461cd25fac69515392fc63d091110d2a1cd417a8b0322221a543d187a10d721adc237912308622fd46f2834f06d64a3c00b9272869f1e8c1a78bf118592fd6214825d0d2a2c0c17a87a10d0a10ac39a873317ea0d1c1b5856102b200344a2920d024a4a3c6cb8ca30456021c0428908a51f10a420f82eb069e2e9a946c7a106ca1cd2945c3470e694a2600b928780de0032891c365171908ae1159123087d48ae092897aa2232c0c17a86850d021264888927124554a063d18c2d069e49ce4a2800ca4971a8c124522b886219ec2158429084a107c915828506d60074351824b001a056c04b82e700ee07aa915c6850d0212643d48e190da62f444f987858f0a2b42888c4310f461a143398429083e1bc434d8b8d0dd64844362836b05c211a400b91170a412c0e581928724fe49cc4f1911124960bd4214842524564a041b58284a50f1a6c5fa522b8012278c8889273160649fc92582f5085210945c69281050a48ac8bf52859bd2131c70452818d0a1a0424c87a90da6386293fc7a10296052439b5275807231a2939cb491605492e3428681085610a4212924b005a048c8ca897f13e62d2492fc6850d0212645e8803718d1492e5a48df2a223009c01487a10d0219cc212841706ca0d0439b837f0b1244425fac7a10e6a055c3994bf18dae2c925f2c7a3185a1a14215842902462f8606b80d916d21bfc6044ba78f4630b4342842b0852107c09282eb12fe2c9404286d719452c0e0008b0306ca058a5c8c7a30852107c378869b24220b82581c0010f421a043398425082e16241b2815b147e49c401485b70e822b3e1bf8340869f1e8c1a74a3f8852109420f8417004e46d24b3c7a10d021a1424a8bcf13e22b3c01d8c5e91970e3c92e47a98f461e8435f89ed159a2f343c2c03b18d10d3e36986d9163d0bd63d187a117e22fdc46582f105ea0d3c3d483ab0f0a1b545818945147e1a544b3800d0d722b140598b498d2a1e8493a81570e692a763d187a10d0a1a0424a86b693c716445ca4967953a28fc38e83ab00fe0bd43d08bf50f462fc43cb86850ce610a42128b492466278c10d85d30ea222743d787cf174e2b144b383230a72042c0838033017a09ec017824f0a462e425d3c34f147e2dd634a87f296930bd417887a317e22fdc3c286d5160625143d488cb00192b260b58d4a953b0bd417887a317e22fdc3c286d5160625143d488cb0f422fd41c68ac9174e003251fc2f505e21e8c5f88bf70f0a1b5458189450f52232c3d08bf5001a28fc1c68ba7159128fe3d18bf117ee1e1436a8b030756)))) (q (q (ReplayFast.packedGroup 6 0x30ac11489ed071e174c10d807f185a1e5c36882f1036a00cc8c68c1298871a1433d8bf1227e1a6c35084f8960704cc3d087a3185608a44f6838f0ba6086c03f8c2d0f2e19ec3398d3702fe47343ec871d0f5a1f8c45989f10f1629543b281d70c3e347c2fa8c22948f1e8c33984170856084c55c81330f4230ac11489ed071e174c10d8c2d0f2e2c0c2728c43183605b465b817f239a1f643ed871d0f5a1ebc523882914aa075c05780a51a3e2c7c4bd81f706361032621c7a30ce6105c2158213157204cc3d08c2b045227b41c785d30f2e1a0493085b70aa2310c38e85890e9a472c6094c438ce61e8c11489ed082e10ac1098ab924c22c0c27580070d0a310c9019266a31b060c45c87d90e424632933c7a3185a233c2148417180a12fc8c986c906162d940628ce119ba1e0467352618f461a14215842908c600a42308c0502462f344bd80370182312a581c7a30ce6105c21582131572001c11489ed119e1e842148425160647340b68c1b24c212e425d8c430d1600a401784610f521adc14152618d0a48d633984630a45473609987a10f4630ac11489ed071e174c10d807f185a351c0bf871f0e421f64609918d97021eb46f7c1570fc627c452a4c438f4619cc20b842b04262ae461687a118561a042db85570c26304c38f8d7519c207c46a34c3d8f4619cc20b842b04262ae461687a118561a1434086490ca2193c6118c051836118c2db851d0aae184c2538c1316061c7c6ba81f919c1309634c86b6982b1e8c34284290856048c4bd86810ce614b429b8533180a2f3417a851d09ca1252413c7a3185a1e84615871f0e42304c0a88b808ffb1a042158425002e003c0c742298852109420f8417236a003c03f87a3185a233c3d08c2b0d0210ac212818b026608a40068045008e4aac01f8025159a1afc55c897b071a30fc69f8cd9063e07f40f8918d1ada075c52a43198c3a1d943c5422988561094340818b02661e8c61687a1185619cc20b806904262ae41148a55029649fc04c809718260bd43788b1f0e3e097e36c8e228453085c019807f0f4630b43d08c2b0f2e18d41ec89f10fc61eb43fe8827184a2c7c60a8acd071a0c6420683ef07d208045de833b04be08a45c04c158f46016c02a8bcd12f60c6c60a4c258f4630b431a821700fe27c43f187ad107e1f3401987a11856024c04d897b05ea14cc085831f159a016c5e68c1d8b9e11ca60ac7a30a6e08643e68681084a042c0198037171f46544f64b7f8432065c3248b7da39a074a5bbc7a30d0a19ec2158429083e13ec257807500f212ac611812103d64804602897b14aa2ae406081971975291e3cb86850cf61f8c45989f10f1e01fc4f2c6d10a0522e61c7874d0306228c39ec8710fbd154e18b870c85e31e8c3d086850d020bc424a85531be5102e03a923485e337cc34e87a30f421adc34e81b50f461e8434286810cf619cc1788c1523de161c17a86eb0d861b1428d8619180e309424e8dee85e306d43d187970d0a1a042158429084a102c45c82f109ea47bc0928c1312e214e4191870d110a1ebc44e8a470e7a0e3c4f24a478d0210942e989e5a32a279245cc69d086e10bc89187a30f421a1433d8673085610a426086f123fa1bac90885870d861b1428d86b90c322f3c5bb87ad110630f445c8125236e291c3908df6948f1e8c3cb894124ce2e0245cc63102661e5c340867300fe136442a87b10fce22e459189f10b6e2df40ab8a4693e30f640ea440b836a1a7400f8437085e1e8c3d086850d0219ec339842b08522e3c8f7858705ea1bc437592110c621b0c362851b0d7218645e78b770f5a21ac441840b024a024c16e8ac50019102e2e287a30f2e27c4325866b043a102c386897a93e32ffc4b7821d13e12dde5e786310f2e214c4598b2316fe136426a807f093a46dc5bb4bcf8f4614c42938c0496ff1e8c6118b7f0a6246dc03f84d8971f167c21781330f461e5c342867b0ce610ac2148c13253e138c27a812512e2087429c83230e1a220c44387ad0f621f8c43789f1181e156c30c861b0d861ddc0c881b1148618d41ec81d096471c849304abb87121d424f8c629240d06d60da871f1885259e1b0816091a31e8460e468f885210948ef45c38f461e842a9c6930d6d06d60da868f0c5a15843d187a10d0a1a0461588d10aa6170c4f885cd171e0004003815d02c22f3c956807f09d602bc05281d7164625f418e8abb004a00ac950849512ce0fb434586b695771e843cb86850ce610ac900851d1576301c32880c10cd6041c957886ea55b2f3c00387a111a21e5c342867b085610a420f84fb03d61b140c892a1255a048425f8c0712fa06ac0d88abb177e194406083e90cd6081c3128868a55b1a1490152a1800e1e8446887a3084a0094015896707da482c34986ec979f1e843d18c2b0d0a10ac214852b0a724a84603897d09d603640904b8f8d1e2f3c0088b8f0f4223442b086850cf613ec937c67b0856107c937815ca55319ac94cc7db113e21b25e7c7a113e21a14340842b085212545e78b8f024a25f492ac03718bd2e3e3d088d10d1e005c92a8b838ac205722e1c5530f4223440da868f0c5a04cc342867b0856170c52b83d918861c945c1814d253200345c78abb255213ec04d809523ae01a49004b8f8f421a1433d842b08524ab401992b109f601e45c784ab00ea) (q (ReplayFast.packedGroup 6 0x136436882e2a3fb0824923831100921e843d18c2b045227b41c785d3185a233c3cb86850cf610ac20f800d00d601bc0f48a5524ba1b4494084f905e9226610d9296903b1e8c61686350c5a29540ab8c1287e31e848a24371913e1f6a188c7a10f4630ac11489ed0032005c00d83f10e3a0e3c2e987970852003c2129203050a1d4444e87af105222643db881d0d2a204c5cb8ab9062208040b583ef06e10fc63d18c2d0f4230ac340867b084a107c1f84b9780921e8c4678407001a005c20380490f46233c006801b003208a44f68c2d0f4230ac340867b084a107c1f891fd0e3a1e843d18c2b045227b41c785d30f2e19cc215841724061d4444d889d0f5a1ebc3f1882906220d1410787a3045227b410d807f185a06440d48b9714a90c4610487a10f4630ac11489ed071e086c6168797067609345de8b65079e0f9c2068315062225ec04f8b1ea407003c11487a30f421ea490d86950d7147f69138407009208a43d188cf0f4210a421287350d2a0034007921b050a1ea28e7ca550c6a04fc4f88b2d02fd4736414840c880f10ac0349294841301243d188cf080e00343d1842b0852105c036806900d60824182920116ca2ae405f897b012a024c17a86f122930d3c6db44078f4608a44f68c2d0f4230ac340867b0852109420f8019002e003c00d827b0f52486c35c869507e316741b68c1322922e02104c069198504165de80d78ed6308a051c6970d6d01260248105005a34cc3d18049045227b408280d515720364602865101ae2d941f880bd01461e84615838f0ba6086c03f8c2d0f2e19ec215841f02d608043a7889911361edc3d687ed0fc6081c0c881e914aa18d40ca89f1177a04fc0dac33b170104163d087a30d0a10ac2148123004e010c02086bf1b6901260248027005236a2024c1b50f4625ec11489ed227e012492a8bcc81d3309413d4049836a01243d1897b01461e84615822913da0e3c2e9821b185a1e5c33d842b084a107c8e680bd005603a4602852d04122d940728ab90ca20414201831b163e482c5c08721027e1d4452a889903d21edc0c892a4820b1e843d18c2b045227b41c785d3043601fc3cb810484131e843d18c2b045227b41c785d3043601fc3cb8315020b101c08340e9a39a00ac05e81b50f4608a44f6897b227e01243d08c2b071e174c10d807f185a1e5c34080e701d22ae45b283f1062a473c08381050cca14cc0bb82f5041247bc3f68c130f6e1c7c44c8750a39f1e843d18c2b071e174c10d8c2d0f2e10943e787d10f5e1ec444e882b0ea2103439083d71702482c58f51cd8f4608a44f6897b036a44fc3429203036a1e8c4bd8c0523962d940618ccea39710a420b918d849e0c3289fc00700021e8c3d08673085610a42128417005a00bc109828304f62ae434c92610d6e306c8ed816d180a030465b41b58f4625ec0038001045227b410d807f159a00d418f81b50f5244fc3d787cf0216041429680bd180a476c60a513f863e00d43d087a318560e3c3ff82609863001c00087a30ce610ac20b91db005a3014625821301822ae20dac7a312f62b3418f822913da00d43d08c2b071e174c10d807f0f2e009401481b50216101e94e87ce836b1e8c34286730a5a148c60240498f4625ec3d08c2b045227b41c785d304361e5c0da84070a6614b429b82f5180a2f340248acd006a2d22024c0010f46001c8ed80a3185a1e846158681009247248f786ad18261c7c3998d12836b028c3d087a3185608a44f6838f0ba6086c3cb831b163e06d45a4c1830fbe1ecc451874e880f1e8c4bd80a3000e00043d08c2b045227b41c785d300fe30b4340867b0852109469b8033006e00d45e68acd080e09ec0da80b516921c7438f8c13088616725a4d2271a2506d6019842508521e8c01a8acd080e09ec11387a118560e3c2e98c2d0f2e06d49058b810e4230c41a944078f4619cc21584170056093c659821316ca02fc55c41b58f4630b433d842b084a107c1ec83d3079e29545c08bbd03d2482c0d4802b049e2ae465980bf16c9028e3d087a3185608a44f6838f0ba601fc61688cf084a107c09981b5080e0f641e983d714aa2e0458f81d702ae473c05182f512f614cc69b8033006e00d45e68acd2392482c8fe86ad005e2a720dac1330f421e8c615822913da0e3c2e9807f185a1e5c21581b50cce18d4316863114aa304c17a81d702ae02bc0528b81163e25ec390831b1606480455c8b490ea134de10d818302161f6c44f87ce9693086c44e88a30f5e1ecc3e788290fbe041c20681fd02fd2c0e3d18c2d0f4230ac0ab8b810e4227b4340802d004a00ac8f78b03179a2d2401b8c6c836b1e843d18c2b045227b41c785d30f2e06d4016874f02661e843d18c2b045227b41c785d3043601fc61687970d0219cc21584171136228c3d687b30fc61f7c4f8817f14aa075c1078ab902da306c2db8551247e310461ecc1302ae2e02581c6850d0210a42128283092e1ea2523c7a30d0219cc21284170b7a0dfc60d816f040106d609987a10f4630ac11489ed0ba6086c03f87970d0a1a0433d86730856105c1098ab9187a291c581816d1836498428e85b7180a310c0da8d370aae161c61184f905ea12745e78e0319a648141a780c114aa028c4bd4d37800208a43d18c2d0f4230ac609815d0e3e075c6ba81f119c106d609987a10f46) (ReplayFast.packedGroup 6 0x1e8c61687a118560f6404887ad116618d43cb8def0da21e3c38f8c130e3a2c8c5c083ed0d0219ec22183610b3937be1f680910f5a21643d18c2d0c6a01243d08c2b0d0a1a0433d842b084a37bc28184370886304c38f85cb0aee46960998141031627b26f7c22907da0bd4009804918fa10e602487a3119e1a142158429083e020c043897b163e048402182e700e600321f6c229002602443d688b30f4630b41ec86350092233c3d08c2b0f2e1a1433d8bcd07da304c38f878f0da2448c28182f508720d3c6f38737046a37ba891c6a508b1443636886850cf610a420f807700f20b9c677c4ff069e0bd21f6c7a319de04cc6f783ed170204fc91989ec9bdf1e8c3d086bf1a7d0fb667781330452004c04887ad11661e8c61683d90c6a01244678797047a08d41348279163e37bc01283ed0e3a1e3c1a783ab020a00321f6c7a3119e1a0433d859d08ae04141f64def8f460124342842b085204844bd8081191104163d18c2d07b218d402487970d0a19ec339841f082e01cc038807509fe1b44376878d0d86187c1e4810499df089c04887ad10321e8c61683d90f4230ac1a98b8106c233aa60ac0750019205e3d180f90102205c58f43538e420e241a94817802608d491b8066845302443d687e30f4630b431a821900921e846158685085610a4092897b16fe304c60a871d0e422e0440b89f101022c7c11a8229179a1ea40a88b96845301243d18685085210ac092897b185a18d410c80910f5a1f8c60a871d0f4230ac3908b81102e27c404183ab16fe304c34082292349205e3d18b7f18261a14214842b009204944bd88530fc630b431a86810cf610940998817031e16744f6843708860bd4041853319de136260ac7a301221eb45bf8c130d0a10a42158049024a25ec45987e3185a0f6431a87970d0210943c5878f0da23054099818f13da04fc5c088170452126422182f5010633be1a78c47046a00d456648178f4610ac21286810266063c4f6813f17021a142148049024a25ec5e687a9102e08d40408b1e982b1d943d18685085210ac024812512f630b41ec8635043219ec33989f103a2020c0c883ab0a06110c5e68b970b22161c30e8e130be6308a5cbc7a30d0a10a42158049024a25ec3408425031e313c01b89ec96ff1e8c342842908560124092897b116621643f18c2d07b218d410c87a118561e5c33d871f0b961e3c368825f13e215dc04184370a060eaa12fc7a30d0210ac21281330282097a40bc7a30d0a10a42158049024a25ec61683d90c6a0864340842503aa311c099803704bf063c4f64229a48e1e8c342842908560124092897b0452110c17a8083191108a634c87a30d0a10a42158049024a25ec04887ad116630b431a87a118561e5c33d86b918fa02040418b1f075608d42818b810da22c8a048c7a3185a0f6410c80490f4230ac3cb86850d0219ec21584290fb2226c0488b81045227b42e9838f030205fc019813302820494609897b006a00dc5668bcd0622089c11a8b1f0102205c12f859c902f0c6c21b844305ea14cc40b43118f2e109420f836d04bf1c743a842298f4602445c08681085610940c5882706ca351a048c7a10f4630ac3ec809113da48cc3d18c2d0f4230ac390834700921a1433d8d470e6e2fc42c891230a05082634286810932007c221816281230e2410c85d3027e05fa024c7a3185a1e84615807f045227b410d85d3071e02445c08209239e19ec215841f00922dfc0f440498f460c4402488cf04bd2dfe3d183110092233c90e425f801a1e8c61687a1185602445c08721012e026458f86f105ea2fc412f42098f4608a44f68b97157205b460d8c2d0f4230ac0488b810e420c441048049119e1a0433d86730856107c40f85b9001a01a4035806f16fe295404b81e901322c7c3788c4304be0bd25bfc1c5027e056c67781f1196514b60cb924c8123082440f80910a5a0c443d18b971572012411489ed119e19ec215841f001a01ac0f48a551ada06545de833b1592080240fc7a122190246296831100921e843d18c2b045227b41c785d3043601fc61688cf02660d8440e800d00d2207c0c187d90fb61eb43d787e30f9e27c452a80970122026458f897b05ea0c6c299810a903f1e8c342842b08521094019828502462b3401a897a8a5b0c4410480490f421e8c615822913da0e3c2e9807f185a233c342867b084a107c92391fd06da04cc40e800d00d601bc40f8c1302ae14b452a86930d2e0f644a284f9113200cc906481f8f4630b43d08c2b0f2e19ec339871f247e35d470285510be2186c611452d8f421e8c10486b7103e305423d8685085210ac1888049119e491c8fe800d00d2048c4bd8425083e0db440e8133172e2ae4615822913da0e3c2e9821b00fe30b43cb86810cf6055c2c98a5507b227c43f187ad0fb205fc0b68c1b08ba155c6028c230a5a2dfa60ac7a30d0a10a421583110092233c104924723fa0034034812312f601bc212841f06da20740998b9715721e84615822913da174c10d807f185a1e5c3398c150a3a301432880c10cd63384435871f0f5a37bc60951fd8412491c3d087a3185608a44f6838f0ba61e5c38e83650d2a1d44399881f0d6e226c3d6885323fa11ec22187a3185a0bd431884370622012403f88cf0d0a19ec2158429083e00348a5806d00d6048c60a81e90176))) (q (ReplayFast.packedGroup 6 0x1e2c45b87af10b646942ba41038f421e8c61585cb185a1c7c06b83d90c6a086402487970d0a1a0433d842b084a192c4f6818b026607443f287e90f5e1ecc42d88bb0aee1e3c21b84fb05ea2fc42698ca681af1e8c61683d90c6a1e8461586810856109406b819104be00cc0818c130c9627b426a818a8c97172c10c838f0282190e0c18b2d03a113563d087a31856040c60985cb185a1c7c12f80d700f206441ec8635043207144678797026600440e8800d02ba1f8c02287ad159a226c1c687508207097c06b87a30206308c30980790322024461683d90c6a086402487970d0a1a0433d84d50b2a164c099871d17e2074428187e90da21ecc45d878e89ab1e8c46786810ce610ac2128417002a00340128029042616dc55c8c1b02da27b40c588270b2237da1a8c0c119b9097e3d1835104be304a1a8c7a10f4630ac2148417083e10948da89ed071e174c61687970e3e2dfc178c7ad23ed097e3d18429082e107c2128091236a27b4342842b009204944bd80d70206308c3098079119e1a04339825f001a0bc41a88035159a44fc2db84d5183605b455c43518f461a14214842b009204944bd8681188e30c404191ef07550bc63d18429082e107c21291b513da1a142158049024a25ec5e687a9006e44fc62f425f8f4610a420b841f084a02448da89ed0d0a10ac024812512f6035c0818c230c2608045e68037025e3192100c7a10d0a1a0433d844b093216542c981590d2a1cd2081c0d700f21e8c61683d9038a233c3d08c2b0f2e1a04339842b0852109420f84170bd2040c33186650c8a19243218c051572306c10980bd01ba03ac073851512f62d942db85bd062a0704006855d040246d44f6838f0e9e1d0c44d833b0f5a2e0440c8721027e0d42100c2190f421e8c61587970d0219ec21584250066004400a8109031616743e789ed0e3a1ebc1c7889d0e99040e2f480d700f207140e085e901ae01e40c88091038a01243d188cf0d0219ec339842b0852109420f8417078206f410982f10316040c4f6813f02822e04609833b040205bc60d864b097a097c271859d0e62489c3dbc2e10dd9192e3d086850d0219ec33986c50e8616f428a802d097211a4006844b0a050bc62f480d700f207140de83c10322126c04887a3185a0f6431a82190092233c342867b0852107c09981d10fc21fa43db87b310c222ec2fb855105e20b9c58f84d5001a007400f85030451135633984170856084c3d187a10d024aac016802b13da16dc3a08a4684bf19cc20b842b01ae01e40e281bd042601243d188cf0d0a19ec25e84bf0a06039c12f800c85e3035c03c87a3185a0f6431a88cf0f4230ac3cb86810cf61b44362878f097a1c7438f84e30b26304a082c6d105e1040e02487a30d0210ac212818b18f2040c4f640d7812201243d186730856105c1078ab901ae308c0cb8649190204144f6816b0402040c09f8b8109aa36042d1c6c90ee913563d18c2d0ed60cec5de41038f421e8c615838f0ba630b41ec8635043201243cb8685085610a40e887e30f5a1f6443581830cd600cc081922a820b1e8c20b86730856083c55c8197185a0f6431a821900921e5c34286810cf610940c58133104e07446ba87e917e21ecc45d878f0da2278c28140d78f4630b41ec8635043201243cb86850d0219ec2158425020a13544f6818b0266209c0e88d750fd22fc43d988bb0f1e035c4f244d581221e8c20b86730856083c0b28ab8836b1e8c20b8673012210ac1078ab9185a1e8461587970cf6174c1c7816d02d6306c10085570c3a1d9426a8721036913561ec86350f1649643a643ed8d36140a18cc5570b29097e3d1801f002a111c2278bcd1826097c5cb4229883e10a417087a305ea1bc41a7923c820b04b404840d787b218d43cb867b0ce61c7435083f1063102463d18c2d07b218d410c87a118561e5c340867b084a107c04887ad0fc622cc11483ed09aa1b44591878f0f1a2e0438e871f06da304c099882703a227b42e9838f02fe1f5c3db885f020a2c7c37186e91786453c2c9855101ae129c2ab8c051836192c2d140d787da1e8c61683d901221eb445986350f2e1354368878d084a08a43d08c2b16462e0420f878f0e3a0db438f8c1304321f8c09981d1178605644678191020a2c7c214804905c2035c00686e30856308c25f81971572039c9004bc383221d9402487a30d0a19ec33984fb0c3e161c9328c2281af1d943d18c2d0cf619cc03d829b01ad04163d18c2d0c6a086404887ad0fc6109411487970f4230ac45984d50da22c8c5c0841f07b21e3c38e836d026627c438f8c1302b20fb402488cf0d0a10ac21482af010225ec0908125004a0034082844d16ed13560248c7d1a861e8c024841f085208a41758b1f057a348a1f6c22900921e8c214841f05ea0fb41758b1f069e021c65143ed85ea08a404887ad11661f8c3d18c2d07b218d410c8049119e1e8461587970d0a10ac2148425083e1b445c886f116461e3c1708b810e3e0db4609813302b227c40418bc312f508a604887ad1166214c3d18c2d07b218d402488cf0f4230ac3cb86850d0219ec339842b085208a400983ed1bde1b4434f8b230f1e1e345c0871d0e3e1d9460991cf05ea1bac36283610b3a10dc23e851b180a2f3c26a84d9093a020c611897b0c3e0484021921481af2ef430f80d6a39f) (q (ReplayFast.packedGroup 6 0x1dc090809103da033c17a822d06a710a420f8ca305ce0bc60828909010e24b2082c083010a286a067c0790d0a01c406791ed0209097e339867b0c321a14214842b0242327c6ff8c6919b2383471080fb0bde25e2082c4310d0a19cc290846881af10a420f8782819f19ec34283aa81231a1433d8bf109fe13ec2c888d080931e843d18c2b083e012433d842b012229540f6813306a6035c93f89ed0436033c01987970ba622e206bc0cf06a6035c0148df681af107c024867b08561e8c0488a5503da033c008835303d630b4467800d23fe44349078bbd1c46308c3b58e2b0d861dea067c3530092033c06b8ca6819f033c02487a30122295420f867b085607b461688cf0f421a1493f810304be1cdc2c8850316ee0414178800c84bf1e8c0488a55083e012433d842b03da040c93f80cf119e1a140ab825f05e249bc1d5c8d109fd0bc63d189ed0d0a10a42158049024a25ec89f8acd0f5200d4618425f8f46107c024867b0856024452a81ed02ae304c40e87a1185649fc4f6838f0ba6033c1a98133185a1e5c34281050a0610dc2bb82f110b1040e3d0815302aa1cda06bc0cf0f461a14214842b009204944bd83530cf6107c0488a5503d607b4467868118da03ec670807124e227b401b8bcd01ae000400f84fb0a0612543628515097e06ac07740d78f461a14214842b009204944bd835318da19ec20f809114aa07ac038927113da00d456680cf03da233c212800d00562c0c4b3827a819f1e8c342842908560124092897b06a619ec20f809114aa07b4340842517e231b40678acd006a2e3a067c41f009219ec21587a3012229540f68bf106a6329c3428429024a25ec63680fb19c2033c6168103179a097c08280d686a7107c024867b08561e8c0488a5503da30b43d08c2b0e3e1c8461e425f8f461a14214842b009204944bd867b083e024452a81eb03da233c636803701f627b4670814700e244c2081c7a30d0a10a42158049024a25ec067841f0cf6024452a81ed17e207ac61688cf0f4230ac340810317021c846368ca701f6338403880d7020a00b4006801f003a126417086ad2421035e33d8049083e10ac3d1809114aa07ac03881ed17e2233c21482eb003a00340168df6819f0bd402487a3163e1bc41a79154812301243d18c2d0f4230ac342842b0852109420f84170122033c09291b512f627b406b82f50106311c0bb8037006a31e45e68acd17e2329c3908b81020606d6378834f1945040e214841f0d1e08d48db86ad01b7484417540d78f421e8c6158429082e107c21280cf236a27b41c785d30d0a10ac024812512f6035c61683d90c6a036c081871f0e42304c5c081b523da2f343d48037188e0d4c040813324ee2c7a081c6850092035c33d84ff0da21e843d18c2b0852105c20f8425019e46d44f6838f0ba630b43cb925c81b71a1402480d70cf613fc36887a10f4630ac2148417083e109406791b513da0e3c2e98c2d07b218d43cb871d24b5033e06b87a3185a01243d08c2b0f2e1a1433d80330206304c12f89ed0ba60e3c06d871d019e0eac27f86d124b9033e10c87a3185a18d41ec80330206304c0da80cf03a601244678685085610a420f8083010e25ec58f8121004a10e417382eb00e6004c00644398092130406d822da44e2e4206dc2190f4630b431a83d90066040c60981b5019e074c12f89ed0f4230ac2e9838f06a604fc5c081330092233c34286810cf610ac2148425083e16741b680150d4a036c17a8457010611f44bd8121008600340388d6081b71e8c616863507b200cc0818c13036a097c4f687a11856174c1c7835302661a0433d813f1702109420f859d002a0db410c80cf03a6035c0488049119e1a142158429088613fc5e688170da2036c4bd833b02422ef4012800d00c601c403980d1046a35645b28289163d033e3d180330206304c12f89ed185a18d41ec81b50f4230ac2e9838f06a604fc5c0813301ae024402487970d0a1a0433d87e30fd21eb43d9883f1176172c38e85970b3a10dc06783ab088613fc5e686d101b61e3419d8bbd0ed6308c2ab8c1b02da08b423a40cf8f4630b431a83d90066040c60981b504be27b43d08c2b0ba60e3c1a981330d0219ec2e5871d027e2e04212841f06da16743528015086e1f9c3d888550fc61eb443580d70432012446787970d0a19cc21584290982115c23e84390cca020c4bd81210086146c0068c05179e033c335865115711996342867309b2146c5e744398f46233c616863507b200cc0818c13036a097c4f687a11856174c1c7835302661a0433d871d0b3a109409f8b81083e0db435280150982115c2cb80d7009210a43688781069e135421c82e7195e192e36583c10c8718543bd45cb8fc61eb444d87a30066040c609825f13da1e8461585d3071e1e5c3a844d59aca133464043538432190a12fc1b501ae1e8c61683d90c6a086402487a118561e5c34286810cf610ac2148425083e062c413815102662e040e887e50fd21ebc3d9881b11760d4c3c782270da20bac67741b581ae01243d186850d0219ec339842b084a105c0c8820f157206540cb8bbd1846186c0da89ed0316209c6218587194e379c70284fb09920bd2081c0d70f4630b41ec86350f4230ac3cb86810cf619cc2158425082e1c7c2e581030322083c55c81971846187c30d87650aa2) (ReplayFast.packedGroup 6 0x7365f8878909d6029c4bf80af14b2005c03f813311a610a420f87b10936012429c821d0f4230bc3408673147e4aac55e81cd1812129c613862b0c92065c0e787e10fd62304418886110e617dc9038551183e118c2db41cd809214e41918429082e07340ca8bc10dfe2da414a83068f63056c0ae836b0e620b8c3d7c6cd0d211e260248bf1014e25fc29c8323015e296404d801700fe04cc469842b0ce6105c3d7878903224a0c3d887b30f6a30240e6821315791ed634286730a411ece2158681084a0094016818d17ea16440ae41cd843a030432881070f961f4446088890fda1f9c103840103991ec621586850ce6105c12f8451004a14741098c09254e2af23d7c7a10d0a19ec16e836b09f2164439b47898f5e309c099842b0ce6105c3c4820f15791ebe33d86731886186a3c4c0490a720c8c10e86850ce618ac0cb81cf1aca1f8c45a87cd020e142405e852118111146342868108521094142849715a20a7693a8bd084bf10ac3408429084a00bc014827d031a2b4492889f2836b1a8c8bd410580d64a0a048c7a108a202445f884b10d42492206bc7a3036a0bd2048c41f0cf610ac0f68451012210c406b810509621a843d0829d0e65041621584250d02062c20f867b03da1e8c342842905ea1bc41a78d111a86328c082825f0d421e1c0928c6b02ee23aa3c3c431002a11f422b425f869e384468886810cf616546f285671486021c58740d788a2035c04887a30ce610ac20b83f109620bd4378834f194637942648e030c2606f412f821289631a1433d84fb0a061b1425843f18d420fc20b7c16f183d1d362b087328aef21c43f444518f0602442188451001a08fc409416f82de352a228c41f0f0610a42bb82eb0dc61dea14ec44f0019035e218841f082e035c3c383c9244e19ec20f842b03d61c7402487a30f2e0a7422886f105ea2fc4298834f0e9a328c6cb8a5914360ae4318831d17121e3a3c3c4310d0a19ec3c387890f521b2436184fe8f531a1433d84b10d221a84281478981ae10c43d486c30f111ea62188429083e0a7417347878eca1c745f88787244e15da3c3c04905ea14c433d841f085607ac3d187970de20d3c3a68a59143618c43c3831d17111146342867b053a172c27f85030d9a199214ec783053a1a421f6c3ed149e28cc0d18a0487db1ea454681971771035e06b845107da19ec20f842b03d61a143d786c70d9a13fc17a8bf10f620d3c6b8874d1c4e380c2fa8a4e8f63035c3d786c70f421a2c39a841f012210c421482eb047e00323d7c0d7012210c415587898d221e0e214841f0d461a6c17544518d961dda1f6c0d701221a1433d86730c3e1b3415584510f061a841f6478381ae19ec339861f0d9a1dee21886908a5b327c6b681c71a191146218917f0aed035e06b867b083e10ac0f5809108621e8434286730852489c17084510eee1a2c36486c30e66186c27f855706a611ac006804d0249114620f8429244e0b8433d842b03d61e8c339861f0c3a00341a1836508a20bd43788229069e1d3450d44518d0a19ec25684b10a0611441f840d78cf6107c21581eb0ce6105c3bc92270a5a1dec5dc80d714651dee20f8429244e0b8433d842b03d6024421880490d0a1dec6138a4f16321ea436a8229240248f412f800d11a2113c27d477b883e10a41708425082e067452c8a1b0ed6375c65782b11b3914b620f842905c232046ac8d811aa60ac45928b190ed62bca12fc4310f421a1433d8515097212fc34586c508d21ccc221850281af065c1078a8c812310a420f80d700e61e0c04840e18cf619cc30f86c30eed033e3da87f08123035c03a8073012219ec20f842b019e07ac001871d08621e8c3d086850ce6105c3bd868b0e661e2436886f10d8613ec8f6861f07920fc423480d301c2038c1d5825f0a5a1ebc64b8c8d1902326c14485f117711ebe3d087970d0210ac21287af031e02044be897f12ba23ac2e788ca8a5b2c945368b190a5a2bca3d7c681085610940c5805e8f1301cc03a84310d0a19ec215842909fe0bd41a9834f024a034c7018ca308d2132423e8de48ef701d403980910cf6107c21581eb0d0a12c427f82f506a60d3c3a680d301a2289c02486ff148112c63d187b081af19ec20f842b019e07ac3d186850852105c09080d70ef601ec1a984ab09620c2c3d787890f631a6c37647af8cf6107c21581eb00921ebc52c86d514351ebe21586850852048402487af0daa25fc5b48c090102030c63a47af80922c2c37f8ade8f1310a420b830b0d0a10ac0908dcf194633741798937144e020456f43538f460bd4378834f06a51dee34284290856048433d841f03d601f42e584ff05ea2fc41a7874d19460414484474d9ae2328c0e38d108b971e8c34d829f8d8e1bb212fc0490f2e29644848a1b241214e419186d5171229643cb867b0ce61e3c3c486290eca187c52740d7819e10ac3428429024219ec20f80030ce6109406b807b053e0a6c290874d244e0bac2bb869b09f6172c1f8827d0c361dec12f87ad88fa01823d4c19d032a2aca2e5c4310f461e8435c846908f6172a3a6c0d700f60a5c14f843104ae172c332c6a10d21172e342867b09f615dc11c8235102515de214841f17220baa1d5c3ab144d10e61d4829087572da45af924f166d08b60ce8d80819f1a1433d842b0852107c886807900e2))))) (q (q (q (ReplayFast.packedGroup 6 0x25fa0e5c3230a72041a0c0c7a1185e1c740da804f246627cc1c787970ba61d4444e889f0f9e086c024842b0d0219ec212841f03da2964100897f064614e412f8181017a00b40158107021202040418037006a2c945fb8bd115a2482c8f787368303013c100897f036a48cc4f98181039603ec6598177196d072e63c817718f90606027820112fe097c0248539083e06d433d842b03da29643d08c2f0e3a48cc4f9838f0f2e174c3a888a310e21f7c44e889f10da086c33984171896311c6278181039619ac10981ff1579097e02483230f2e1e84617871d036a013c91989f3071e174c3a8889d113e14e43e7821b08561a143398429082e00cc0148027004a04241098523061a2af460480c516d108062158685085204940128120809f073412f81b50e3a1e8461787a30f2e10ac33d841f0402013c40b852b03da29642a989f3071e174c3a8889d113e1f3c44283cb10021ae21e5c219006601243cb8429083e25fc02e83230a72498c13c83cb0215154e20f81b50cf610ac29581ed14b208640e68201102e123c027803304be1e8461788d30d0a10a402b805b12fe2b44399838d001a154c0408083164a2fdc8f6807b22760b822a9c0490a720c8c3cb86850cf610a420f810b0fa621c4401888b04c6498c11386d105d6140c06b452b8402205c01987a1185e012403f852b13e6015c02d897f15a208741918539071a042c3e9887110060982295c07f040200cc38e87a1185e01243cb821b071e174c3a8889d113e1f3c295926b12fd14ae3d08201039a205c12f87a300b21ae2028c7a10fe1013e1008033039a097c0da871d0f4230bc46980490f461e5c215867b083e003c40981ed14b208640288bd10d7e14d42e7804f009627cc4bf838f06461d4444e889f0f9e2214085926301021b445168b2480a3107c0da867b0856003c0f68a590432004c019871d0f4230bc02487970852014402689f312fe0e3c2e983230a721d4444e889f0f9e221408592630797020436882eb1649080640b86850d02154c100849508962e52100c553102e1e84617871d085610940da8681031e27cc1c781cd0f2e174c3a8889d113e20a4436821b04be012421480910fe60064409827b103e1ccc100852b02de2e7419d824d17822da418b83e7081a0f341e58a5901522c92295c0490f2e11742ab8c09184e14ac322866b0c56189c52c80ab17ed154e40b87a1185e1c742158425036a1a040c789f3071e07343cb85d30ea2227444f886d0436097c46980490cf6107c2a9809108f6206c22e8c090a561ccc2ca8557184e0034322806b0cd607a43158a589037154c04888d30d0a19cc236800d00de01a42904553902e1e84617871d085610940da8681031e27cc1c781cd0f2e174c3a8889d113e221412f88d300921e8c3428673082e12541f885b722761ccc2218bf70a6220640b78b9d06fe1ae41268b690aa61b4494948198f421d0240bc7a1039a097c3f8c7a30d6d1f362de816e8963025400641cd836a234c21586810cf6109420f81cd03d207b403584b10f9a063c4f987f117a231a401b897f013a00323f8c42b036a12c420f867b039a07b40f4806b11a6486c00647cd8962107c0da867b085607340f681e900d6234c8d844b1896200a46f944b1836a48cc4f9842b0d0a1a0421487f117a2472424b8ad1005a4944091897e839b06d42158685085212c491989f3039a1fc43e68bd1024a472440ac97f0f0b494456841cd8f4230bc0da84b1246627cc1c7800714b21c740248797085619cc20b8033005200941098abd0f0a2f443c18d0d1a7e336421b814102da07c40e68c17183e35b42ab81bc8f0b1a14340878509251f360da84b1246627cc000800708561a1434084290d1e1fc45e884970f9a00b409180b28fe306d491989f30d1e10dc3d08c2f071e1c7402487970f0634343ecc1771a7d1a3e21586850852497c4bf8df3005a048a258c4b1170a06d4469842b0d0a1a0421484250d1e1f640c7849913e62f4492f8df312fe31a40488123007601a45688285047600323f4c6ff16d11f663d08c2f0fb2174c1c7803314b2086438e88d30f2e1d4445188710fbe06043f4800f001a1fb6203806b00d22af48c38d6c8fd302446f947e389a6140c5fb47d9836a10ac34084250fb11f460408b248d1f06d438e87a1185e01243cb842b0d02109421b868f17a21f440198783071e1f660c589f28fa3234c21586850d0210a4212818f18d227cc01b897f24f60492347c4b1170a06d4469842b0d0a1a042128785031e125c4f9809100361f34906868f15a24944948897e8f9b097c3d088148f6b0e341c78ad100b627ca3c2c47d1be51e0e29a85cf119912c612f87a12515097e351869509621e1412f87cc89631a840da842b0cf6107c3c184b103da2c945fb80d7010e29623c2c429084a486c3fe800f17a227cc142878484bf1a5435187b50052097c5f2897e8f9b1a8c34a869b11a649cc0068b251b2a386415e82b3193e01b46e641cd8d0219ec2ca81cd182d1ea690e81e8839b34346f185671c1906d646986850cf62fc40e681b5251a1a2c350869b0f524a2427c41b5839a10ac3428429084a00040da87cd005e00b4014827b024625fc5ba825e8f9b4a343dac6951be51ece3a2816e839b07343c1928c8f63004400641cd97e2234c00b809b039a00323c4c6950d21) (q (ReplayFast.packedGroup 6 0x1e5c634870d02ea11ec13043518d3e454a130c07f11a61a1433d86d104c2140c52c832181062fda100c0550402121c66c80f9009e234c21586730852105c6da826904ae0c2c1098d3f157a07c49178d6c840303e400e804f02ea080403082a584d236d2100c42b0d0a10a4090817501f2007402788d3001a1fb469f41758f461e8461240f9844e015402780410f42234c3d1842b0d0a10a407c897f02460484009835102ea080461282a484031a94258845681f3015402082010642107c33d842b0402004c22881ed14b200cc024853901f2013c3d08c2f11a61e5c5e880610b9e09e42968473108a0034438910d1116498a228c033009214e4191821d0f4230bc03f810b0faa20c44238451183a2f42228c05506a30104190c47d090e3874152c0410d0219ec2ce8c17054a09446f142a59a2633fc68b8565224e3422100c42b0d0210940c789f3040200641528c4f006a2b44190924719ed0c8621484251a2e207c14142a580fe0a745e8842b084a1a040c789f301f2015402780410cf6189c52c8141182e167423d83210f090a7621584250d02063c4f980410f4230bc024803708ea31b41288c4e840310ac2128681031e27cc11380410cf6107c0f6878314b2050409f8c17170a167435282010102020c5928bf7046a110c56887f30539080621b87a1185e01242128417188e11d401a8bd115a2110c8dd80d680ab080421484170d0a10ac02a812312fe19cc29181cd061630241a884510d2e1ea402788d30f46003414b8077054a08443768abd0182154a1a8c3510d0a10a42158055024625fc3e682019be6491c10047a986a21a14214842b00aa048c4bf87a9003e00743e6c6850cf6114454e86930a062e9c5fb47a986a21a14214842b00aa048c4bf86810cf6109420f818f03da27cc52c87a90042097c3c1cc79189e03ec6594351809e234c2158673082e0d4455e8211080e4874941878286a3013c4698351002e4a1c342842908560154091897f0ce6147460480c1199d1ed6272806f01650d461a88a5900fe1a14214842b00aa048c4bf87a1185e01243408425031e27cc3c187a9086e11d45e887b5006a2b441908d028f6b015462f44758ba614e4191821d006e042c23a87d51062211a3d4c42b084a1a040c789f300821a1433d84950b3a2f4460b80370282313a3c1c041003600642958df686a3013c46987a9157a0d443c1800c8f53013c469842b0ce6105c108921d0f0702ac054866716490d46342842908560154091897f00921e8c339806f012e026428e8b250de22fdc60486d706a1189e469842b0cf6107c09987a8864304cc0208425083e29640a0813f182e2e14221836d046a02ea130c42b0cf6107c0f5910d0019097e020842b0cf6109420f813303da0db452c813f170901563d08c2f00aa1ed402a83211be6123c12f862712fe0874019878310e21f4c08587cd111a20c44028887111222843ef87a1185e1e5c1308ad100b609e44f985d303061d44099852a8f9b01fc02487970d0a19ec38686d10fc6376a3c1c0551be60c8401987a1185e200c100827515a20e34130462780aa013c469842b0d0a10a402681210c4e199c9488b248ccf2fdc02487a3055e1b5c3788df48c4f234c258425f806601043d08c2f009210ac34286810cf610a433486670a7214c44bf8bf70242016402b80a7014a01fc56889f3164a29641c683d51132050412f456f9a1a0db41a68b8486430124190832315a201644bf425180821a0433d84370ae20942100c6850ce610a420b82008a5701043d08c2f0d0219ec212841f06da16741e5cb850e46305a02acbd1006601042158673082e084c55e805513e614ac70e8cd9079634fa295c05513e62f44019804f11a61e8c3d086bf04ea09e4313856f0022017c295800c8adf1e84617838f008201243cb86810cf6109420f836d170a15bc3c18d13086e050c128462780aa27cc33984170856084c55e8bd1006601040ba8d23079632fa2b7c673082e10ac1098abd069a33ac65983cb83fe0f2a295c685085210ac090809501262fdc2e1914880ab19cc20b842b04262af410b804917a214d4019804f11a61e8c3d087970d0210940c580111be61afc13a827900aa25fc191800d0a5604243e988711116154c36892628aa732fc02788d3001a49cc5928cdd057a0acc63a806d198d14ae34286730852105c06080bf18122da428e807b06090f2e10b87a1185e173c024853500821e5c340867b071e1d3c44e88a11146227c444887110da210c3ef866b08ea060c2b7843704bf04cc128c59d182d013e3398417009e009c014868508520806291830d0399013e0278bd108561a1434086730852109420b812312fe0804017818d042627cc55e8037189602fc1868b68840337cc3428429009e1e8c3d08673082e1afc291918d039b30243f48048809f097c0278c08836b222c0c0c8710fa5013e02487a10d0219cc21484170dfe2da41868a3f04a200bc4f98b9d0e861f32020c7a1185e01243cb871d036a0734027923313e6086c1c785d30ea2227444f87cf030201fc100804112fe0c8c29c810b006e00d45e88ad104be30248e587e884bf1a14339845f0a4501063d187a108561a1421481230086010435f4201830201fc3d08c2f0e3a06d4027923313e60e3c3cb85d30ea2227444f87cf0436012405e81cb17c2) (ReplayFast.packedGroup 6 0x3c4183846909321a4c92387b680ab1a14214842b024a25fc02887cd1be6491c6d44051809e02f402487a30f421e5c21586850d0219ec2148425083e015407c81cd034e01a4038807300ea07ac52c8219042204944bf83230a720aec3689263111621c43e981090396020c5fb80510412063c4f9803702822f448f78c1680a319ec02781cd034e01c420f842b00d207ac52c868508521e843d1805500e601d4108812512fe012410c80bd0f2e0aec3689263111621c43e981cb01022c940418bf701f21a5c34080510d7247bc8db816285771a1433d8429083e0b9c27f835280a3015434b805084231a5c24786b68413013c0e681a700d231e40208d130cf601c420f842b03d62964039805501f21e8461786850d0210a42128125031e313c4bf89f3006a00dc041808115a22f445fb8b2523de46dc1e541cd80821e84617842b0d0a1a0433d8429084a107c00a801b0042007c0f6812506da063c52c897f170a27cc09f8d13189e1c8c01b8c1708962f420d3c8d3001a069c2158425009e1a04012818d13e600ac02a80f919ee34cc0bb8c5e834f10ac212804f0d0200940c6802b00aa03e434b87a30f4219cc2148417034e0dfc35c881904f616dc1b0858702c1069e2158425009e1a04012818d13e6015407c87a1173a1ecc3d086810ce61d0c2de405580aa37ca02bc45508b21a7427f4055886e013c3d08c2f11a601243cb842b0cf619cc20f802d00ae2f4429a85cf08e230fc4208843113e2224436885d00aa452c0068c9f00e201d46b681eb1bfe296429681c9038e19ac2f68c270c3615442c38573182d0156010805482ab0bfc156414f982e050452c4057809e00b423e80550042234c21586850cf610a420f805706c2452c0068125193e01c44bf81eb14b20824190405798d210ac34084251a1a063c3ec89f280ab013c4698429083e365415f801f001a452c0398c9f05c237341588b24809f015402b804f0293336407cc7a30f42028e23d80a2809f015c02a842b0d0a10a466c804f12fe048c01984870575013e02b80f9186a01243cb804f029e05242a9807f0da2072c0da9262829f158407c8057197e332c0208ce10a56004400b814f02aa312c63a89f314b200dc01a8081029b2e6c21f404f8082015c67080f90a56069c02a87a1185e234c21586730852109420b8c170e462e142ad8213196e2af40278011029a312c4f98037006a05ac5e88ad1173a117413d824d0399013e0d388d300ae03e42ae804f0cf619cc0a48553001a1a4c035806f2545069e02b8ccb00823384340867b0962335a0a4c05702922af402788d318ea098466e800d00ae31d407c842b0d0a19ec20f81a703d632ec52c81970106309c5fb84af09f5069e3d186850cf610a420f807700f205be17084fb0de1052602b80f9009e234c21586730852107c20b8211243a003463a81a700ee296417087d080af01542158681084a052402b8487031a05ba1c1c017069f01b4006416f93e61a14214842b00aa052402b8487024625fc3398425082e084c55e80bf01822da4604845d183e20640b6816f18a62e7401a837f049a2b4218ec01702c10806020842b0d0219ec212841f06da063c295859d170a27cc1008d1280af03e402b82be8403050c60b4057826610ac3408425040227cc02b818c84031e8461785d30401015e0a480f900aa1e8c21586850cf619cc214841f082e11f4008805712fe084c69f8abd03e203046b68c0923b61fb403b8079221a0b8427d86f11c31080618e803304010c7607c842b0d0a10a42128123050a2052100c7a1185e0e3c61f87971691052607c87a1185e01245e885350b9e0804239884311121f7415d8c3f057e04cc0a489f3071e060a0a4c31d170a03e402487a1185e2f4410082bb057e30fc29a85cf08e6210444f886d0f2e10ac339841702a205241098d3f182e296455e81ff0c5e19aa18ec20100921e846178bd1057631a407c82bf002230fc0208e1d1b2a14d42e78473108a21c4416804f11a61e5c21586850ce610a420b8389069600341098d3f0fda2af40fe8121081a0c8c4bf42bf808238746ca8425083e15ba15dc04917a214d43d08c2f0b9e11cc4228871114603e402087a30f2e109420f86b70d2e0aec1b6852b15762e1215dc7a10f46015435b86930d2e013c469846908d61afc0248bd10a6a30bc2e78473108a21c4445882d114610242d88c6f0ce6105c2158213157a085c07c804f0f4230bc46980490f2e10940088275001a49cc1bf8b25173a0c741c183ef0e1a10341a782bf07aa0aec5fb8a5901323212204c0f9009e1e8461788d300921e5c34286730c4e00443a784090e1a0034939834f17ee12ac290420197a210ac342868108521094019812312fe00dc0c689f281f31144342842908560804091897f043a03e400e813300aa013c46986810ce6109420b818d042627cc55e8037006a2f4456885a508ba30240e680c1196e05ac5ce824d06c20c1400682a1068516963d08c2f0ba60e3c60f816d0c9e05fc3eb88c110be1692228c2010f4230bc2158681084a06344f985d3071e1142313cc5d008231b4340867b18ca12c62c98565182d11460248685085210ac100812312fe14e4191821d01f204cc0c18d370fbe21c4445845086a31b1c1a8445180921a14214842b0402048c4bf8539064603e400e8055009e))) (q (ReplayFast.packedGroup 6 0x62e111818a897310cc25c44bd886612f23b1c7a10ec51d863d087608ebf1e843af475d8f421d72106c21f0419217e036885e841310bc104420184460802456c07b23251ffe44f87fe905f103433591d5105d209620683ad23222092451c40d106220ba292c02d08d9147e034810d01690c3e29286710a3d0c261848413061d22766fd881f1b51226e263843c913307c454f4409817e1022446c67b0d0a13e46698cdd1996131c18b48898676056a443c01f0019221603982ff005603da0aac07302a921c603b886d87820ab22afc4350abd217e36382d10555217621586730852109420b82ff00560aa40068239041e0a1402580ec90b30bfc015825a8ccf0f1c3bb46278c4e1bfc333484780921e8c42348558f023872423cbab0ed2300a422c07301ed210e007921c8f93219c3e44841878a1dda41fcaa5017e25ba414cd7d025a352a413ce091c5e1e146ea481d88561a142148123001e048240dc613097d205e3088774902b21fc4564811884a105c1bf48058026200e014800c9003009c00647f1926e030453b47ed8c2e1dd23f4c7a30fc72d3c36a8b528fbf0bcc6d147dd85660a423edc7db1bfa35a23edc5f30bde35923ecc7a3009230843b48bb28faf1e8c024876718051f56010824680cf1e8c03347d38da60bd23e8c5f50949051e3fe842b0cf6107c0a347cf980e2d4437e8c008f9b165439941ed9a7e04bc7064147828e07b23dbcd81025a353a3d9c8110ee2208c45747a9825e349a3c7cb330ed22d8a3c2cb5516a61da43b3916a8f07049c68b46ff8eda1dac020468f8032091a333c62717fe1da45fe464f8982128a313cba9175e1d9c5d645ed85ea2e943b38ba08b4b131c6ae457380822d7c3b58b368adf1bec49a80c114e9154e56d86fb15ad14d65768a0d01062482296c6fb16b514ae64482b51b6d12c658587a3160e1bf456b44af85e60a3a239c2f305251166134824688a332bc2668e26845b08b4225c7070dfe0122116c7a307561bec5998a250eda08b2204c6fd12d9101e498895f018a244a1f7c3ef122e031449943ef8182030c53943cb899a0c5a1a9c7a3154a2a8437e8a7086432fa45f386d515f50c5e17a87a317a60afe37d8af70daa2f52049c4070f462d3c5508c03017e25b404a809317a61b64583406796722f1c37e8bc480cb019c0008064857706140b0418d886a070c2af865d04250116022818c854b14ec8f4429d8a8618e434442618446084a12fc54b0241094611081ec84530a548f8421187b21e32104c0150d2e2e62100c395009d073634e845683671a7422d41a78cda19c427f418f8bae196c29e8688829f004433e866d07f2083c10981b3223104262e3816d02fd03a60748937062e25ea074c323062a2d9206dc01d23e5035e3cd862d0e4a1e3a02ac4350b121572028c38f0ba619ac94c817e809f176c0c54041808227cc919804f01ae009402a807311a61ec2020c04f01ae009402a807311a6036c3d8804f01ae009402a807300a201044698d13001a004c29540db80a2010421586810cf6107c099859d031e07b40a740d78d0a10a421580d7024a25fc10e80510f4230bc3cb8681084a06344f9838f0ba603a444f889d0fb61d4406d8bd1006e31740c1813304a1036e21584250d0206344f980e9113e1f6c342842901ae04944bf805124be1e8461785d3071e08743d180db15a21ae401a869904be060a06dc685085210ac06b812512fe01442128681031a27cc92f8495009e00b43d08c2f0f2e174c1c780e9113e22743a8805500e6234c35680db0212003206dc02d0d0a10a4215812500e619ec3398425083e105c13d82ff01da03c41078515078213ec06d82a6821301043d08c2f0476451c1e540e98d0a10a421580d7024a25fc02880490a720c8c10e804f017a1e5c340867b0f9e221408481cb24c600dc01a86d117a22b44281849517ee0734016928f046e098206bc04f00aa01cc46980d7001a063c06b805500a2013c3d187a10d0a1a042148425005a00ac24a8df30d7e09ec34c82cb24850156028804f0f461e8434286810852109402a8025005a00ac24a8df301d21afa02ac05501ae013c03481a6831f035c027806911a64464020868100a219ec2ce8c1701ae013c03488d3085610940c789f3040229640a0800d005a340a100c041084a1a04028867b0b3a305c3d08c2f04121c8c5c2842b031e27cc10080d7009e01a403f88d30d0a0034016868f092a2f44934829d164a25fc0528666841310ac2128681031e27cc0208c6d1a2605dc6a340d780a2003c00c80170401015602880410852107c02a80d700260044170852b164a366465382b11ba1035e33d868500a2035c27d804f00ea015401281a791a6003206bc04f00aa0094469842b0cf610a420f8bf7034e0b9c59280d70452021c0098a59242a07aa0d3cbf700aa1e8c214841f0de20b8434f86eb0d8a069c13c82a4834f01443d087a30d72082202ac0510f4610ac3428429083e04944bf805517ee073417382e1034e1a7c37586c5041337fc6f184c9193d07365fb8b25010a035a0d3c05517ee1a14214842b024a25fc10e8051009e02f402487a30f2e107c36886f10d26498c17086eb1116491c36288710fa6072c6d284c91b590156342842908560494028804f11a61e8c340867b083e105c27d850300ea1b1402a802d0a2a) (q (ReplayFast.packedGroup 6 0x19ec33991270c321c0c2b95119913a37548938dcb025e34aa6d4c6fd1b512d86892880e8f9f2d843d187a10f9d3dae44e8f6b224e03e40f651179c2e04bc6a7510d825e34fa7b5c89d1e3303e470f4f0f8df62d8a381c7030df20122786c077078e0ab26d4c76916b93426253861896b338342b28e1c96af2d2c70985671a252d2e2b285711a1114b63d18b5916ae1bec5a543ab8852109420f84171b523682116c7a3089608b429683aa9ceb08dc0098d23093138ae017827a9bfb19cc20b8def81e203d46dbc071041d36a61798cc29b4700ac49845538f46154a6cec2af051d365e010833b049535a626086f097f709a459d4b67915e1e8c20f84170dfa1d9c4238b6717f52cbe5a98b55083e105c3b48767165e2d345b3c3c9037200325b0c44b0f461e845b086fb16cd358637d8b428e9b1d3421f416f8f461a1433d8429083e05ba6aec2e10de1154e583855315bd2c1e22587a3160e1bf45854d538d8a01bc27584ba9a8f1b1459ec4330d212cee013825680cf1e8c033844b16761bec59e4d378d3e1a42699c4310019349e36284ba9a471a4c3f94d11872e1d820f3c1e703d60f8c0b04d0387be07aa67bc6370c3d33be010845699bb0f941734cd38d16120c23585d90d6d333e195871699972a6c0ca8a3c997f00bc12d4cb38bba17542324c9b88de1aea64bc0f701de3226194812498df3de40938f1898db34fc69e842c97cb15845f24c6b86c20d0a634c6150abd31960968f78979b131c5e64c5f886a4872629c4352429313e10780f6988f0f84192842c9887326c64c842c988317a42514c3f86c6092a61ec5650e5530d626684c71ce930c61ad83be985f0cc438b4c2d800a1a42615d1850bf1309e29f8468984b24c42904c2384d6095a60fc3630681307642488332229306e00c9116982f0ad40464c138d3209e424386ba981300bc0168ebc96932d244284c07805e00b47654b2d891e2cb205dcf0f024e3daa05bc0bb000602da602c55d0ab6169c3044bfd849a1afa5facfef025a3e625f8c3970ebd2f962f4855c97c316042ae4bd188de09745f547a78f4e1fda5e7d003025a3ed25e6c4a3178f17a42ae856108812f1623f84830c12157c2ae85ad0b021a225e1c69708f6115a5e0c6150ab92ef60938f0c975f160c2ae4bad8b0e156c2ae84550b4e11dc3044bab901e28ce3fd884f087a28cc2504ba99ef62e9e0938f1a973b0e843af46098bfe18243444b9b8bae156a5ccc01b08ad2e5e2bf855c972b16142ad45558aaa11025c8c10f01612e3e2a2871697130f144ae4b858a7e1c5a5c0c5d90b712dfe0978eac96ef04bc7cc4b7584de095a5b4c1bd0442077434447c98f92203a5b2c02f16452d4621e808d0f8220ea5a4c7ab051d2ce623b8468966f11ec2344b33825e3dea596c01511652c9629d8456964711ec2354b1f8d761adc1d08b038bb21d7a579c12f1ecd2b6e8ad828e95af10bc34b869095a344a42504acd865a09ea55dc1db00452ae61598a40954b444c147489b898e1284282846908de226a550c4990ce216e254ec26904850efe1d98342876f0edc1df49678d4a259a53ac54702450efe1df842c86d30da41254a73874a0a4252cc26504ad29561fe8212949f1334523c0fb0119290e0978fa894830a44119889f874a227a51fc7bf101d28b612d825905da09745164a3388de14142344a2d851e28968ad822e93e71fe440789f2941b44dc25049f3845e0a3c4f8c25d05da095a4f6c06b00362796217800c8ccb10bc33249e3826225ee0978f5a92df1a94010845a92db0f141a149678042092a4aec06b03ae070249ac47d0052017a460c4cd094122d600c921c91530e441bf48a7825e3e0244fc3470685225e1a382329127075c00b8162845b17a41164707843246822b7c7070add015e217805680a3086c028488f8f36310243fc79b24b90b0e3cd82c290cf01c48f2481b80f2206a022c39f00890aee00882ba8f5b00543d6410984360422108c79b042120c610c89f090470e648d5479d8f4246f23a8c79d0ea11d3e3ce874e83a708640e941d1843207420e7c219039d075610c81d48f2b1e643ca410b843a042a083c21d020d1c363cf870c8307086c0c1417f843605fa3c5c79b0f151e363cd878c904320c441047eb90621faa3e0c8230f811efe43387be90b7227c42d4863916a218a429c8b510a52186460886090ef21fc4494873912e21da3dec8970f791ee645487b890df229c447466b90e619aa435c86f0cd521a6435866a905b21a4335440d905a1032415c82b081924ce3d087a30d2a1ada498c42f2295080e10b8202840b085c1024207842e081a130c65d04c10a9632b82a491a71e848e3425f844a097a3dac01b0f69013e111804e91a3008489141cd885e0732114c3dd0451035e1e980d6836710bc0d941cb843a072a467c79f24c52336217929a919710bc8f548b98442483a45bc019230122ce21791c486cf00741b348af889645e2092c2250249047e112811e8247089409141e9844207a222bc42f08ad0486112812083cf08840f341eb844207aa25dc4330975084e10f8212841f087c10747198f461c6238bc7a30e2d1c563d1871488ab10bc22a445b885e116a2adc4350ab5156621a855888a710bc229446b886211aa233c43108cd11a621884688abb10d42ae44b7886612da25fc433097d) (ReplayFast.packedGroup 6 0x11a23c7c69b0d211e0e3bb8775078a186a116c6c309b21a1433d8673045a1dd427d861b078e217a386c69d0d211bfe5a484a08adf15bc02c464f89b2486c3f942a1913a10c436384d900b21e8c34286810cf60a8414a86f10dda111424c84fb005246c2318c6c70d21189e3638d368ae7016417687a3051e0a4c15786ff0c9e1bc22b7c429082e0c1a298c2b1051d14b640f8e1e89b3351c3498e1f103e36d2204cbeb1b350eae3d98292874f205440643518852105c016802f061908b602c87a30de20a543bb4059913a01643498e1f03db449c0f6416f903e36c202cc0590d8a1dec44e40e1805211aa06bc0290f6101663d1889d0862016436386910d3a1a1433d816f09f61bc434983510ce6107c06b83a700ee0a6c03981eb0eee0384290822d0c4e38821d3c425085200bc12b828510da06d6017825708621a443428673036a217429041b588624914234416f8d8e0b4403682a8828704ac68640d7913a10c402c86c70d221a4c6da40918dee2d3a033c50919b1016644e84310d0a1a0433d8673085210947b581b500ce1b0c02c8091028609ec69186910d36164c06b8521075614b45ac8de281af06d444e8f6b00ce1b0c3bb87750cf619cc048861b036e05bc0358431005a03b406b921c8287019c36187750cf619cc048861b1ed606d40b7889d086200a4421409180b2227402dd1271b75016603386c30eea1ddc7b581b502de227421887a30d0a19ec3398429084a105c0178cbf04ae1a443498285001e487430d91270676003410780690a4211a42368cd900b601642ab8161012215bc68b8353081226e42968143164d019e0338311913a38bc8939116836b019c44e84310d3e1a443618e21248e36f206eca250521019e3b2889d0f461a1433d8673082e019c1d380dd005a00bc29080e904260eac0da86fb0ade2d8c6728767224e18645ad41b58eca19ec339882716a6449c3b38619169903761d380670eca227421886850ce606d4290831108960eac5b3881f01b90c4644e80670d0a19cc1d381b50a42136407487650f4619ec18886fb16c61d9c5ad8619036e449c2b78ce4862322743428673074e06d429084690eca3dac2188b2f104e1fcc4e4837d062113663b2867b0ce6136429886fb0c4e209c89386188a631e8c3c744d988961bf442343a780ce1d943d1841f082e0f2407083890dfe1d9c5dd86fd16690e263ec86fd1b522cc20dacf6b113a10c43d08071001a035c07880dd224e27243a0837d08ba1f6c21484250ff903766a580dd002e1e0a0bac2af1ad103767b5816f0fe605d470f40d78d0a10a41c440678eca3dac44e86850852107c20b80dd0792019c06b802d18a606d41c4c38902de004c09243898f460e9a0dac765082e107c06e83c9113a3dac03380d7005a314c038912708621a0433d80ed01e206dc2af855d08ba06d45c6859d228e04140b741b5913a10c4340867b22ae16744998e1e81af449c3b28417083e0f2434286730a42084c06b833b197e03a40488cc281d310c434284290242048c40e806b1005035e339841704261a14214842506820dfc017825708d2339404880590245024604887f116a90246225883e80cf1d9420b841f01ba0f2444e87a10d0a1a043398429084a06d419d8091005a00a4017852104264654091837f07561d045aa8a77137624dc23080c100ce00dc62540918cf619cc30c804100923dac44e84310da21e8c3d08681012202f4038800d0ae611ac3f9807f020a165439b84d9014202ac07480d70e1a233c3348971128225f448481450712223a06bc88b1106060492b81cb12e2035c4a044d980fe010402486d10f461bc417a809f0c6214c4074870d1116060442b81cb09b22d5c4b847f38f461a14340867b09f605bc73a86f08ae722742188071001a1a043398429084a16e41be857308ba1fcc3fec019001e09ec69181ec8fe73dac3edc16f02ea07b22b9c89d086201c40068685085211a46fe8311009a0492048c0411ed6227434286810cf619cc29087cf08d211b42dc837d07560c445af8b2916aa13ec048872105ea12747024405a4ae21a20dac6730f421a043a185b90eca105c20f80dd07920d043d08743113a32fc7b584310f461a1433d81b5005a11ac1888071001a13ec0b7823f0de10c462188429084a01ac006921b0032003c349827b0fe506d633d87650ce618641d58b5f1c1217bc70a40dd868a44643b28f6b113a10c43d186850d0219ec3399123102200bc12b80dd0c3216e42368521080a01c41a1800d03820c440da44058cf61d9433986190fb62ee41d48d7c81bb204444e802f04ae44647b584310f461a143398417068606d406e80e1041e15cc22586270a4201a4076800d074f027c05086f081bb3dac44e802f04ae06d43d18c5f01ba0c4605480ab0de103767b5889d005e095c0da806b0ce6105c0e081bb01ba084a0dac7a30d0a19ec27d91b70de1037633d87650ce6187c0c8889d005e095c0248f6b08621b443d08425083e02f4629823b02de01fc08287fd06da1a6c399855708da44dc06e81ab074e0c444ba88cf036a072a1d3c04100921e845df8a5712fa0e9c43f4311808201242e28311080a0e3c4c888eb10ff18d40e988cf16d61f9a188c425083e0db438e8041009221fc188890911422dac467513780e206ec04e80ec90232044891c765113a)))) (q (q (ReplayFast.packedGroup 6 0x363c15e8b1c8b871a5c0168a24888b063402c86850cf613fc27c807f0d2e295a1a8c067113a15cc3ef818d00b21e8c3d086850cf6170c27c87d310521a9c35f89e514ee2a345e9845f1c521e0471783511b7611146ea4a8d831a4a1253bc7a30f421a0433d8741224e11742c98c0117a62fe4263871f1bcd27963698685031a19ec02c84f90dee0bd2414c6951c3e1c7441449c9950a0b8a3e9c89d0ae606343e987831c161e0470286951bfd1f4e0c68e088b87063434b8dff0ae6019c34b86a11c3a1e047108351150a3732222c7fd04ad0d4634587030b85019e44e85730a0a279428489c90d2e0d4403387d319b21114327406786a22724350869713ca141444e857300ce00b42348445089224c470e8c9f099a24ca033c9c90d2e019c4f2435193921a5c4f285090896141444e85730f4601044b886fb06a211a42228bef099a295e66c8a259262327a4e4c685031a19ec02c84f90ae6272451249e593ca2896380804093cb06344f286971bfd27962b9818d00b21a1433d84f9139327243e9c6fb0fa52726380804893771e8c02086fb163915ce02c85731be925f640f8e248ae701642b98e2492eb00bc12c457380b215ca3efc6990fbe387c34c81ec8f071a2c0c691270f0524ce3d187a117da1c7c5ed47ed80d6075c05c47b7885210940148e2a8f5338941598d9a831b1ea40c6816f1c291ea63db87a9055e1fb4346868b221a1a5434c89330f02366415982bd1ba2329c44e807b055204ac1a892831a2524ce33d910d0d2a1a040c686970b261e8c3d080410e061bdc3808b631822300c8a687410e8625d46fb893308ba2ff24bac565103e36924b8c0410f463c3c5a94829903e24ca3d4c8290f5206340b747a99052207c3d4493790e61b72499cdb50d2a36e2414c7b70fda063441488551c2a1e8c340867b126638a43c08e1f0d2e37a42c985650dee304242ac0490da60102414ce15105224cc71448298f021b7c43d87fb1c3e1a5c8ac8de8902f215402047b7902e20a43db8e2e9053205c0c68e15026204bc68f4817831a207c3d4816e8fdb01646a18059031a04bc70847b78d161fb20c6c8290d16205c44e8515031a1edc414889d0a2a063402c89371283350c0968d70926f20a444e8515031a449c6728673082e084c3d18d4b1afa07c449b8e290f02010437b8ab6831b1a2c0c6842a926f227489389338d2a387a215c0790c2612f20c6c6850cf6016441484a70aba1134281855f09561a342158673082e084c0c681bd015648d48ff47c985261f2406648cf85662faa447c767151920a6345868d10362274893882891170c2c2a9488380f60aaa43fc0a1024921b603d82ac90bb1b5c36a8ba490af140c25e47df8d3237ca14bc6850852105c18586730a420a5c258c7030fd10a5e342867b00b213e42608429082e0c2c3398521083e154c17184b10dfe0a5c6e644b18fbe0bcc9238dcc87970164342867b0852107c17384ff09621fa41e582f31919211e2c3855a907f31f4413c12718f11e0e33d86730f052076017846a8d1f0b2c347481180b210a420f833b001a092c03482e6900748f44018d87056a3212401c2b3057a32323fec6850ce60bfc29047f38cf6107c034807103d5038e342867301c614823d6c01f08ad116600984588e9b04142ca470d9c5e46bc6ea46678852109433346ed9c16131c6f5466788d200a45eb464f805a11a22dac0590d0a19ec8f08453003613fa2d2c5a51ac9086610c83d5010e2df2067c0cf0cd515ce89392228adf10a421285b489b300a43d6405980b215bc40f85731c3d016602c889c82eb1a7431840598d0a05d426c86730a42016417f85731b69170e3ba87770bd20e948b5417582ea11bc02c835108d115ce0ba846f0b850fc69238306845b0d341184175845a05d414bc0f9113905d6116869d0f4205d41f88e0d0e6616440a14175845a1a7402c87a31c3a05d42b986c7052e1bb22b9ce1d02ea01642148417061601c433341759be605d4386822c82eb13646ff822d085e01646e692170ae614140ba87f7001a008400d801f1b2a327c68685cb8562484a2b9c059242e08b43d18429083e11a42b980212436111c6ae457393ca08b602c8429082e08b42b98dcd0b96485c3a6850508d20c2c32787f300d234ca3f9c4d91bfe378c02c82ed0f461a1433d8c9f09f613243788bab1b391d363a684d90ae637fc1168dcd02ea20dc2e58de31c3e449c5ac843e8e9b13642b98dff045a37340ba88371bc61e8434d874c8ccf35b40968d3e82eb016417687a32226213414781750941172e6f985738b9613043d087a30d261ae402c822d0ade09342b987431bd115ce3d087a30d261ae402c856f049a491c12e84d90cce0abc37686c30e8610f441b9113109a38bc70485731ba9199e02c82ed0cce45bc147466797d6361a2e5c7a10f461a4c35c8059045a15bc126924704ba1bc415787431baa0164176828f100e450c1178d9a845b13643d186850cf61b1c11686930cce1bb2116c5cb045a38722e5c6c709b21e8c342867b0d36172c333c6eb05430b4427d422d9c3e1c746f184d91bfe1b1c44e86810cf6449c3338e0d16b208b42c98e210bde303c6068bc90ed20a845d8470d8d8e2274218870c8fe32d5c6f387db969637842b48cfe8ccf2274893867b0ce61864333861a8fb3049c68d47b38a42) (q (ReplayFast.packedGroup 6 0x50c92386850cf6016444e80f909f2019c3d187a10d6e11bc35c825d0eca19cc214841f047208b4171824f0c32449c9428de9119e3752127c7a309862bec58b86d3162908b611c8143248e1a1433d8059113a03e427c822d03da207c94241ed8f460bd40f6824f17ce0a5437e8b40845b222c03387a30f42050c35b846f0d72097444e80f90eca024433d86730c3208b489384cd081237a2445c2390d0a19ec02c889d028603e427c82bd045a130a11cc6850cf6016444e814301f213e43d180910bde222c89389330471222e342867b00b222740a180f909f21e8c942823985ea1d9c37b8bee845b19ec44e814301f2019c3d187a10d6e11bc35c825d0eca10c43e986730c3e186403b9127001a4a146f48cab002e10f468b883b22c208c41168347047238a2261c2af0f46443c0f642c3a44e089c04880591c2217bc33d87650ce6186444e814301f2379434284f90f461a0471185930aca2f646078c0d18161324261818d0ed20b0c00c8bb1161a0b2c450423980ce204a0a1c89d047238344f2888b002e050a445c88b1b9a227421889e500da293252bc89d086229363e9800c944b1f4c0368d331139279633d87650ce6186402c92411c320164342867b09fe02443d18c9f099a0bd437b8be69267016470884c71bc1228644e84310fa6107c20b921d0791222e3b2889d00b20a1c218806723b120f60078c5e90530ea4149481980b238643e98091098e13345128de28ffb0bb437f47df92621f4e44e80670f461e8401787d31032118435b8db48fa700bc6dd47b78f462d4c37f86d3169d1ea602c87a88f07016471282b51955024644e8dff0d0a19ec02c80f909f2019c3d187a10d6e1ae46d68e030e0638243a18741049a11748ba870101211d3e3658f0c8e9b1e8c0248b630ece2d6a055c0590d0a19ec05584fe8ddb2edc0ca8a4c8db72274218867b083e07ac1c181e88ccf01dc0e145ed8c3e15722e7c5f5075245aa296c0590dda389a28fc5c317d9124e6e08425083e10a420b8cfb00b2373c3d186810cf6372c2ca856715f211165ef83218daa2f6a127c2f517d21da42f6423d832e298a0f6c7a3064106362148425083e105c0c684cd1922131c0c6c0591bca132465140678d021a140c680670d5a093c352849904d2105c11e8425159e063403386810d5a1a1412786a503da124a127c18d00ce1ab42964239a24e387a0dac06d01690636033818d0d1a10a421281b5049e08e444e87b70cce09ec40f8e08849f093c44e818d036a019c34586850ce6147c2e787b7088a11a22e7c18d1b59147e0c6851e849f06340da824f0a3f1a646ff424f831a06d41278dc686a31a143398429082e1484445424f80b206340da8e031b1e0acc033825d045e1fdc8898703051d06d6033818d00b21a1433d86730852107c20b81b50d2e1a6427c85cf05c60d440038001158a1edc05a851b1006154c127830686a306d434c85cf0ae61a54033825d0db6131c44e84690a0a147c6cc8351045e128442787f88a3f131c34c841f085201641718685031a19ec34b84f9062e1a140c686730a4219ec02c869709f20bd434c841f08520b8c03387a1082e200c034851f0dfa1b548bb830701d6037c1268a9b016e02d43a18b8b028e2b244f046db836a1a6420f842900b2173c17185730d0a063433d869709f21a5421284171b16370415983171bb62154212841f0852105c6c582b31bce1e8c3a686f71639173e2b981b50d321a5c0c680670d161a14339889d0f6e11a429080730b9e0aa417f8da50d2a36e4342818d0cf6016434b84f9098e0bd437b851e8b9f06d434c8067113a1edc23485730d1a10a421282af0cce173c13d466780b2107c21482eb001e49ca2e7c89d0d0a063433d80590d2e13e434a825d0ffa199c2e78de68ccf1a6434b86670e06109420f8429082e362c11787f710e61a140c6867b00b213e48ba84710e9a1bdc36d474d8f022a343c18dea8ccf1a140c6867b00b21a5c27c85cf898e11c228fc685031a19ec02c869709f21a6434a868d0f46109420f852f17de24cc8ab836c88e30bd43d187030dee2d0a18bc2f50f461bdc57e41b5836a016470c41b58b9e1a8c3508d951bc6173c3518685031a19ec02c86a109f2131c3d081b50e6e0d1c17a806704ba08c43fb88730dee0c5c15786dc836b173c35086a3036a15842638685031a19ec02c84f90cce0c5a0dac42500ce10a4142827d004e1a3402c86810cf6107c17182eb036a003c62f874c862f019c214842504fa0a140c680590f461a14339841708e22bf4401800f0a3e1484185831708962d0a333c685031a19ec02c85cf0d4213e426382f50df62b4488a45cf80ce063402c86850cf614b435291a9047a386470e8de3098e0bd437b852e8b871e845f986d515fd14be3d187a117de2fb43908b708a5b019c21484250a5a09f2238c067031a1a2c3428673113a199c222c5210ffa0e3603982a886a3016471182b31ba106d60338429084a09f4142818d0d16227403686670ffa06d2033c35100821bdc1a88067113a15cc0c687a30f421a143398c2918062b2c290838d017a00b42e1874108ba1afc5e585cf1bfe1d3c450883d08e211145f744718a5e131c23845c38d0a063433987a306a2019c6018521113a15cc3ef802d017a063402c87a30852107c2228bef151a170c03f84cd05d6) (ReplayFast.packedGroup 6 0x32bc6cf82bd0dbd07b6067805b113a10c43e9801722ca07b46578d9f057a2c02081c6850cf6016427c80a70ce6105c107821300e2227421887d30122040c00b916503da063458082f59006085e36583c70555040e340842503161a1433d805909f2029c3398417041e019c3d187a10852040c4f081ff0032004c0928965042e2dcc11f823b16021ae40408c9e842f019c340867b068e04fc4098d130b3a1c8c5ef41ff92da019c3d086810cf6109420f836d02861f32081c681084a062c067809100b21e8c214841f098e063467f8019001e31740bb89eb0dae27244d940a9814e19cc20b820f042601c4067889d08621f4c04880590d0a1a0433d8425015213e451e84c7031a0414006818b19fe003c4c7817718b902a60538673082e083c10980710f46294c067889d08621f4c02c800d0296202c51e86d71431029e3398417041e084c03880cf00b21e8c05383d307ae0f640ff8a570152052c081880b141e1b4c50b410380b60164214841f042e040c29681c1141e28a411f83c105c5085e03387a10d0219ec39a873302b20c82053c673082e083c1098071014a227421880670f421a0433d8425014e295c0a581ff0152085c8d787350e6605640c582f50643050c2ca42f580b21a1421480f91016006c00a856f004204944018a0711de49444c142178e3a016c44e8103042e0b0e07c8e20842f0644067805b0f461a0433d852d1bd628ec51c86d50c8e18a4507878b116221842fc855103da346c2ca8567146d07b644e84310fa60164214841f002e4594175410380b6227433d867303da1862054c673082e084c107807114ae052c067805b0fa61e8c33d841f028e040c0d481ab04a21de4498800f0152346c2968c7102ee277c36a89b083ff19cc20b820f03fa07fc0d481ab0ef107fe0fe8673082e084c107807114ae052c0ff871f042e049c6894217819e227421887d301220164214841f002e459400f818d05d6329c6cc82bd141d07fe067809100b21e8c214841f03fe085c00b801f031a0bac51d86d5141d085e04881ff084a107c1b6896c82971f4c02c86850cf6052c27f41ff803200848a3818d146d07f602d889d03aa07b68938e2e83ab016c0978e16814f19cc20b820f042601c444e84310fa61a042148425083e029c8da87b10315029e31a8673082e083c0c8821300e2033c02d809100b21e8c342867b0852107c05384ff03aa1c7c3c588bb0aee07440e98141028a13344ef89bf0daa26c410b82ea83ab19cc20b820f042602f403880a703aa0164342867b09fe0244033868103da07fc0fe8021102606342ce8b6f24fa2762116c72116dd07fe0f68673082e083c10980bd00e2029c0ea81fe842f08fc52b41ff80ce1e8c3d081ff0476049c35c8d0c83ff19cc20b820f042607f60388a5683db19cc20b820f042602f403880a703aa0164342867b09fe18d40c880cf00b610a420f82eb03da1e2c45d8577024e07420f6c7a3084a107c38e872106da07b457286d916e107b636986d515c5075602c86850cf613fc31a81c50322016c44e84310fa60244214841f026645940e882eb0fce15dc95788bb0f161c7c39081d503da056c008801f024a063449e852f15c602040e541ed913a10c43e9915683ab0164342867b09fe033c04880670f4623340c6832115f1029e31a8673082e083c0c8805b113a10c43e9807f03a615dc45d878b0e3a1c7c3908105014d052e49884f8814f19cc20b820f042601c406787a30d0219ec212841f014e295c00d80190b3a0db45b786d316f1029e342867b00b2052a052c673082e029c052821300b21a1433d80cf047213fc0a5c7df09f1029e342867b00b2033c11c84f909fe006c03f804900821b5402d889d08621f4c03386810852109420f8417236a062c23e81330b6a052c0a880a707b218d40ea857711761e2c390927915cd029e93c8a1a814b0164342867b019e08e427f807f0092010436a805b0f2e07b4052822d134626444da821707b218d40e980a70fce15dc8c588eb255e22ec191853903961e2c0fe81ff081a1d2c434422d814a07b402c86850cf6033c11c84ff09f2012402086d500b6059421b807f14da281405383d90c6a24640e984750aee2a4445d84430f161c7c55440af83a6072c95787e6814b1a1433d8059019e08e427c843709fe01fc02480410daa22743e980670f42026405780a514da26d4496816d08ea2c4c57a845d08861ccc58580ef161e030438f8ce083db07b444e91270d0a19ec02c80cf04723c6427c41ed82622274342867b00b2033c11c84f901f23832067c05b00b2389c0678e111282050e30a83c50ef1033e02c922080b7016402d897d113a050c02c805b00ce1e8c3d086b7090e1ae4214842504f6389402d889d224e0b0a02dc6850cf6016444e814301f213e403387a30f421adc2438429084a1ae43b280910ce6105c11c822d04f6016c942818d224e006430c89330bde093c165830711420e2202dc22d0d0a19ec02c889d028603e427c87650ce6033c0f6805b0c31033e11686850cf6016444e814301f213e411c87930f22019c3d187a10d6e02443cb8429082e17ac2fa876717de2fcc37e870b0df62d1c5ea830d01d6117405e8a9b17c6085c10385c5019d07b611c87a30852105c5f381ed0dfa0c1c5a0422d8286491c116881f1b3508e642a82f4845b))) (q (q (ReplayFast.packedGroup 6 0x107c02c86d916360b9c17180190122132c26684c510aa1f4c3cb817702f6067455a86530cd61fac418800d03aa1fcc528419d913a10c40fe87a101261e8c05380cf0da60524214841f00b21b6458d82e70122131c3e98673082e083c0ce810519fd07c632983f323f1040e3d187a113d21b4c4f740a78d0a19ec02c80a709f213fc08187d303db24c40eac093113a10c403386850ce610a420b85210f9e46bc18541af8a120a5a0cec673082e24c410940a7819e08e404880930f461e845f68bf30daa029c0818a85033a068e37d86fd0dfd06763d187a117da08e421484170dfa37341f88b448207024c06780590f461e84342867b020613e411c86f717d9040e02d82c31139029e04980a70d0a19ec02c810309f222743e9819d08d21f4c34286731849067644e86850cf6016408184f90126029c0ce81a308ba1f4c214841712620c2c3e741a3913a1f4c3428673184a11b20cec6850cf6016427c801b1449040e04980cf00b6227403380590f461e84214841f17da2fcc2e186d505c62a146cf81030d721adc07c825d08de2fac6f5410380b6107c2148059019e024c3d187a117da170c57482e2814f033c02c87a30f421a1433d8429083e13fc175851e8127227402c86850d0219ec21484250126040c07c801f1016006c00a8021014e062c27f8125033a068c4018a85019e016c65782bd1b3d068e4d8892324a22afa0cec0930206006c00f8091019e13344134103819e0244081881f033a131c6d2419d8206207c44e912703aa2a142148417060e1a1433d805909f211c2081c09300b638bc54281030d0a19ec02c84f902df016c44e843100ce0164214841f0e1a05bc00c82e70f060c5a0b7c0590852107c17187a9062d040e94280ce814f03e42b740938126295a052ca39152e06545d040978c2a06f2049c0a5014e025c049810301c601c45428429083e016417380cf0d0a19cc20b8521061605bc63a8351056a331a0b7c0cf012214241e540e38852107c02c8a8505ce1a1433d84ff019e0244033867301c61de430d816f033a06340d7845a833b1e8c0ce81a3035b21745d141a38f46332c36a8a99032a28ea0cecaed141e0654531416f913a449c6be40e3950a01f4214841f00b20b9c342867b09fe033c44e843100ce1a043398417074a1a443b9824f033a05bc18380e3103e16e42ae8d7d0852107c02c82e70d0a19ec27f81a3035e06b20d1c429083e016417386850cf613fc06780910f46068c36c86d7093a300a0d1c7a3057e2a640cb8a3a82df10a420f805905ce033c342867b09fe093c1d2889d0122068c0f685f1224e05ba0f6c429083e016417380cf0d0a19ec27f824f113a10c43e9809100ce1a043398425082e16e42ae81ed191a3684266825b035a204440141ed8ce61a042dc8429083e016417386850cf613fc44e84310fa6019c0d781ad100614ac408825a835f033c04884cd031a161c41f41ad847a283a0d1c0590d0a19ec27f80cf0122356426a8c81056a0e248cc419d8852107c02c82e7019e1a1433d84ff049e22743e980910f4211b42af87410a0a38542f88d5909aa320415a91988293019c8d7410380b21a1433d84ff019e016c04887a30ce6040c6c0861f08a205240398ce703e227ec54b8a991536067436a8a870536298a0a4c05b195e016404884510cf619cc30f8d810d0a13fc0678429083e105c1738dd70792093c15a814703462bb20a3c9f514ce0674530409380d210a420b806d06161a14339852100d6029c05280cf012201640a382af128a1c041a9814903e2024c6ac86fd0f6d0526661924719b1051e214841706161a143398521019e227404880590cf6154c0a383210a12052427c41478852105c18586850ce6148425880ce812f029c05280cf113a1f4c03380590d0a19ec3398429083e105c0a38a570fe606b445c81af0132025c03681e90c36148418581ed08da155c466855306420bd4446432188962b741c441ad8fe6029c0528091019e1f4c33d8429083e105c3bc81ad03d207ac36d8099012e093c18581ed0be20c8424e83898f46112c6b043218d0a19cc29080cf064207c417a8a6486431a14339852100b2335c8c4888c85eb07c404986d5154507b6214841706161a143398521019e024465d8d590a120bcc3f48552828f19ec20f814703d607b404b8a5683db19ec0a3841f03d6016c6c080a7019e07b417a8a5700d2026467381f114d61b5c54d42f583da19ec0a3841f03d6016c6c080a7019e1b4c36a8a5700d2026467381f114c507b633d8147083e07ac02d8d81014e033c3d18a5700d2026467381f1156e2a6436c8a68828f029c52b8103819e016c04880590d0a19ec214841f00ee01ac0388dd705ce13fc0908451195e339c055c2b514c6248c054c0c1017e1bfa053c89d08621f4c33984170426083c03880a7015206a40d58779001a016c33d841f0156051c081852d03da27841288d1b02ee003c63841038cf6107c00f801b04a102a60538673082e083c1098071113a10c43e98059015203e4081800d1262202c01082f5029620645804103815219cc20b820f042601c444e84310fa6221c02d87d8815302a43398417041e084c0388a570d0a19ec02c84f9014e19cc20b820f042601c4067805b0d021094081852d1bd607b40c58d1b13c205040bb844118e220dc007801310e6) (ReplayFast.packedGroup 6 0xbc234470b8a921c6237dc01304d21bea381c63d01f11bee12383e104911bde13582470db7000412c46d9805e11b236bc07b09751b4e13482588a0314ec29044fd8a0219e427e46ad80262a72344c7430e8e17643b146858cae196c2af46818c22157a33dc2ad07ba0aa2339c2751675191e2eb818e8c3714242524609805e095c2e182ac8bd7138423c80f88b8b01ec366802f10da095c2e1c2a907ea16d61c9852a8b4b0ab429582a88ae70ff432e82128adf142425285538f8a0332297c3f9042514b636688828a570cb41ee80e88a3f09ac35e4475805611d226acd2118a212ce1128223004e004c25944c3843e08841e081ba896709a402e44b1844a087c23a4493803a0884111919a88eb0bfc0764471803e0572228c22104460572225c4450a7e1c6428d830f066e197c07644458a7e0cac38c420d8cba083221dc5d5085b196c07c44298c2212f2212c4c70941107e1fc8659036e083a0f4c3e503d10e36092811f06520e3220bc0750d9212f2204c73f17e10fc62ec876087af16e42c4818a87a70f841e5c3dd06850ede1d0879c858318d492b918b23a21e340e983a905810e2607a80f10cba0ff46db437789c6349a1a9c6ad0d210d46370871683c30784190c01702b50c5e15a8c17147e0a3a188c5e70ec50bd64d38ac302822822164c69904890b0e308855c857f13d45cc429d80da0aa41fb82aa853718fc2ae42978c7218f42ae424f817202cc1978122847b19dc0f182398b0608d60b1815d07364652116c6c3235908ae139837704b101060208c46843701045d641ff80822f120fec04116d107b60208c0483ab010430441af80820eda0c7c04105390636020818e82df01048ee414b8082208a0a4c04123e903e6020868881d3010421640918e321c54195805b85920aa2020c05b00821b2404840e38dda2ac2033c1971461010602d843300ce1ebc02040cf846a0d02020c0410ae502ae3d3823280b31fec44a4049868e1caa020c05b0866019c3488311015601043c0876700921b5402d823909522154071805900ce1e8440f8e290e661cd42b08347019d016602c8429083e105c183855305c6489c6dc40e380ce1e8c3d08dd11b9a1ccc39a86b70ac20d1c23784431b8210ec9138d86808301043d18429082e1c0c07183070dee2d8a071c7030622010405585e900b61e8c34086730852105c071881f01d21d3460c830b0b7a145438087d681c71c0c18880ab0bd210a420b80e90e9a0c2c015859f0f421d04071846d1bf503a637b804081c71e842cf87410622016c21484170e9a0c2c28a8dfa81570c4402d843300ce1e8c21484170d22038c074881f060e02ac91380f9029212cc5ae86fd18410526457897081f30c443c08db8815710a420b80e9103e0c1c033805b08661a4488c8059083e0b8c05585530566360a074c31100ce016c219869101c6446402c87a10852107c0748d9b05c61ea40558b0701f21e043b48e29051a1cd440383470f4903e64dd8b0881d30c44071805b0f4610a420b92271c521e040748c21096622bc4b88307248e387a074c05b0852105c37e86fb1c3e491c1838b5309662d72071c05b00b210a420f84170092010411c86d5095212b45ff8b1908960b8c5af9227060e491c40b40cf80ce1e8c3d08e1f1bf636ec35c86b701f2491c12e846f1bd2366c3d4822a8157016c25484b3049d029e440843e8127145425f409180ce2cf202dc09300b6353c0498091019e038c05384c71a5d029e05580e9113a10c40538149224e05ba071c89d086202ac0748149019e08e4049809100b21e8c405801b0042200c63e8d2b099a038a074c0590d0a19ec27f801b09f1029e055809100ce1e84340867b0ce6029c00d801700321654074861b0296063439986810cf616543f88e131aea17c45ec418d8d0219ec2ca87a1084a107c38e87db06da2f7c1168bdc829703a405580a70036033c04885a5026224ca074c0ab014e006c00b801903fd029e05580590852107c07482eb003a029a074c0ab01d2033c44e843100ce052c0c682b5235e01644018021003a124a0c6c89d0862019c8d780cf0f462bf40c68238833b14143fe418d812602440d18d2a829702ac07480cf047202443d18a85191a038c20b8429084a107c62180590f461a0433d8803004200746488c790b2a159c22241038daa2f7a074c0cf113a0244266818d01f2327a071c1a315f902ae04980cf01222a1407180ab029606bc65b40e38126033c44e8091098e34bc07c8d3e8157024c52b8a851a56024434286730852105c0558069196e1484185850905e62cfa055c0cf047219cc20b8a57150a02ac107867b083e07ac07140ab812634ac067889d01220164342867b0ce610a420f841700d601c427f8c7d05ce084c0748cb7099a02aa053c09319d604ac69d4093819e227421880590f461e84214841f0126029c0fe81031852052436b8b2105ce0b8c00c8a570126040c3d0889d086207f40a48429083e016406780a70f4630a436b8b2105ce01a40ea410383fa033c0538093113a10c403380590f461e84214841f0da61b6458d814905ce1a44081911d03a9040e44e843103fa1e8404987a3014e033c36981490852107c02c86d916360b9c04884c70fa61a042129195020606740f68c5c833b086c44e843103fa1e8404987a3014e033c36981490852)) (q (ReplayFast.packedGroup 6 0x15242a186f0927b0ebc1a1493b856208ba3e6c8df0f9924ce17f8256925b18ec0f549198cba083a36bc6cd0dad2446197812491f317842c948eb89c612f246fc46b0a7a11b2468c4bd0a7612fa467c35b068522ee00a845491730ad4266803c81c311f4070489d878231aa446c56102c5220e1e0852c90b7004c45247e78c26157a3f2c34307220d123dcc4e509711c8e363869f0e4516d61fa824b0b6a492a3a8c47923c110ee29d82970abe10ec2ae474d8af222ca398c42f11a11c96007911a8e0f0ddc32b84bc8cd311ec34b86ba8aef09ac35d4575844a088420e86870cfa109c27c8563816e0f441714403857a08ba1e8c2250442006405943ab86c6492a1b8c225043e109c20a80f301de00ac183436f8d0e19f456b86910d26140a18cc225043e45c20e7c1cf1be10c56112821f05df00b428a80ee852b1e042b8834d0e55073e3098d5e82db005c05941398ea61cd201ed135094500ce3418225043e088433e8223110600cc00c8017007a23e446f89110272050409f89531276167439787310e3a25644ad838f0ba60f6431a816d0632255c0cb81d30fca474c3a8416d844a087c488822311be088447c8423083a109c20a895502da3484696888d04ba1af463641398066005c09c8ce8828b05fc1b891cc827300f4112821f1222088c0b288de807b00cc00b800f007a313409c803508460064213821f028a296c13d81cf04770df468a41cf843e29fc0b38ce8828b05946744139843e088411189871332064c1118221130e00cc00b803d1106000c10f8ced037a05143178138828b088c10f899913a20c644e9817319d104e601980170032108c20e822302721c741b689bd0e4a275209cc03d044608844c381cf0fce4abc3f2885b0fc2189409c85510066005c676821f1332000c2ba86630cd205141038403020d051610f8221037a184c68281bb074a17a41118999017e03048b584c319f104e60018221043e00cc00b803d19da06ec0de82231332261c4418cfd0d0619d4112867d1a0e16544e8862f0aca073c2bb88bb0476186409c8145017e030467c89b7139e0a5425380b684771d944ea83d90f15051601e82230442261c4418033002e1a0c33e859513a218bc0e7918b1a0e33f42b18003043e33b40dd83a5037a17a44cc8c37001e313410a86171a3204e405f81010756194c4344139843e088c4cc8145047500f6019803d027108ee111821f13321f8431282070ca6275a09cc223043e26641108987000604e40dd89cb032a08ea09cc0010032005c0078005027108ee0938d1c8273088c110898702720e94211841d084e088c4de836d0676049c690817904ba0a148f182310d2a0bb43fb869122260a8c1498d2882f309646924137824e34b201ec033001e220c01e8c5b02ee34b201ec135000600040198019001e00f401a821f044227e40b28c50807b00f42118221084e2234505827b02f209341a08347026e029a0bcc221043e27e411280ed143a02fc6248177196900f662b81771a4100ce4418423044a087c110841d084e1054647836f0e0e24444fc83d114b600cc09f888d14f208ec8dc4033844a087c3838911044227e4643803314fe0dbc1e88a5b049a29bc000800301da31cc18a8c770022311463d8179025a31fc01e81bb07820bbc645470786de059463d43d1844a088c12e803500ca31121b7c2210446261c64380330446270c1be8ca8828b0fcc4eb403d98ee00746198003043e088420e842718fe1c1c0dd83c107a20f5419d82e115c100ce643800106de00cc12e82588067088c63d889d190e220c647803304d2007411d8c4518ee05dc01e89bd0f7205143a6403398f600cc6228011115f049c63b488d828204fc05340339106323c20a8427084610748dc8c7b0066008c44687b902ce00f2446c22104461fd441a888c914315840af489d843e088c52d816b1351223621f8231111715841a3815e86331a0c33e83189107006c00f888198ee049c63d485d872a09623d1c5410f4521561cc839104b120fe00c82dd049503d61b080da81e703cc00380f490630ec4074482d8376209e31d82509047121c0148468903f0d04174c3db06890b96172841b05d120662648b508b7f108420c83910492090c34f82e68b7716fc33785ba902f0e4c193824d0505204e12d825906820d141fb832707320d7c07448118bba1754235480b805e188430f8657100716b423647fd8cda19e429047f385b60b5407442d985a60b6407447f18d8a34da3f4c0750a2a12ea3efc70b184e1c623edc02f0e1a11b42eb8498888b0cac222870b0e191f6632b85228faf09a400980270d32308c12484590fa709641fd839100811f3e35282488f9b126423547b7800208ec12b47a98552001c12b46db84d61a641ce83970db60922347c2cb0d1d1bbe166869f0ddd1a3e15482ab053a1a3a3d1c32901be04823d0c2cb059a140a3cec5e30bbe23423cbc6cd07f60fd443645f7905a21842fb47838d9a1b5c456846908da191e32a86468e3f151c092468f80320b2c347871f0f06092a3c9c7810e551e4603b82aa880b10143c54723800e000415582a9048e092c39183db0f211e0e1ed87828f230fdc3c1c32701d11dce32082508e9b20d421f474b8c7e0942391c24b0732091a390c7c110f91c7e16580190d1e0e6412547158abe15742ea85bc8e1b) (ReplayFast.packedGroup 6 0x19c028821f044206fc0248d571ade089420e86870cfa109c63f82e7056a04ec27f8955124504ee10f8221037e01440338049084e10741738d6f1aae31fc15a8225124224a407e876511de0f34315810b0c920fa424d81018bf6219441083ac81fb08946bf876b1255019e028821f044206fc0248d6f00ce130407e8d63027601bc0808c7f18aa134c6ad82091ad504ee26082250442107421384bd0d9235fc2b18d571ade0894110841d084e31fc1738083056a0bc450a876714310406037807518fe03ec65c40fd89820894110841d084e126c4aa80b701fa0b8a033c21f044206fc0288d6f0092355c03382b301ff354407ecd1d024e124c676406780a2087c11081bf0092355c0858d6f044a1a1c33e80fd01fe358c27f80a900fe32e4034806718aa009418c819d01d9019e6ab80a91972089410f8067094621443d581f1051d019e6ab8067015230ec32486df0dba18a4080406790f621f442787ab0942019c1474101842a0884111853903961f2c957862510d6080c103817b08020fa4057898481ff03f410f8221037e01446b780491aae042c61d8225042a1074213849b01fe0b9c04d87b51ab604f462a813b0c9207d465c80bf02020a3c40788070ff621d4220843d0aaa1b7c31685c90bed04ee028821f044206fc09e8c55044a0124213841d01fe0b9c3da8d5b01fa026c0568d57021604ec0fa8cb88277088411180bf051e203c3fd8441087a158401b815d131a04ec676413d843e08840df80510092109c20e80ff03f60b8a07fc43301fa087c11081bf00a201246ab810b0d0e19f42138415027a31fc28181f301fe0a641318cb9017e03ec0608ad318aa2bbc0be83048533088c4d78015088e315401b8aea83e7355c09e8c7f03e6098e03a81f5862a357a0f9c433084e105465c80bf01f6030456c8c55160a0c1400a817d8956200209ec225043e08843da806f1ab602c400c80171aa233b46af82ef197202fc147880f100e1fec8a18441027a08ca07fc10b0c920fa424d821f044206fc0288d6f0092355c07f8cb9040e1fbc431817d03e645f414741f380ea089410f81f185da0746076802b1aa905f6314876b0bf503fe028821f044206fc0248d57021635bc05f828f100e21d436f876b01fe1b246bf40ff843e08840df877d1afd03f6028821f044206fc0248d57021630ec10a841d084e088c0f88c7f05ce283c4d88afb15da18ac32483e9079a07cc6b181f50eca105c2fd8cb910ca218c07e80ff0fd6228c434817d03a107d66bf876b160107ce05482070fde462c09a81d083e3355c1128221083a109c05b82e307a201a40378cb90152358a024c21f044206fc0288263043e08840df8051009207cc0f8829903ea2fa43b68bf6853307d45d242638a6e35fa0fdc4b31aa907d653e87670ed22e82024c67d03e61a1c27c80490d42088427f801b044a01b4058821f037e01442178691053235e46aa8d5f06fa32fa024c2210d0e19f40f984ff09f2006c112806d01620abc10f81bf00a235bc45b8d5103e2088c6b985371afe1e0436f887d10f2458443b921319da11442b0804902b507ce10f8221037e0144219807b0d9a14b425e82af098207cc6b9821f044206fc0288d6f0efa35fc3c086df10fa458443d87fb0442088c6b586910d322b5c6a88d5b24261104676888b046507ce36684330d221a546b541f19ac635bc11282210982255426380b7116e255c6ad419985da03b20c0c50905e61bfa085c77900a2087c11081bf1afe042c0bfc17f0ed61da4559417f911e2a22085c21f044206fc0288d7f15622a2c3b68abc80cf0bb4112821f0a0a03cc0618cb880a3019c0d2805080cf014410f822100ce066c4fb4067834201460cc8687084e098c1118199139a019c5da831f044228bc112894d043e2a2410a86ed0646174c1c783d900a207ec0fc81f5081a060439e817e80a30f6431a85390646174c1c7882f0cd607dc0f988390396071c0284067863e066411189cd044228bc112894d043e2a240338683042a2644085838b070e2b1c5b686b117660fb429c865307e60edc3768b9f0c6a17440f843f3844627341108a2f043e2a2410a871d0e5e2ec4376862f0b9a101218fc1990d0e109c3cf82638e2e2eca085c19907e6264418f8223139a08845178225129a087c54480670d06108c10a841d084e10348f391cd0302060c92b87ff173e263c56380350f161d8c37686af0c6a08441318bb3044e14e436a810b15e201fc175498f83320fcc4c8831f00ce263a1f9c21f151208841f983ec932308840cc8a2f043e2a241ec86ec931f088c4e68221145e08944a6821f15121a0c10a840d23ce495c0c18b9f0f160eda0c1c73d030217440c1478b8e3a1bb431a878a863f08944a6831f06462b1c3588bb2930f1a0c10f838b070e297453d872f076d230e461879487d7087c11083eb07d925f63bc8e2c8a6f1b2c3be4183806e14dc0c181c7021506660cc821f044225c60cf8a0282ff072c0e3817e92cb292c0ca8aae92b7065431a8ab08e37087c1108223133e06544c646b18d0e109c358871a80cf087c11083ed12b2019c10f8a890442064c5174959843e08843b6876901c5019e10f82210ece019c5454957844a088420e842705c60bac036801b016525566b18c7f099a35ba4a9c32505d507a631d81e8928b0ec41a149418932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19261e182aa8c6b1e043b7462d846618ae36f88730fed18a61fd804083c7078c05c462587ea03a2200c4df0801188e28988028c430fd41fb8cbe8c1319e43fe87da8bf7169c408855a885b12fc468842c8bf319b4337859c8bef19e433f859c8bd7009c12c45d3804e20f22e8c3ff04251726111822102b5166622e85990b91173631e86390ab1172622e8b850d7d17162ad855f0c6e16722dfc5a7090620722daccb50b37049c658459986561afa2b1c6ab0e8514e6185825685bf0b7c16b80e88a6f072435f453386fa0d0228fcb7f1db50f661ec8eca8a1718dc31e84bc88eb11d477244d78ab6130c2ae44cb87860d0a262c12f1d65130e32a85bc88771844188843b097d12c62ef855a895718dc07c449d8052121c2354475825e3ac2223c3c1068510a62cd86770b31105e2d8855a881b29cc1a14409825e3aba202c2b322ba1f72200c4e901f10fce32384be87db04b475d43eba32a465c2ed846487d3056c8ce816287b304bc754421d825a32e20bdc21d02f50f5e1fa883087a3176c1eb42198c6608620fec06b03f90f3e35185b4879b11dc2f543b78c1232fa11ec0170479086e00f821a875b0e4c2df438f89c61c1a1c6c91107190e2e2e28cbe870f00ac49942818d8a23aa13fc281084209fa1a8c48d0e990c8e166872285df01d4177431f802e1fb218dc06f0f710c661ca818a862b0c941a843118d9210a2178c0270da50b0634c86f6857f01cc2584299856a0a3a10bc07308e9084634c851e840f0f043334205886a206a022c223008904ee366813a814b1a7c052420387fa24620fdc075062907d634f883e83e712cc3eb41f180ee130a0e9c5e3076d07461d18310839710bc3ce41c98bb210220d2c69d057d068e03b821683371b3443641838d4a33ba0bfc4330f5d051e1238003055504f62a08120827701ec25e410790aa0d02071c6230cda1882052c01905ba091a033c68308461a1c21382830db2125a024c0670092069402480670336019c024821f044206844fb4049844201245178067043e25c2024c0670346012407183eb0149038e10f8067034606543cd8ab08093089410f80670346065448b8323027a0124110831b028e1b9437088c50d21029610f8067034606541e6871b042a088405286630b9a174c2e88aa702762a3c4c383ed1146256446140a5843e019c0d181950e3601243688221014a0e041c78a8302760fb4071895b12b2084445888bf0f2a1934555873f12f90296112821f00ce068c0ca8917079a1c6c10a91e7081a060c052810702fe256c417417f80ce068c0ca821f151e02f410f80670346065433a82210d0e142c54f852308ba2aac32683ec820f08540d183cd23ce029445188bd044a087c0338195122e012436881070cc2038c0bf878c814b089410f80670346065448b83cd00921b4411085330a72029409e86e701c6051c04082c0820f20ac41792af0392041a0d1c067043e064c544417b8a66020c434885309ad04f610f822114920654556413b80ce04ec5da40e380ce087c11080e28277087c110896482170894110892901062852080c225043e2a7c4b580bf169903f62d8855e80cf087c11081bf1aaa087c11081bf068a0df46bc4051886a1a42024c687044204ec11280fd055e087c0df80511ade01246ab82b31aa20064058806f00d219d40808521044203f4157813b044a087c0df80511ade01246ab82b31aa20064058806f1ac602dc26084a11096459c0348cb900ce252414480ca8203087c11081bf00a204ec07e82af044a35bc0248d570566354400c80b100d232e403785091ac503f609d807f00ce0124085821f044206fc0288d6f1876089410a841d084e088c07e82e3020213041e8806f1ac6131426584c71ab61a9409e890311d225341e683e90346074c4b587e12316194431288691abe08143c3817b18a904f6028821f044206fc09d8049083a109c07e82e3020213041e8806f1ac612746b784cb00fe019c08582250446068c47e88e3027a25220d1c049083a109c07e82e3020204ec26083d100de01a40bec6750d0e148209ec3e90c920f340e987e10c4a059410241018092107421380fd05c604ec0338051043e08840df82250202251c4b183d111f601bc09e8d628203019c028821f044206fc11281011afe05f40d1876b0ece25420d1c94f0eda25fa0cec6870cfa10cc21784f882fb014410f8221037e35fc0338225129a25dc3b4897882030404364877c8203040407e813b0136012410f8221037e01446ab8d63094621443d5828f05da089410f818103a232e2080c0fd0276012420e842705c601fc033821f044206fc0288d5702160404112822111ee1d946b78291100e21d40be83d90dbd05f6112822111ee18ac11188dd0c921a0c33e81d30fc221842fc8551092633b409f81411272252c1b185968203042c3248765027601fc033805102fa040431583cd03a617ec43087e082030fa43248765033a040411282210c52241a0cec22504420f3c483417d827a019c028821f044206fc0248d57044a1a1c2138717120a068c484413d82160fa4324813b00fe014410f8221037e01246ab862b079a074c3f086250302081a07ec13b00fe019c028821f044206fc0248d570216089405b8921125223bc26083e90c9203f431583cd03a61d943f0862510c2081c0c085fa8277) (q (ReplayFast.packedGroup 6 0x36140c08cbc9493109c20a8423083a36840c08cc08ed70894111876a947f36ac6f6866b8862467a0e9c58b0b1e03e20e5c1cb03a611ec33587ce947b009460a4a3b873e013a51cc355068128c632d85b887ff285412d83ff01d126d6264912c87f30fe44da4a2f940e062a514c0210f9e14ac12542e986fa0ba42994a258c26157250ec55f0aba175432d85bc94370df450a4a198b7a17123b0c07501ed0fc63b083f10961285e12d80270509285612c832704b5282e13682fb167528261cd8340940f176c2f0855a939717844e54a058e8626f4501c5d90cd5036e13580da93f30ccc09249f78d32494a2f9c06b00de187a2f8c5f11fe617cc86845f18be2438c2fa8ff48be317c42f78ffc93e710cc93649ef87c20d0a46ec8db11b20a2446e49eb865a0b8239ec3fb0e7927a6352824693cb200418649a98a9a26a24ccc363133127861968cdc93bf18fc2cb49d78676157c2ae8157037e0704038857293ab0f8c12849d387c61d2a331c3950cc527461ca919483c701bc32980f90802078a312c3910c49192601582fb14b118a61c886490c52463a36ac68b00da1b5449e437586ea0d5c1a049cf82b6058431f81ea939b1fcc11449cb82a2062a4e4c379041d0ab6366807b07720bf415647cf80421f3a4c3c50b130d270e29f8cce894f18e4253861e937f0d8c35182448f530bdc3d449bd86fa1d1a454c34511520d0a1f2c07707ca06ea2ddc5bb0b72175c23449bb837626d61fe83448f5309943d447cb81da1f2c07849b385d61b1c15647b78a9a1c623d4c2c50f521a2c3db49af878201dc15349a9866e04823d4c2c505ee1ea24d3c00106c60d044ccc3cf068526462ad80010d42191a4c7c3fb065603a218ac26b0d3209241228001062a308a4c6c0b30a82036412749878baa10b24c2c6370baa195407c46478c8e47824bfc4c9094525f61c883970e6925e60eb81bc8c8f116c323855c92ef195c07c4703a3c2115c2ea870292e311fc61386b690d715944354939803224e2482c07912091166013845888771b2421d41398d2a04e2495c695125525ae21a91ae8c931b2c324438f8d8a0e3a49ac015126920fe03c883e859f01dc167410d801e0434012806092cb10cc0168c1492c7075c0dd40cd819a17a41d281ef03851b0621986c092b710c4899495980961db2451c6c30d361dea15fc02f057e01cc45149578a0612e24aac4870d7925462a48c2e8f6f09143db824682ab00ac15f8154929f253c34a89508fa71a643e949518b321a4c4a7c823093a121c13a865b17021af22f5c2750bd51a3e036868e81af10c406b4921805e24824a6d1950cee07aa4a5c0130491252603982aa82ab01cc0aa43f380ea145401683f29243208c243827500222482205c4330815149628a85248c9f1454327483f8d9220fa4a3c26b04b124e6124824b04ce0b62499c545126524de35e8933866a1c5a495c7530e65248e338861c8be717cc86c42cf8d8e0b3c1da82aa9243095c3d18060920b1b1448249198a961262242c48508cd24462648e7e921309ac12349078d8e1e3a482c50d0a2603e427386030979240e26482b1007923de6888738913720ec428889a8eb3120c3ac86b687e711a41f9846c88b312cc22c43f383f614541f987e891d70b2c12548c58ea61d02461c5f5094522fe3e380ca8df711fc38b44598df62fec134845904b2092419283fb10aa03a23e9cc2304d609243e98246917b150c3ed48b190aa0102451c2ff076d223e39d8733073a0fc2445c50b0ab121f62cc86a690f3020c51548778ce213e227bc4ef09ed1e36432878c90eb0acc147486d983a1092435c5711e592086410869b0d2642b2434c8691dd21a5477748698d361a4c7754865898e28ca431c2af01020aa417680c690c316c4236485390a61a6c34990e690a7439434a90ea8a33146428880f8909728cc3fc483f8c2e12f20bdc63302f516662cc849c907b16ac242846a907312fc41c84ba83cb07940af4839894e1c3432386d8906316ac2354763872e1d8a417c3f9041d1e2e3c586a10d2e1a74884482b8cde084a401c8030d3e1a6c349903e8fff1ffc34d86931f7d206e415869b0d264212401c81b10051ffe3ff8fbc9057420c34a9088904342ac34a90b090371a6435191089007410c34a903c8f5f1ebc34d869321fd1ebe3d790fc8fff1a547e147ef8fde1a6c3498f528fdf3d5c34a8f508fdb1fb4349869521f11fb6879869b21e91fae3df87f88fc30ad414847dd8d361a4c74f47d7857a45b23e5c65f041d1ee63dc86930d2a40323dcd0090d36401a3d7c69522051e7e15e921287cb0f94155479580ba097c03145678ace1e523cec5670aca3d5a3cdce7d0d2639fa3cac5651e651e3615989f28f171e2c865869321891e2e34a869b21851df612d839304ad170e3c08c3c82ab1a2c17f8859070e170c0aa476f84ba01723b6c25704b60e4c142476b80be2f4402e4769849a1d9e38d805c8e9b24dc41b473d865203a2391c3ff041d1c6e0c4818b0bca0182383c66d0cee16da27bc4f701f11bde32b8cf68ddb11bc282870c8b3300bc4118275167609640e485988813102477146e783ae0572372c68b07720d141fd82ac8dab0ebc1f082aa8da702c453a80b88d630f84171466b873a1d8a333c39b0cc7176c8ca46618a4612ea329c221044a02c2328c37d04a9) (ReplayFast.packedGroup 6 0x1a6414140379582246c01b89a4923b00ec46b440781f60ac448e43ef844a087c11083ef080e2a3c56a8081143d2a3e05f80c315252a362f484a3094a14141f7409b844a0884329809b0165242634c89088d8319d433e80770d82187a545c067016d29e610f822100ee06f252cc2210446161c23841cd89c60732227c44f0ab9249623d88b291e301e40dd48b991720eaa1f7c225043e0fbc49288f1010e242c062891c91e3089410f822111e203144764925843e088404280c1010627d21f7c2f501060fba17ac2250442249404388fc819f18640de406794b2019c0178a7905ea0df40678258951319d410f82210cfa053430c8a8780e206f253fc12714fd2a0e0968d6294ff108c20e8427082a34148b58cfa94f3352417a8493024e345252cc2f5092627f2529ca531a690956135825494af130401e4a21878a185402443ab875634a24fecd01024e34c2033c0671b4d26e60938d0091b7124c17546e98926072a371cd63025a34d22bac03b0072236a1f7c21f0442288405f89fc829b19d420e867d082a05321d5c12719f1072e0938d04829b0f2430f804880cf0bd4249814d00ce01c4175406780ce0bd424985b4829b019c17a8493029a109c20a8307044a087c07685b4829b00b42da406785ea19d434380bd0a420534249857514a20bd434186870b6211942368007000200a41f7806709320eac0e587408aeb053433a8687017a148421882f5043e088433e86e30b62119423687470e82157c00380010052187c2ba81bb0d160cec12486b500cd1b8e52c82f48aeb0bd420e84271a6e1a4417386a50ae90fbe218841d084e08b423d857505cd053620a8675029a1a1c05e8521084e0c1c211821f04460dfc1f789b914e22cac0b58d48829b108c20e8427082a053217ac2250442107421382e305c21b8c019842f0d3a006c17a80b287df1424703414d85e6368209bc14d1bd900ce3718427083a0b841718225044200cc09b80b300160bd603591a30dd10406112821f07de04020a6c509199904de213841d05c2005c09b8d05024e34d209bc033000a109c20e82e100060bd452b85e9055e0b8c0008675043e0884343867d026e0534348822d0dc21ba40dd83a514f229fc290846d0c3217a42d88dd30522203c42784a50a12338a53fc225043e03bc076850508ba0bb4462916b1ba529e633a8225043e1a1c23486bb0a0a148412e84a501da2124176914322d608bc6c2414d8002000c33a8225043e1a1c28d80ef1b863334179850916c20a3a09bc033000a109c20e82e1001e0bd452b801705c61a0c33a84230d0e19f41b681370d2208b437086190b8a16c4299849504f61aea09bc423084e1074170801700660014007800305ea295c2f482af05c604dc00086830cea089410f86870cfa1d7c53c86190b8a30b437086b70d7211bc24a845d04ba03bc0a68cf1024e34820a6c14d045e29ec3fc8509224929e6213841d05c600141164a57884e107417182e1045a29323b7c2330ff21fdc427911314ae129217ac427083a0b8400b8d0b084610742138415024e31b2019c1370dc6109c20e82e100fe0b8c3418423044a0884343867d04461a6c349876f0166003c00b8285093216741b680331b26386c6338d0b069a15c44e0803b05e91dbe1578427083a0b8409b82e30d26000c003806b14ba1ba43458221044635ac53f815d0ac21dbc53c8db294ff04a46854a7b99be15c4658476f8d060894343822308de12643b7814c94f3108c1128221084e088c02f828504b21ddc19d83e905d504de3718427083a0b8409b806b14eb356c0968d2c826f089411080b3002e04dc67e46e98cea19f430f8a4c8dc702b4213841d05c60b8427a86e30dd21dec6ec4a738cea087c110867d037a06ec1e3861894df0bac52e80110f4129765398d508f43088411185c902ba0d1c2b0923885d70904674812d19d902b652e84370d0e19f43d08a6f05d629bc52e807b086602b40068a75005e29e453d4a7d825e318a53dc07b0866003401781f11aa929e60968d2494ef2e0c2204a7583e2357c0968d3094e704b46904a6f94ba10dc150c6870cfa0a8427c4a6d826234e2535c12d1aa90bae20e842705d61ba40bf4a69825e3262533c12f19a928fe00e8a3e94c31a1c2914a5d813619f4343843709f6109c20e82e105ce10cc3718d3694930f241a14a3d886628f251fc36b0b91090609381291a390676211841d084e105467a409b947e026c21b82dd0aea29240ce80ad0d0619f452e8a61048215748bf859c949b01243418675043e107434384151499090621b82dd0aea107420a86130c220f241a182410d2129862498a3e94bb10dc5288683044219f411185c902ba0dac2c94a59892629465288a4b19d12946525812b1a71292e09781271a0d29263418675043e10743438415095a1b245284a3f813602b4524841d084e0b8c2758a3e949310dc15784c10d0e19f424d84f909f60b7416886e30dd202b404d8a490cd629645258675044a087c343802b14b7146c0774a598cd61a44004849b0cea1a1c21384150a360dc4185825704ba08bc3fc87f71b86213c88984a314af0a442f483a50091294e6948181196929460248a4d83fa0f22524c67d0d0e10dc24d84fb013613e416884c1093619d4112821f0d0e109c20a8307149203b4079802d0a3529261578a489497))) (q (ReplayFast.packedGroup 6 0x109c68e84b304661fe43fb87bf2226022404684d11a5a164c2648d35019234a41708439121635340cb86111251032625982411a4202fc1a382330ff21efc04681350e3a108c20e836d1a3a134469684d31a82132469a807b01920b42259cd1d017e04d438e8423083a0db46908241055e0ac415e8d291a820b440058d3d08a31a4c31842d18d8e158415482ed117e20dc0988d390b0e34b422084c10de61a4c69e4135848202fc1a3871d0846107409a8d2106da1144001800101920d241688d1c8693087c11081f1037634a41d282b101550b466908347047e0ac415e8d291a821b1c15482ab05da0cec06587c3228608c412e8178847f089410f82211216064c47740c99a4201fc20e8427055e0b8411981f10fea1fe468e91670f7e03240c98088826b02fc1108223026a08fc168815d19d10b4609982eb038f04cc0f88067028307e45284135848208941108223099e33a409a88fd11c605044b441358482071c2678ce9044a088c1688349026a2392168c241044a088411188ff05a20d2667485690ae234e4696855b08ba1cc20e3c241017a089411084b3038e23fc2678ce90ad215c469c8d2d0aba0a944b741c7848208941108223038e23641a48926838f1a1c05e86750a3a0904112821f0442021c2678ce9038e34740fc80791a7206f42b482a512c1133e110822305a112ce12082250442088c47e88e312d20d260a08ce905a300740ae42418442088c07d8c51048200440ae8349048202fc2b080fb18a200441a38225044624d40148d2d00ba017c12e846f014e0b421a4c349048203ec6288011017a12cc24982af0866109c20a8d21056234a403d86cd13ca0aa2259c349048202fc2b080fb18a2004405e83470cea089434382230966161c69684cf0982134c6a086c50926348411987f90ff610fc237805f000e1982259c4b3069210cc12080fb18a2004403c88011a4913462c38a6c899f314400887a105a10d2607d8c51044a088c1a489351a6112ce69c81311a390d2669a8241017e158407d8c51002202f403f83470cea089410f82210d0e19f41118d2d09f6132416887a11192020412e89fb00ba0304014851d14690b462498d20848303ec62880bf0e3a108c20e836d096634920fcc21f04422ab2084cd2d0ae201fc11086870cfa088c69a84fb099228dc09a89d8817f1c74341821f044219f42138415155234b456189c1196a09045098c7b09a6350408482270d3e07e412582cd0b921674168808301f627fc26a80bf060a288a168c6830cfa33a42ce893e83f31a0c33e801d002633a42ce8c5101f624fa084caa904820b446968a1318f6134c6a086c50982108c20e8427082a0424379869318d90426554824105a213046968a1318f6134c6a086c50d0619f438e82230442348443c815f0b2610ac68e8133099e13444e08cb5158630e41128215083a109c15782e102761b5c28285570b92004462880fb144a07e40c988f311aa24041a485c725520422512c0fb044a087c11180c911ae1f0c8a18833045e00ec21f4879942631ec1208ac315521c7434182210cfa33a42ce834d10f224fa509caa904820b445618d2d0e3a1a0c110867d04462a7c0378ce90b3a2af451242d1898234b411282211a6a13242638c7b1a8202dc0fa803385a200ca120cac315521c7434182210d0e19f41118241142633a42ce8ac709f213ec0fa8a259a420d345584a139382090465a8ac3155234b4112821f0d0e19f454f8c7b09f617242208011003a20dc6288d210f7a03ec523808b12260ac40c98d2910c707c468e4241938232d45618aa91a5a1c7434182210cfa088c120815f153e164c63d85c90882000c008801d106a20dc6288d2122ce1ef407d8a4701160abc1588d290d9a0aa443182ed0326032c68e85050409090638e86830cfa2aa42ce8ce90482289452849c195862aa438e86830d0e19f44e0807f158a33a42ce8a13158e13ec5158ab514912b1e110822316de28dc09f89d894932aa456189c1158a2942515caa91586270456282ea94271c745548d2d158627045628ce90d0619f42ce893f0442107420a84c909a6020c0428d351a8228ac509834d1a420b340958d39156a0b0c5244ac59a5a089410f85c9000600040778505158a13245608d34958b110441b884d1a6207ec2508d3495872aa46968221044615842b8815f19d127065548d2d18f62a7c0348ce9157a34841a689c1158307ec6984abf816602b43294abd844a088400c88b70135270638e8aa9153e33a4341867d0b3a34b42b8893f00d20894110822313822a64033809b016e006400784c11a42314401a88c8956f089410f82171a492abe10f8221155d2ad630989a495532a8c55a82eb18f62aa469c8343074a2a8c674841d084e07c469485cb1a421a94010824b00ce0b9c30980790501172e2e582b10f4d2ad65518ce9044a08843da801b04822ace0f8806723ad2ac6515813513812abe03881ba955b184c03c81bc95532a8c0958ce8927f08941108223127e23fc09f88e4954f1ed40334aa3803e172254fc0170b912a762138415084610746364a9b825e04b46b34a99844a087c10b8d2503e229aa548c12d1ab52a3e1e1834494b719d4112821f0d0e296a53eca7d18a12a1e63b80fb1961287e6c884931a0d269610f8221150d246e15891988507108c213824b0486) (q (ReplayFast.packedGroup 6 0x4b40024179843e08840dd817914d600120bcc21f044206ec1a2800506fa04b46bc416d824e00120acc0490cea087c110867d0c3a23c430c4141843e08840de410b800a087c1118109150205944e24109800a087c111817102ce266a080c225044201bc0b6409b80222002045c561225902260968d5680670ac429a4005806602246a280050b0a022a002c0330112351435080050982026c4668ce90252218a04dc0891a8a00cc3508101000a130411282211a52019c05b8c7b02120ac404d8d20821302246a28005098200cc350810100ce34d41128221016e31ec2668d412386353433a867d0212000c22d85851a7218642f7810a821304040448d45000a130401986a100ce34d41128221016e31ec2668d41238605346a68109196a34a410f8427082a05040de880f109e04d61858a8c8067040469a8005098208941108d2d0992131c63d8d41016e0b74019410982022adc0448d450d4234d400284c10cea089410f82210d0e019c05b8c7b099a35048e1814d151201c42c28b9508b6114c00080ef08ba146a080c101011235140848591018904260448d450d42001426088cd01890406002810118f634b42698d410d8a10cc0448d4518f6001469684d30f1e3502064c225044201bc06480b2800b042463d80051a6a02246a28225043e031409a8a3f1a5234841588365068617240ac83a500060004008883718a21ef48898a470516066465a4159800a34d40628221044617240af801f0ac211046964141843e08841488439074a06ec68e4135811235141108223018a07c468e81311a720d942c4815e8213001469a8101844a08843da806f1a5a030c064c017018b050417540c3844a088455f40058112351411282210d0e19f424d80c900ce030c08080b7000a042436184f90036194c03480c482131a1c33e86910cca1a6c27c400580160014329410181860324694849b00ce02246a28225043e08840808109026a298c507815901e60bb4147880f109e128c2f4819700920f1468e41598202126c0648067011235140618109026a0884507821f14c634a42829199074a06545578d1c826b1a1c33e84ff09f61b0c33241098202126c0648a52820331ec06180c91a52126c03380891a8a1a1c33e82b1056a34846a086a30d861bcc04d84fa8187126c06480671a5202246a2821f044205340618a4d18f606f400181090192126c0a680c3134a294a061c0c90936053469480670cea089410f82210cfa088c2f484a3109221443dd87ab026a06ec5578003000e17cc65a8c7b02020ac41478a47011a314405480c30ed6298c5328d2d126a0a92080c0890202351209ac0891a8a05340338d29044a087c1d281b905220a4c17682f3196a03b4000865318f6042615881019a421a8c61f40c99a6204042f480c900920f0c6a6410188622a6408491af020200bc692410981123514211841d084e105434a8c6c820332d424d86750d0e14846a484310cea19f4348846d0b62186402482a3020103262f485f514f2347205fc5090941026e0108c3e81171644528408988460894110841d0e3a02fc0448c7b0136022c03688b70166194c1b680ad03e234b468e8a5914d9022e38e80bf011231ec04d8347044a0884111808b000e01ac0378d1d1a6a019c05b84c1019205742b081311a72296469684931a422324896825d0bd2012419d81788193022463d871d017e026c045806b05d503166a08d35196a34a433a8687084e105452985210e2e0c2c28482f30fc5026e211841d002e1bd2045c2250442026c3298aa71a5902260448cb50cea1a1c0458d2111b601c424981f114a22ad4062802118a600b428d8370818b022c69088db011232d42498a51156a33a438e86830cfa1674084408b811232d405f83470e3a108c20e822706da022c68e81311a72296456080c4818f27ec0408a62818b34b468e822700fe087c110841d0d0e19f42138d3509f6132406280c713f602045318a9905c1031e69a8d1d033e06844818a991a510316112821f0442071a045c0710691022603f80bf068e089410f841d084e090404480c903ee34840458d2d14b234e40988d1d03e234a417082b10466242c3fb80c51549022e38e80bf03ee348409a80c901121414120843702b208540f886cd0dae01ec68e84c1015a0aa422082ed106a20dc8b387bd018e064c04542159a4201fc3418225083a19f42138d2905c20ac4493823f0b2607e468e4159886e01fc112821f04421a1c33e8d3509f6132447d8961122605640c987a11a3a0ac40f88d2883ef124c064414584ba11bc0534135819208841118561026a34e42b284711a5904d62b080c9026602242828241017e0d1c112821f0442088c52c815d1a5a000c00e80110ad6348462883491a3a04d40a281c791f6064c48941458992134c69a8d271a8104d6696807f068e30e4112821504421a1c33e8223098202b427d8503047e1b1415b82b1057234a429682a906760bb409a87c3018e07dc0c988d511ea0e040a24135844a087c11187bb228620cc0458231087a064c48e40c985d6294404481f90a1234d2044c1350112032438e867d0d061674692802119d20bac0e3890915390b462d889bc8193124c044c0bf068e348404481f1069234a403c82b10ede34d2044cd210e3a108c05f841d06da04d4120807f068e1a0c112821f0cfa) (ReplayFast.packedGroup 6 0x2a441f813b0c2203fe54d800481930324054c2250442064c05480ff18fe02dc0a6806681ff02a401d809700ce28841128221016e031e5348004812f087c1108096815300ec10f8221018e02a404bc077012e29ca054c0c7153202a40c980051ac632e4264824101f6124c62a8a6f055e059c07f40c7800a019c0bc80c702cf059408540c780ce02a40c9803b0992134c6b18e01018e2884341821f044219f4111859302ba000c90f40a9832600ec00280a9024e059a0bcc0ff02f1042e1108223021626220b3c005043e08846768071012e292a054c1930b6a05b467681f11a0a019c0548cf88217089411189b10102238207fc225043e088407f89fb0102244a07fc225043e0884043808511d9031e34d91c28077064c07f80c901fe031c01d810b03e231fc0a6c06d0186005c175410b844a08845458c8a81ff19d433e816701fe187c024814d018e01fc2118225043e107420a8223047e085c03981931ac635fc26482630bde359c2af82eb02160cec1bf89cf0b62000452d423f800a08fc2648a82847f001454186750cfa187c024823f050632e42fa8262850701fc002841d044604b4175810b04820cec07d89cf00223152131c005043e088c54b816513b908fe152800481ff00ec0b381f11b8a031c2648221044608fc2f484a3109220cc07f8aaf0756042c19d88a1088103fe01d816703e2371406384c900fe331407f83ab0022090407d8c58847f07c40028423043e088420e8427082a088c02481bd0006049c085888919f5059e01d800502ce07c40fc812f1b910876097800482cf0874002812d04c504260088a3c82030014112821f0442088c0b881670202042210ec03b0cea19f40c98d570276187410e8d5505a235e210ec03b0326355c33a8a610dad08564cd810191ae020c4c040c7807636fc0f88a74807700141128221050e00ec0638c8f016e019c0808196818f00ec14380c700ce00141128223024e33f42498d89056205e40b2821511b105f60978dde82f3089410f822114c627d4041890a818300141128221044603041208165047e2362063c03b01130014097812d1bbe07e46ad403b850e0224112821f018e05e40a6803b02fa3344038821d01da0bb41498807228600140938d05092636341588233068e36ac2998e06843b00b46f6417d850e053403384c9043a0a0c250819510a205f43d591728507089410f85050506269407985e905da45a44bf42838562001465e84930b350876002821f044626c40b28a62832b0894110895f15ee020451a417d850e05340338005044a087c282891b02fa2abc03880ed000200ac012812702160cec2e4828319e100ee0bc828700ce031c04486750d0e02f401d82ed0a420fba01dc005050e019c03f82250442088c149821d101e201c09385050ff6450c0548d0509263634158819512760d1c2e4815f00221584630843f01f600ec46c40a9843e088426480a8843b0014110822305261f24404816522ce032c10a80850515085611082231306020c4d84179818e01fc1438089000a109c20a8223086605e415182931012459c10e8505056e1f2409680cb039e059407d812f024e0314249821503f201e450f8c630562026c18289aa843b01fc143841d084e10541b8821d0d8a0c2c1738cdb056a134c56a421d800a12ec03c821c86e30a1c213841506160dc2152c12d1afd0a8e1768179018e022415182a486e301fc0e783ee854b01fc002812f025a03140e7849307de0a9410acd5105621e9c10a43499be207e46af42b9800a04bc0968daf03f2355215bc179000a04b40978cb9054b07e466a41cf850e107421381ce85470bb40bc86750d0e148c1798cc1197e0df4671423f810e23520e7c2e1092603120bcc28703f60014097812d039e05e210ac287083a10541e48d5106860ac444b4179883a105402489a50791031e04480c702f231cc6498287044a087c0fd802d029a325403889a501de03b42f4850505da45aa0bcc287044a088405b80c900cd031e04480c70f5611ca063c0c70193032409ac005025e04b464c81f918fd031e42880bd050e08941108067029a02dc6568c950c36325441d8675043e088434385e90bde06f464c80070aba158421f846f0f66324a044c0050cea19f41d2804902f217cc09a80891906124c4574089874a01240ac83430cea19f40bc85f30006001c360808903f22abc2f480ff026a0854033823f0992031c65e849306c629ec89640c7843e0884054c241018e0904002822104460594054828b81022622120c005044a087c111891302ca238211fc0050dd2363210ac0051b12124c0cbc12719f904d61d280490bd205640bc80030cea19f42f980070d8202240fc8aaf01fe019c1a18427082a065c6478cc91bba0ac409a81f7868e071e3d28848832f07e433a867d0be6000c1a385e90442088c0cb8c9518e622041b2815d194a158489684c7194214242528849228620cc4378231087e1ca464e825d08de1d240ccc6930d79065e0fc85e9056208cc3fc884f12fe334400180070d8219d433e85f30d0e219c0ca40ff8442088c6df8c8b1b8a13242518849106629dc1d54089874a01240bc8003000e1b0433a867d0be6001430f8075096a02241d28343000a04b41a38c7f197203fc0cac41d084e089c15882e104660fbc3fb82ed154905e61d281788327)))) (q (q (ReplayFast.packedGroup 6 0x261425f406789c61a74229847b0dd61bcc198870a809301c41058c968077001431b85950b62237c4bb846c800b0884112803b015a001400d87b5156500160028127015a0204038803b0092296465880791a0a288468c807719f219d43438427082a0c2c290808905e61e12024c005024e04bc056808100e201dc003800300ce0124260803b044a08841118a51143e372466a815b02ba0ac41a3844300be318c11980838fd6291a033c067000901260a6804880cf29a401d809700090126024803b000a025c06380498092021c05686830cea089410f822100ce07e42db8085015204d454a8a0101062452054c225043e08841118214810b0894111808501fe239c11082231316020c4ed408582ca0012033c6750d0e019c28e813701090126002812f007600140248c99012f29644574049812e021c02485e90152019c0bc86750d0e03042908084812f088c01d8225126a021c6398c49043a025c66a40a982ce02b204bc0ad00760014112822303f229640338cb102ee02a2042c221032a0bd404280831421021e0568071010302042f48048810305040564049809200ec0028081025e049c6f88a591a01020600281690b3e04fc36c8505015a021c03c807700ce01c40358225043e088411180ff1302267c46b8993037202044cb8c731916025c1448552827f021c01d859f000e2c8c6d9413582d20012043c00502d219d43438087026a148401d859f0db2460c6d94135844205340438223000a087c09a8173130104d601d8005026a1b442718173015a07e401d8221044a1ed424d80050846087c20e8427082a088c46b89a313361e64326808302f616846214135884e1054185821f0d0e088c38b80ff1342265437e89a281ff05cc0024087829a021a057c6a50fa9021e112821f005a00ec2cf8b230d0e109c38c80ed03f602f40028173010d025e2528c94810f087c11189a1044a087c11188d70442260405681910076109c20a8067060e264c40e808107aa02bc3178633133a110c4cd4049800a02b40c88049010e04bc1a44087829a02b4024807903f200ec11082250f6a0014111893503f604fc04b8a7d010e03ec0bb80ad00760014112821f044210742138223243e056410e8dc91a0e287c00f815b09260ac419d82e1123e05ac48540978076088411287b50269021e05681f903f604fc07d8005025e02b40fc82210446089446a803b0f6a37240e788d9056a021c70784e311c1012605680ff012e012207fc049015a087c11080ff00e2487a07fc04902da03fc0be821d1be105f601d8005044a088c49a8a4b00ce02b401d8005044a087c1108223003e475c10e8dc919aa326463180fb143e0ac446c8165121503fe51080ac818716c46344049807600140618a5902fa26e40a682230076089449a80ad0186296400286830cea108c10f841d0d0e109c20a806702da341467c8c4d01fe01240fe83a518ee2a1c45c8917125223a4687816b05621a744a18d9719e503fe01d80c314b205b41118225126a313467c8067015a109c20a8193150e03fc0dc8197060a00ec52c823b0689065e0028225043e088c46e8165121e2434144890a81ff00ec52c8223044a24d421786750d0e109c20a819d005e0034010830b0a4203fa0c9c03b0cea19f400d85f30ca505f605680c3007629640028225043e01c455783a513fa00b407780ed0a0a0bb453f814d83e202b2061c2230076089433a8683018616dc49a867d0c3202b410f868703e226940fe806714a204cc09f821d193237246318a1f01f60ac4494413f94ce0012061c6750cfa186411189e7000a087c555816b17260884522822512e6012405686830cea1a1c19d81f103fa030c5bd8067027e2c440408c7682771a7427183770006115a07fcb370ed90326003805e818b138c36286ea81872a8c01d40ad81fe00ec52c82ea81131424682403b8112030c0a6843300760dbc33e86870076140c061821f044204ec03c81f9243e05640a684330d06108c2138223015a124c348869b0b2605740af800100220cec1428259057102b606280c28113030c01d8089015a1a0c33a86870191059e03c8140829b030c01d86870cfa1b2436286cd095a2934281413b800a04b46b580c302761b1401d84eb08660dba09dc0c30076022405686830cea1a1c33e850301930324062410b802627da064c01703c5030e06180050396042c06485e900761304251810b0cfa1a1c01d84fb00d604ec10f822103760e941128089015a475c00080c3098219d4211841d084e1054424885110661eac21e846f02da33ec14982ed1a0203b43d9413b83e2042e17580c3821619f4343803b09f6022400b80c300d2088c110815d0ac2089405691d7098200142208837025a213405f8cb88217088433e8687007613ec00b8089044a02b48eb86e2819300ec3418675043e1a1c33e81fd09f5022604480050216323c0648017032d032601d80c90216323c00282250442475c548410b8cfa1a1c01d807f011213ea080c58906ca1cea064c2a100cd02a608580a90106021c46c40a9844a0884111810b1306021446a403b800a02a4548803b01520014510817c815300140968005019204ec03f803b015220fc20e84270446355c0a683110c22000c02480c50202124c2e48a5d05c20cec158817902ca26b20a6c03b015220fc07f413b8076) (q (ReplayFast.packedGroup 6 0x144c28680a90bbe1852444c8cd0f5a14f40e948818736272a43fc5091d5121e604b817b10d709dc121486789920222431c4311ef520fe0948f5a907304ac77948359182133407d88490f76305a3acc3c10a591d5601782568e47075c8eb45a58c2601e425c85130a1a15742af85690baa18fc054442d88f61a5c35b87590eaa177c21641598a26143400f81d30b4a056422d463188f618c2141c0ef0e4603c20e2c6a10505023e3dd8833011e11040e2888c90630af452748138cde19dc68447b7942e09f2064c00301910cde19b87b6860b0ff404b42f5860a0bd485347f5809a21fa3f9c021035d16de338867f0b6d1fae06384568fc71444016847708cd1f5626d80a88f0b1e1463547d38002000c32b865901ed1f3e1a087c384b60d123dec1ff04411ed630386710cda13542af86c50cb6255a042c50d0109096e50a825b10aa0f523d9c69704411e9e1ae83be8643075c19047a58aae06c40af47a180ea063a3ccc55f0aba1e3e2d6857f01511e1e00f86a50f0b0d843c1c16706811dbe27084db0a26056441880a883d302cc0f480b48ed70df491446ed8a7a152c077449f887a1bb424f474f8a661cf61be8a048e63143c25d46318d2e11ac23482a30d2e18c238cc46b146211a2075c65f01d6174210dc5450435113e350858508a6113c8f0470b940e0632381c61309a91bfe8af84e500de1bf634584ba8df7146425d46f78c7e164a169c36506810526379866706c20d0c1a083e907ea059c1ef81490d3e1ba43d4824304ae0b4c8f846f586ca14ca0e8c1d10e851bce1b085328dd701a45c846e986fe099404b46e3a1261b060978f8a8d5f3cfc0938fa48d1f04bc0958ef08d0f233c04b468382523c9a33ec131025204b477d4675824e3c1a333c3731471025613a8094812701d40494665800219862d880868ca711b446f86570c6e204405443db8b62171202dc6c700b5078e1ed81e28c9b195c29d80a88c8f178c3af46338d7a1bec35c46318cb6086a317c697002a127459687871046175431e865b054602a2060c47b0d2e16c4235846500022494060855e891f01bc0c7416787ea092c124839302cd08263528458812b2cec013842f091e005410480610a8e2004068809508e1094e17d82528c5328bc2f08319141118961e1852d868614b41a2461d96462cdc23d865b0b4918562ae855b0bfa16a405445f38c26139426d84e100f2161c2bc80a90386172632e87e68387070c0de83df0ee5171e350873a8a5b0e440cd852d0f2e01022dac0fb099a0c5a2d7c4c91419169600f845723c214ec0e945a18a9a151c378459f80f6063a2cdc02f1ebd16562af855b0bd215848974569837a14bc0e045539d4a1a4c750408b8ab617a40454519800214620ffc61303fe157a29ac111016514ae3008bae882f161c20b4087810e157a291c587178114767d985b11f49079e0f3815c83ff1a2c309807903fd14660eb898c89ff0cec3bb44f78ab617f406344d58abe07fe0ff855c89a30d0c3f28040899f01dc91481f9088d12ce19a81238726025a021c54b0086048a1d5c5d708ba0eaa255c67f0bb220742914497881e106c1854493805211f423444718652048221dc6570a4110e625b84b90d16000c22d442d8d2e24948a8866900020e845818b22884f0fd404b442387ea059a002c005183d0b964a9874f05c910762c4855a88030cd420044158d5e234a200c6b30e150ffe345873287470e8c2f39194808f011c8cb43ef8c7a150c05443e587de0f9484e82bd1d050fbe8188e6d056a40921f2c2b305623a421ebc5af0abd0f561ed83f7012d0f3e010802f04ae25d43e789e907f6087a1e6c66702b90ede2bc80a8876b1a2c58f43ab8a7a125a0fdc58503f50e2e2a089f88703106c207830d054d0dc62ab873a86df0acc37f434988fe02a2191c5dd17350c460988f04860b21ac84985691e4d0bd62b390948443007c2c3822085d7185491489d712d90b9e1fd804085bf1b6446f86570151030632b86370af2064c05480c116490b6615882328573196432e855e856f0f041a242a5876a0f92138c26d04e2025a151c53b0543122422b428b8cb6115c29d821a8513156c37b855e850716141104263886a08b2085c0290862003c085827925220966243802900c105b600e816c848310641cc89ce835b131c0d68aec847f1b241f942218442156a11dc345068218841ed8096844b04bc7b44005800a2662111c005134d08860028646843f0014458421d800a1cf210dc0050e05074e00281d2842b00144c741ff800a261a0fec005085907ee002899083f3001431441f1800a26120f6c0051399078e002862483ab001451441cf800a0ffa0e5c005127106e600284f6835f00143e9419d800a24120cbc0050d1d065600288388327001428c418f800a10ea0c6c005080105f600282de82f7001416c4179800a0f5a0b9c0050fe505be002832282db00141e7416b800a204a0b4c0050b49059e002852a82b300141e6414d800a1e0a0a5c0050715050600283b680830014020413f800a086a09bc00503fd04d600281ec81ff00140ea40f9800a06ba074c005031d031e002818c818300140b740ad800a052a054c00501f1025e00280e8811315948964087800a11b432b88df0ab617ec2554081800a021459b9183000e0202042c47709b612ec00384688103) (ReplayFast.packedGroup 6 0x112615c882e87bf04c4347428d80260b1443541879cb204bc73d41218dd2090a030c02700c219cc3c540d18f36398203ec2b301b9018601387cf06fa061c1a1837300c2282c0bc88531cc1018601387cf06f20dcc0c3834309b20934346868b051a0054400825f01a2135c03e83df02c6112422685870b1e01843d18329024212dc1df892287bf0de41b984d907be24b43ba83c889af00541a180270f9e09341b9868d0d3647fc10e816308920182146c18706860e9417685530da21bdc01387cf09ae0a347358e57052604bc096880f1ce2398c3fd884f179a07fc737428d8aa6009c3e7818709ae0acc14680270f9e0df4745428d85da061c1a183a50aa6009c3e784d7051a203c42787fb06fa3984097812d1d36399c5e681ff1d29136617b83af012d135e1a1837d06e60de426b809702f20ebc732812d1cb5135e17b8e86830f1a340c3868b004e1f3c1bc837300820cec155809b068e0bb42a986d10dee0df43cd8e571cb6154c238c2b315b608ca0c3c0270f9e09342a986d10dee0df41b9825f110203440c3836506ba087423884d70f9e0df446d8e5c88e3136443e40d180060c6438d867f01a211c237bc0270f9e0dcc3ff8bfb04d2004c37b886906c20d6c10e871a90d31ab4114c2290685052600e814885bf00bc16f404f80521204234854100ca0184489804e8f37049c72a474f8a7613ea027c011009d0e461a1834511520e44207836c876f181c2fe83b70ab5154e3cd85530e9d07961ae858303c9154e73f88ed0aa51e6e3cd86930e9e00bc3c5474f8e9e3a4a429c12d1ccd208601388ae9037155c4de47ed82ae1d2a3a7ce910f361a4c3f6874e9023393c0938e58900701ec26a47ff8d1a004c40046f797f609a412f416182c2056c40886f68fdf001c33047ed8e3a05023eec69507e11ee644483be84bf001c001806300ba0344194825e87670ecc3bc459186ca16423d7c26d04a51e2e3e7837d1d41055634581548d370d744a24643805a314a24fc55d068a0d0c0e089d713a505561e286428283214c40d802f0f7205043ee868d020a1fba0a0c15510d224a43f6878b100613240a0891f10420ac442980290d36291c3df89388283206c42988030f1624a43f687af10962084264868b093e050403b87b8893f1f3c17b82fd1006127c3fc8231068e0dcc49e80968f5f097412b82ed0ffe249a24fc9290fda1e2c3fd884f0882158442987af093d1ffe49487ed0f16132440185311286203a0aac80310360554015882112a61fe440787ff0fba24ec4f885308fff206c015868d0ffd254e49487ed103600ac3c5868d12a613243ee87ff80d21ffc006495392521fb440d802b0f16250e5198852927f0bb42984939901e1fe44018937856229023d7c5e90aaa15743d7484b8992212c49d47ff802e1fbe3f781270ffd24ce007890a925f0974176875492531ee40ff87af025e1ffa34dc9290d2a1a6c72449299c961a4c7264927923e20823eec7dd1d461a5474e491f923a1ee63dc812d0ffd247634580770dca134239bc02b04b50fc62ad83410e6e0e5c39f83f0907720ec5e6491b803613b422a4917807e274246ac39307320d02201c39311a9020e26982bd0106100a47ec41311f924561388b3a92270e54504490f8a320412486c06b12c5242e2199286816302c405982af14ad241628482f322d5240e1dc8375012d06a689e80f3000220bc0d480b2820f00bc50a810704750efe1df834112030dcc04b45178a2e02a247fc4790b4e11aa0c4c85d031123f619987ca90bb0e7c42e44f389e611522bac6930d2a166201bc6bd12661ada01ac0370aea24bc01a89b691f73b141799046879b0f340b148f58bfa02a2479c35d12791cd639a873b0bbe3442478c1271e5923be0968fea91db00bc45741a78c72069c30f48d5864e093413d42df8c6e204416f48cf84d625d23c1c7830685108e00e869906c231ac07a83410846092a443c01f0b0e22ca2f1c72d140512ae2f184aa8dd30e4c374451980d61462024c6710091171e1968b868b2316442e342df805e0b7a41ec3bb137507b61fb81ec83ab1a940ea4813873223523fac8130c991c8e2a187f48c3b005c39142538056094a104c01504110dae34b861c85471a5c151416d86d605b2033c6c500cd031634e80c48ddf1b1c37744a78cae129a412c3af119d1166009845888470e4c211464d8c7219321f7c5dd07dd1116014883c87cf0acc516418389ea0b740c1405b85ee016a1c2c4450ea9060e057818308021bc21a5c42f110d0c4e15987f9101e08bc1198291051e0e14189834b07ce20922dbc5b703e11c1e3a387430e0e16dc32e85d9015123a62a5811e91cf0a1413f8393197d238e49b86b689df13bc05a48e18a7e148246ec5d70a9602a22d5c5ab0151236e0978e9a860f106c18348d981fe157a46bc3f70081235619691de90831b0c42048d38c72195405448cd8cae146a464cefb02523d8a45fc12d200922e62d88464916f1e6430580a8916321443d5884922862ae2457c5330f870df43e148a18caa16f433b861e83f32a3c0fc84ca89a301dc1e0887109a20aaa44bc1d9076206ea1e6c3cd0ab522261ac835f012d1e96007895a863b0d941a1841d0b1201540af831d0f4a18ec6814861805a21821c7c69d09c60ddc1c78888911701ec36685b10e8222342fe888a911b))) (q (ReplayFast.packedGroup 6 0x85c17f8073070e0ccc4ac800c82030404805472b86e6214c8e087a7012e045c220c5ff175d0e264c5896a86270d942c487dc822f16b42d380a9005e1aac17d811707110a56088828282033fec0809004839300bc3c641018c8a0c4c7eb89431fe2072439581c9201e250c809802f0862219443d8895020240443c082950881040634a81008393250c3b286930b7e00bc218885308a21f3c2d681c91fda25c427b80a91cce218444fc27512a921867b2823d131d1d9634981019eca04044c7409f813e0ebc15344f789920ac45d58291113e13da189d00510c21d947eb894304c635dc6bd8ff1201e40441898a851fd921867eb90050d2a250c131896b1fe2403c4a98fec8f731bf404b894901511cae0178ff1201e1e347f641378b7e1a548e08853026e206c2d6870d015214fc35d826f0f71194e054847f08d519164bd8644874f0a441d386348c8b19147f088bb1fc519164bd86451fc1016688a80590e5519167f38fdb0c8a3f742d889430abe156c14485e90ac2218445c8eb708de186c894843e8c8b25ec7f18fe11f9a250c7ad86451fb61ecc4bb464584c63f9421a89531fb2262c8d7462b8ab615b62bc847684f31a5c1108341103e09e2117c2bd0c5608ba2b5cff912a63fa2294c5b1118910962d8855f0ab60a2467b8653117232cc338802909310c4e26383130ff6213c88a843d084a128c2b5856d0a521914615498b8d16297a35ec6bd0a921c5a495c589125522ee34b82211e06049c7ad44a7889e129a435cf0b024e3d92334c15d0b0e038401488bb0bf616b4469886a894f161c4c59188889f05742c39189052e156c2d6861e885b11ec34b81fb0b0a113c59b84a708a5028e33480a3085a2e720bac42f02e913ce2c284f317290a2e00a802901c211f41458468932f262480245b38b6604d24abc95717292656217869d2345264e1fa83c908320dfa4c8c4c914651106785844107060af4733498f824e3c2a455c8ab112126362ae898b9142156a4c4c12f1ec9261e0038864930b04bc7af498380d24a0a4a9c4c7056622c42068be5094511ae016895308d50f0e4b583c307aa22a24c0c431045925de0938f0292e7199c0b989be92df47043dc495b802e256a4b4c88906851e1e3c38c6a84f31d0c3a9875706d9042e00982791046042c609825901a626a24a1c943025e3d820f6c26b0cce0d8c0028223137e0d0c00c81ed18451e1600e878492c7004c002425584aa235c160494392863fca4b0c1fb02d5257e03981f892af16c42c284f292a71aac23449439ffe250c7ef494988fe1c4c35f494385a2400249ec5f919ed24ee1b186a30e6a307a423c6950ef5206e2ff8be08fd7157c40d855a8ec70df41a283a5115e00ac75a8a8f08e63f3a04cc641013207aa37ec09704de0dfa355c5a70325185632d80a88a2f1aac2f14493890202a223bc7410ec61d1a042c4770a1a021449a851688ab149428a80750aae12e218dc6150c0e1572183c3f7060e0f2209dc53f0a9204ea063c6a10b0a2e54063845283fb007c0fe40b9803602e20fec8470b0e031c22a41e980de15fc249858703fa22340f4854b0a821bf422b41fd8af215fc2af81fd0636031c28bc68b08ad124e30981ff0abe1fac18d430188aa116c29e830088f3143c28b41d38926038428981d282bb007c2c3884708aa11f40ae41d3803e143422e81d308a9057600f84790b0e16b422a847708ba1e64054863b02b924e676482f3209524d600084688b4b01e430985a5097124a62fe8b9691b315fc3c788d9116e0a2423244798af211e422a80010bf5237e1fc820e911b15e43e147ff911a1d0225bd1b3111d10e62d385ad09c21ffc25b868b08711ffe2d3850d0f1e1ffa21cc5ad0b4e138421c847711be2ce221cc5ad0b4e13843c787c3087112de04287c3096d249e4938e99056240e2493c2b5105e39c2491c47f123f01d43e180a912370a5c25c48f58032242a2d2c5150b49237603a802d0506237423448ef855a025a245c015004a122c08a805e91bf000422b44f38d42223a02bc01508fa22ec22a829700ad046e2d385ad08fa13cc054891b0236161c51d893489e7006c2bf84f28b6711dc8f08453000216ca45dc477005222ec2d9c53b167116ae2d985aa91b711ec34b88e2889f11ec2274881901e1efc88f47d5850604946448413189d138627087d4833b01e427386c500f2067425d44e78d8a139c26e88d303f9062e18c8a09031507c6349870f163d0736362806709c602140f88281096e000c22e81cc90fb195432d84b68e6301d4398486b972e02a2434c7e90c72024a41dc8511075022e2d8808b01f9214e2ad82df0abd1dde46f877708d50fae0978f9082c704bc0958ef682bb058c1f5815c8533134c14c482f857a0acc742474d8e9a10f2400c1271e911ffe2ae87c38c0e23d233ec67d1e111e8e0938fba862304ac1884299a2de0a623cdc12f02623d723c5c8ef1f1d0fae1cd83ea8eef120c054477587f60fd4209840f13660a9a3b4c26504ce025a38dc3730ed10e5e0e483970c8e11aa220c4c70dbd10362209239106e0d1c889840c8d1f0d941a1450b901e201c3df87fb2286023421e8039045d13de11992390ff215844278c410ab9135e00387c287ab1a2c1de877686031a2c342851b060213dc2ae43018a16177405442f985f20c0402083d51291) (q (ReplayFast.packedGroup 6 0x34442d684010e3a13cc4d3848101521604399814112a622c486489a30fa11006200802f0f9e0de41b988530b5a169c143849b096e11f4240899b0152154e17082970de112de01787cf06f2214c2d382d1050e126c0f084a7894e26920f0c1e113351006200838485c30f4c0be82e1064a24520f0c1e10eaa239c196894083c30c2c1928940806700bc3e7837906e6214c2d685a705a20a1c24d8435018e00cc22e85210ffa140429f880b0aba0ffc0f881e10b3227421ffc6950f121aec36786fd07a61bc20f0c02f0f9e0de41b988530b4e0b4413c859d12e21afc12e86fd06ba07841a183a501ba08f615982b10aa500ce24d82d1005e1f3c1bc837310a616b42d38287086a11a4411847f13a202a414b80330d2a1e242c086cf0e760ffc25b84150083095c02086f0806709e4019812d1f9500ce14b87cf06f20dcc14383a90c7e08f42c18baf03ca23a431d86fd0792057c12b834705da085402084710d7200cc2a9463f875217d44828eb3024e3a9a05dc2d1106a4104017863f166e02ea31fc02f0f9e0de41b988530b5a169c168849b08ba148429f863f133b0de41b9899c8c7f09e435f86fd0d360a4e7b981271e2902ee01787cf06f20dcc42985730b5a169c1688469104611bc23f80a903b618042ae85610c7e06fc1d283b10dfa095c1768293101e1fec21f80ba906b214c2d382d1106a26a44d588b70a7605744d249ab850e126c429845d0b4e00bc3e782d106f20dcc2b985ad0ffa148428085410a7e267c4d385d301920ec4138804e81930d0c34789d5145e03240dd49a793a2269a4cfc379005e266c4cf83430de2087c0568754935320d401782d10f9e214c2d38287093611a419489d1134212644d3c31d134b3f040938f549347142476a49a190a6169c0178b39116f22dc300879889330de4017899b0932150c2a4899f0686250410f88130ea90ca601787cf06f20dcc42985730b5a169c24080a90c022ebc2ae863f037e15a41d8817900062454194871a933f0dcc0bc86f1065a0c9412b499b8d4e1b3c3bd4835805e1f3c1bc837310a615cc2d685a705a2266c2348b37104611bc23f81db015218044c5898d052e157413c85610c7e06fc1d283b102f21bf412b82ed042a0c9414986b90de2203c3fd843f133e3b642848834933f267c2848ed6933f433c4cf85530b963cea4cfc2b30f022c224cdc02f0f9e0de41b988530ae616b42d382d109361174290853f13362fc44cec6950d761bf41af89449337141429f86bf04ba1bf41d88945068e0f8c11881bf0ff217a48924999a05221b482248359c823a3441a90cc932f04b47c040c7805e031a139cf01020a39820edc435020a02a430081db0006265a11cc75f17e209cc4ba41db83b608e24cbc00d157615a22acc0a90c02156431f8568931b18045f0429b8c020a6c2b440c796ca2cdc2d687fd0a02148429f80c70145262e035866d03ba18042b445118a222ce24c4c14312f704b404c4919864624642d6828290f704a477e4555921621ec3fd85548ca716b43294977921a035430e496b907a05f4375809692c30d1c4b64959886244c2307c0710c1e082c0de49499292394a499c12b126525560938fa69293049c72f49379e72049c7cd4933825e3bd2440c12f1f4914c615888810a61242e40787f9126d023e047880691b3113c5f2887a918f00b459148bb885e458a02ec11300b922560968fb290f725fc424885122861eac49b47ef826202621b5c02d06d51c4e0d284f50912093a2d9c60f14a915160978fc0894344ac2504371825e3e4a09fc509118d015602a841d06260d941b841358b0e04fc276813487871a7411041f983f21fbc1e1444584c61a5c060847b0b6616142bc80a311b21c4c2a28b851786000459b40e18b6203f41ed855b0cfe10ec659403b9df23c0401d85b101c100ee01480fd0b62111401d855a90cb444c2574861858e025a229c69d08a51f7634b84528f6304b47b8477f825e3e3230bc6170d920f143bf478d8a0a032a040c01f0d2e02044924339821e0b1c19c408182b202023b1c0171215009601287b08c8b00a449945a38c22168a2cdc12d1f4d15ae26684a2889f0ac4264840c885b17a41d2890485171c3438c865b0cfe148213cc75f17e20e741a0422b812e0ebc4f782a6842f0e1c42c851113f2080c10b405f8c8a23b402f420d8d3a0a2a09ec7530e8504062f4918881330264322856b0132191411581010132191408dc37d0a6609e44b0873c8133262404c805f020240144c68f650b0e263a04cc05f0202265c227886a80c710b44ab405f93123fec32281010132401200ac02f0f9e214c47f842f002a19a423e800d06321c3402f80630666034c08d813c813300bc7b281271e16007c2c3813f06961e9c33480990799002645780090d210406080820d0c8a15ae097859b115d109601582fb16e908364c481018c8a0404106822ba0063fd41be802f0456286c11d420d8ad6040410684251fed0836080820d0c8a1d5e1be82e9068a1d0c1dc8757012e13641378650841b15ac080864505a2250c7f48f5f06fa22bc1748747068a00ac10683c9061e3ae41fb82f30a122cac0b88a708ad704042b5864505a23fba2b5c56b0c8a0b447fb456b928619143b1856b06fa2a3a2b5c2d1086a08b42b589428ec73f4c21a822d1faa1d8c3d5883a8ecb) (ReplayFast.packedGroup 6 0x9ac49d41a980d206a214dc66d0535113e1c986fc83d3006c0f4443b850e249a20ac3af1205100619388fc84830e7c120423984721d721ffc2fd09b10f4634f86f6877f15e43c743b5a3820efa1ccc66f09550e0621a800c86a71b344014349886a45fa170c3990b8d0a8e2ab85b685131a642bb408589b6021213dc3e30fd909be4c680870437169c32941f180ee0d2a051c0a30002238459b40a388f61a5c10d8bc28117028c46d8b8508421d7a02cc78100b100f623f84830ab100ce019849b007a07c4827808b132e0262045c3c100ee111c48e87e501164174110895706da0f841c0426d856e13441fd88708117022c26484c71cfa217c841408b8116421a11ec12d1f2107c601787cf06e6214c2b982d1093642bc0a081db8132054e0968fc0828310d41e08077088e247491682070376155c1f18153111e0db201ec141018200cc01e849b03b61ecc06081f1078201dc22382b711521f94207877506da07ec4f641f18f663ddc0938f16838704b47bb4141806600f424d81c30b6214a4070855f0cc2156c2f480070ac207c404c8289028107c62ad85610bd2127424d84350176182c280890f03de411c4da8e7283df0f0422382b702ae29540dd41c3806600f424d81c303b7032404c41c38386156c2af849d010e02ec2f4860b0ac241844da8f87093614040938f250a323a020e1c1c3056e414a0e1c5731f0e414c1e08077115206ec3ba81d7018f049c792403d89360b44063803d038602640968f7283870b44813802f0f9e0de442985ad0b7e0b4403b84d105360d240e1403d85a2126c01e809903b604b475941db85a2126c21a812d03de1c3428287fd101615742b081db1f2e3e8c2288fc7098e445489480be83b71f4442488331f4244540ed41ef90a600bc3e7812d0ae616b42df82d1086a11bc22e847f01520a5c0f78f971f4611442848fc72272131c0d08a9283df17d47d0913903b73f142288f94807b00f401787cf06f20dcc42985730b5a16fc168849b03b61c340e185210a7e211c26881f104721afc12e826f0dfa05e44a2869b068e0f8c11881bb024e1fe479389871e61076e01e802f0f9e214c2b985ad0b7e11fc24380a903b6180410382d1035b049c79a403d805e1f3c42985ad05a2126c0d681c3007a3aca0e1c70d0a4214fc4ce83b4835b1dec48e8f94807b214c01787cf0ae616b42df846f08fe02a4300898b040e396c7c585090b5d00ce019803d038606b42ad85871e42049c7c041c3806600f4766901d093641740e1855b0ac2113c73e8f81025a02642af85e905e624142b783a5024e07bc4868f20838700cc01e81ad8b62421a06ec1271e4100f6019849b007a3d9c096809901ba1ecc5de40dd89363af480a80dd0ab6157c05d85610bd2182c282886d094a407c42887ab08761404257853f055e1bc206ec5b1204100f624d8033007a026406e855b0abe0a242b085e9230605062328c6508de10fc41b884d025a21fc25240dd8b6203260968f868083254c632403d806600f428280c90abe021c24e85e908be129445880010abe182c143849b086a1484280867f0a7e0a8c02086950f121adc35d86cf0eb6120413d40418ab6158414385c50d36146402086930de227ac35d40418082417a064c033007a117423185b10b5a126c14385210ffa14042a0853f0192028c06e40c9886a1a543c486b70d761b3c3ad848104f6210c064834506820eec44440c98ae605e406440dd806600f424d85ad0a4214fc22e84630b62169c21a827903e225c435f825d11aa037413d884320c2254c4258e7e81bb10d4209841b06fe22a41a083a506da0374082823c8083113c73f403d817616c42d38287093600f423d8b3715ae22dc0fd81f10d9d00f605d85b10b5a169c411849b050e10d402086950f12263436780a90e1e11fc35b84690d761d6c1d18007000209ec18e8413065a0ccc10988a90a9e13bc1d284c1038617a401e82b1102102ee2ad855f08ca177430586010691010641185a70b5a16c40208469000e0a6c05481f101760d041a3814112a6422a0a0c28711f611c482f40bb800e0a6c054800104f20a1c52a89d102820dfc2078413077609ec17183910d7e24342a68b8f01750506143842108320e4c17186bf0a9a2e3c8fd80bb8176254c7678e3d243239fa05dc3091c6a23ec01a40418b6216b42d3847f08c202a40ed8601131615742b08c6f089e3a02019c49b0176026401987b104da0104429845d0a0a00bc3e7837906e616b41688287093610d406385210ffa140429f880b0aba15841ff81f11331010601787cf06f20dcc16888530b5a169c2348b3708fe02a414b85ad0b4e11fc054802f050e10d40a08693035a2fc420a86b50b02010439d426d825a3dd20a0c141205106b60d686b30e2214e20d6c6930de21ae41e9817d13d505061d485f5005e0a1c24d86cf0ef60d4c354825705da125c185832510520f2440781ad109e186c761407d825a3ef2019c0bb09360264019802f0f9e0de41b988530b5a169c168828708021c3429087fd0a02150429f880b0aba0b8438e89a707a2019412e826d11120d0c1d2873500fa0502170c02f0f9e0de41b984a7002a266c17086f0894f00bc3e7837905a212dc253899a896f12dc18583250de112de3aa88e709030cb4378440190a6169c01787cf05a202ec24d80990066))))) (q (q (q (ReplayFast.packedGroup 6 0xce06f8064802b005401980c102a6067407e84f3019205bc23041538182054c07e81971fcd03060cb80fd033a00cc00a802f018223d40a4886a832f065c07ec033019200542d88665065603f42ad80050bfa1ffc20e8cb307b5065e00a819d032e13cc061419d8b4600ca0cbc015006600bc16888f50b460524061416f806601ec36680150c2616940ff820511a2065c28985690c82140c054816f0bf5054e01987e7006607fc03c85a50c2600542d385ad033a06342b48641015214342a184690aba000413d84da818312a4019403d90ba4652019c015018208e40198f7d0066005406082390d321e1401e40c1802a00cc06081f920ed030601982d121ed00d6333847706921b3c22f8972802b00540648033018241dc017885311fe14740968099116e118c01a40c9810a10e41db855e802b032400a8153204203f419586130639054e00a80c9095200bc4578f73025a3f5a070c6c50d261dea064c01501c2054c19580c91f0e054c19588530b7e03a42d680a90f862ebc203c4171ec9054e19586130b4a01e40ff84a90aba157c2d385ad033a15a41f7818d006e09ec24f82790eb60d041dd837e81930cac0a980c8865716c407e855b0bfa1ffc45c8cb308c9054e01788af10a616fc09680e90b5a02a43e18baf131d03a6286847f0e19038600a80e102a61b3413680e90191054e0a980e1002a0c7430985a500f215742af80fd098215842d384e720a6422c159840c863b03242d8841d08c107be309807909a9054e07080151ef204b483080fd0c263f8a070c015005e22bc0a984a9201502ee01a8fb2807b049c78e4035824e3d1a00ac033002a4064019802f115e40d200ac033002a3b24019854f002a41dc2d8866101fa156c00380290c1638dc83a8529017600f407087410a4214042a0837503de14641d183091272412c73c8035159a101a00ac8530b5a00bc3e78a5506f20dcc2d388af0066153c2188fb3002a049c18e8f46802b00bc457803302861f3c1b988530282049c00a8f46863b1a6c082852b089e025c49080a90eaa0cac331847f063a14da2a7c0990066153c04c812d1ef9153e0198853025a1472254c1ff0b4a184c429877b0aba16b425483ef0e19119623f87c281d316c407e888b0ab6181c36b8465196603a2265c6470d7105263c284f3005e0f440a443d58cf217dc2f641eb87a21162090cc310f0a0d84220869f07aa0d0426581eb02420eb437483e923e22cec1bf4015862600544cd453993260d0440f836d08220f22291c55f127a156a20cc4410a46161c8c4855b079a079c2d3892d08324652060c5b1172a0304315412186c20074090834089a3307c1b186a306860fd44be837e83f3199400281f909a113fe363826c89e71e141b08c6b003a1a2c1a083f506fe106446a8913048613fc00e836104da13ca027c04f1f4113fe1e48321075913ce16589ce89df17a448244db8492278412544d18b6210742ad856d01c1129e3f2836c85af06b47ca423d8132030e096841680fb1a9c8ec404f824e3cf2021c2d70085010633b866f0b4e1dda019c041018600bc16888530f9e169c688804f00660d8c8884033809e01f4451803280fb01040278957093600cc0a1838900fa02620f0c1271eb1013e061802f0f9e0dcc1bc81e1047a30c43b48257043a129c009804f0e35129e061823d005e05240f0814305a2010406e887b1ec9098e27f83b4809f00bc3e7837910a616b42d387a7088209c402780a8847b030c0f082d10286126c04c804102a501f6020807d047a04b47ce89531ee10786061802f0f9e0de416880410862098c0f080330c4e129a25bc0a503ea0d6c3b44329865a095a0f0c26301860b44020849b002a1a7c3c289a4802b214c01787cf0ae60dcc2d682d10282078400a83290e1a1484280853f133d078601788530f9e15cc168837302820de42d685a7096e1c344d081e0896f1484280853f096d098e061802f0f9e0dcc1bc82d1008200cc1318477094f26940a4836118d61ab41ee83c888ef1ea4412809684c700cc24d80c310a600bc3e7857305a2010413182070d9e1dec1e881491349081e1e08077113a081c412882c882f04a478040dd824e04b4785407d80fa401a061c0dd09a2030c253849b0082037426880c308ee105c23044778b62156c23b80e0894f015423040dd81ba010424d84d10b62198421b841d01c2088c019441d8ab6107423bc57d08ed03760208f81094e037226cc2f30add031e0638f868627162420e85a7062503260648fe686270c4c169836511ed1346020908689570f042238077090222a424f835b104e20f2253c04100661e1c82e4497875a0dfa240c3c1056e1dd4454446382ba46243268b3884c7006462f4041893601040fc826288c3118441f8ef288c3049c0968f0284c7010411c8263024e3e1a131c6990f0a3c9211cc699086209ac2df802f119e095c0d7866503da199c348823912e21ae418a835b042907e606086650d321e1400280e0826f0064002410b886200a4009810b00190106019804105a207e413181371ee5098e24d84451f4104de0fc813705a207245428f94826f214c2d682d104c600bc2df849b03f2050c09b82790f9e470404c837302523bfc3d384410f7107e624d8988808300cc131849b088a11840968f831ece07e402081c288c3126c0a1809888bf) (q (ReplayFast.packedGroup 6 0xefc233403b802a00b401a8931019208841a5866902ba462434e8071026a069a01ac015005a10c401a8041010e16b410d8679007a01cc228808b0076013c60d82170d3213442558238809f00d400a802d010e086c01e816f04de026404580c28077005401e8073006a09bc08587a50402120404c8895006a09bc085803d002a1e941008073090202642188451011600b4027812d1ee600ec73083f91f89022e2188035007a114400a8073005a021c10d86790b5a01041c180550b062ebc295802504f218ec3ea809f02be11741a0834511c60d5c1dc868b05f20e343e5403d806a022c00a802d010e00f410d867900821a643bd8315018d022e01e80c7002a00b401a826f010e00f410d87cf06f2106421c823c807b00d400a802d010e086c020844101160c1c3e78379007a079420c408b806a0054016826f0122256c21888230402009400880d304b209748298e81204241dc4259060806b022c049803507b601f410b80c680fb01f41ed408b81260054016803500e60e041ed801304e205040458015005a01cc1c08013013204b4094803a8127005401a802d00e610c48b283db004a01f6222908680bb0374203403580fa024402e8015005a10c460d8035016e024c0c582770241024e05b809300fa024400a802d0862306c02e8035018e199c42987cf0c92113c1bc87df0b4e16b404b83d506b60f4c05487db06860a5c3788505074a0b5c05d80d109923f048cc82b503c102de03e8091002a1124063409380fa013c048c015005a10c460d87850292055406f405d802a00b4218807d183600d400981eb0c86259402e80df20c23a048468fe720ee423c1418f2480fb01f40488349210d02468638091018e42bc049829301a2236405d409390a616b42d38015005a1f3c1bc837300fa00d40348093133606e420b817d093211ac0ee80b7066e1bc2049c143076d024684381db0122214c2d38015005a1f3c03e80350a5612642354091802a00b439587ce80fb01f48434035802a00b41898197012601cc1ed8381006a1114011827f02820a5433c8581111e0fc434586e506b2222404882f9067100d60fc803509a1024e0fc83130126031c01ac3630686307c1fa832b0069024e18980c703f20c4c00a802d022e024c04c8293009e04b47ca8fb31cc203047804093822e024a0cbc1f90626005401684310f4a258c0cb83db04e2050404c895f20c241dc8108f251d02423c26488c310921eec89089072115065e4b180150f4a07e403e905320c241dc81082051d0101f60cb807c81bf005401684311836037c0a4423984721f5210bc5ad002a10c442d802d18360bfc083844f042e272442242838bea15c44da4277802a01d428a8965050624d211cc45d04f2238a0c5c7e70b5a169c00a851503f2247c30985f70ab9048600a855f0ab6148c2fe84550bee08e428140df803a048202ec0150026190c016843118360484618885b010e037c2d385ff03161de41de849706820d5404b827700b90c5634c866704d6308c32481ed0ebe1ae4181809706b60c52227c02d0cce1f3c324817906f21a1a224cc310cce4704324809687f344843e0889a82df00541e0844702de14ac21c84a6813f0054016807307020bfc0838387139203b41bc844f013e27e21edc015005a021a141c45d07b5022e00a802d00e60e0428a86cd0dae22b411c852d04da181c22482830ec202842a3808b191105061e088a90fca0fe40a04445802a00b421882ff020e0e1c3b2876d04060cb44d74271802a00b42188107070e1d9406f837904e210e410143078cf20054016895b0a56160c5d7863b079a000c0af881f068a112418383c901da104c092415f8cc6080c0af835706fe104c1fd812501d910e603886010762077e0ef81c0883b1a542c0835f0e75106601687cf06e6113c04b82fb0ea9105e00a802d0f9e0de41b988530b5a169c03481b902fa0ecc3ef86f0822f005401687cf06f20dcc429898d022e0fce0bc89688127005401687cf06f2214c03482950766024a14ac01500d200b42d385ad0d560a5405443db802a00b448c43b7802a00b43e788530b5a470410785a707660ed419d87790bfe03fc376846a876700b417d84010ea90cae00a802d0f9e0cac4294349802a00b4311851510a612a43ed867911b90cae40d811712dd08e611c80148403121c411849d002a1e94019c02d0f9e09d43398921040200ca18ec8b1118108e603a86c50471081600a802d09ed065e00a802d0f9e282c3ef80df06e60de42a9407d802a01f406f80750a2a065a03ec015005a10c43e78a0b01be0dcc1bc8097012601f42ff83b2812722242c083f081170054039808b005a145436687e9012621a430382050a06045414141ff803223aa031c44500c507e60ff81f8847300540168515040a08e2168c38b01d9022e45d801480c70054016804101fa22dc0318015005a010407e847b16462cdc1df87dd011611aa137c015005a010428a852508d216b44914135803e04d420c42398976024c6a984dd0c0e1f0c3ea85a7090907fe4c680150c26169406f846b234e157206fc015005a037a0fcc0150a2a0fcc292868b0b5a23742c0888e833b15d444f41978bfa246a045c4f1011505be00a802d04dd037e06f808682a71b141f940fd805a144206fc5ad0b4e0054249846a81831324425892f0a61) (ReplayFast.packedGroup 6 0x40e0de85c90ad1023615e84d3011903e603c80d68187006c03581a509ea1c4c24681b303ae277a056c8650fed029e158850b095d027e2848eda813b1f5c41d40938c96167c04c4091886a1e22019c03303c2024405688ed13024402048c02b115e027401981e1047e027c218802b014e030c07c90a521de42fc02b809300d24a0c7db8127012103e6053809d018600cc0f0809f01f2424c7c7810312b623c2081c09f047e4284015882f1d0a26443fc8233068e428c21283b481f3030c053809d0066078411f90f103924302061c0a70066078406181070f4e0de420c9036814f029c0f08033013e0dc405381e10192027401980f90206256c885802b0f9e10940cb83b512de1a2c1a383970f3a25c4319814511c5040e0f081df019200ac04e80a701f2015c75240f9825e3e7a053c0c903c202740ef8033047e027c01581e523821f3c1b980a7009e282c3d28193076a25bc04b84fd068e1e9c21482f50d82131c5ed81032471029e0f08033013e07940538069215e0784019802b0f9e0dcc8e0823f084a065c20c83b512de1a2c1f1839712e2238c24180f90fdd029e0f08033013e079485781e1006600ac3e791c10192027404f823f086210940cb8419076a25bc34587a7068e0e5c01182f512e218cc471921504ba11bc04c80a70d0507960f080c9013a077c0e480fc83bf077c01981e1047e013c87b41df8066078411f90f7084a00cc0f0809d005647043e7819712de0ed420c83730d160e5c3d383e312e2238c24181df00d20f7c07cc0f90c1e02a20efc431004648541ef409d83c223b40f081df013a44020efc1e111da078404e854481f3181407c81de813b00ac04e41db868e25b404c41d9915e3eea0d0c59b1fe9065e015842504c61f3a031cfb7024e3d2a026c1d90381012611982b11d2d00ce01581a1009202b40ed895b009a07940318073006621640cb838680c7026445790a9115e441c0d38e9b0bea0ea4031880f101a213c40a87d10e021dc20f2c0ad005622bc81d404d809a076a0cbc775032d076e056802b115e4382056c0490fde02b4026c0490099065e03982ff00561f2c1c589f9032e2212056c049005604c44578ffa8093068401580ad115e07340f081db03ca40ec8548049005622bc87880571d3507960ed81a1005622bc038834b2181076e01588af034207340f080ad0092076c0f281e9025e3e520f4c12f1f66015c73041e5805622bc06441db805601c41a581da83c300ac45790e1005622bc0eec12f1f5d076e45780fc839b01c4015801703ae20f43e7869b06e6025c17d83290dd506b6056807305fe00ac42c83870efa0de4200822a834300ac0d088af1e9e068401588af0f45069e45790f0834304ac097802b115e3c02024c0490099067e0978fb082d704b47fd414d829a05aa0cec1271e9d05361bc837307e5052e26586ba822b19fc24881150632019207ec12f1f4103ae78881271ed9028e017847b15ae2c8c59b87190cb6028c669409d8d2e03f423d88c711c6176438c4053805e052c36682ad1106053417b821f01d648c41528900809b00bc45789650a4a145403a870d0f9e175c10185b907660bbc32a87230971012601788af00e210c490a85250a2a1c3402985d7009a16e4306820b009202740de41978ce2083a0c9c02f070a0cd43ef4067839a0a0416f806683170f0415b844713ae24343058a5482df1d0c396873c82bf1d5c1be8533137a002600485e30e8502b617f82b7088e26bc1bc80ad070d057627682a082ab182c28d414980360d3a0a0c6cd00f6103c20d830d0cf504ee00388ae826b1c3c05441218342067c4824117805622ba04dc079013504364448340821719bc2b440ff88661b148d64003800600043e988df01ed037e15185bd0cba06f2045d113109a022a062c4e306ee0a04062813b0f862234229848d0756156a06ec01f110e0d4424487c32311034e350822081970d04065874281a30eec19e40c180de0302066c3c110bd032e1a387490e4d03260978f72818f15f418d40bb8c2615742af85d500f215fc2f980ba81873c4c0938f6e8183139400d81e906021bfa05ac001000e14b41a9841502320b1c30380650e1602d205dc479097102de00180070c61020e07d8083057a097436e88190e12326a04fc6cb057d024e00a8e8903923a62048c0151e7207247a5408b8c36142417980cd08e501763e280ca809f017402740578992015a043c4c90562060203ec12f1ef9018e158829080bb12742f5873f0339014e038801508da03bc10585ba806700cc21888a500520e1c42c876500a6080c40e4057909628cc12e880f127e1d52019c48704ea043424e84870066208a027c015129d01060958f22807b09043ca403b825a3dfa01acc351221005600a802d0cc200f401a80c900c600ec00a802d00e60e04010807c807700d406480630082008400a864300760172020c03b006a032405d8015006a010402b85a701fa22da020c04f006a032404c8015005a24c401e803b10a623fc4ab80fd0b5a1e641df88d301a20a4c2f480ff0082021c7ca8f011f963f241d485ca810f06b40f088b10ad5015e00a855b0fc615e445b404f807600d400a802d11fe255c07e8391116e1e6407f8538808300b40d98453000611743ea403d8076005401680351262032402b847d0afe15e431481930916))) (q (ReplayFast.packedGroup 6 0x1ecc87440a7802a029a02dc015213e424429982e9115e0df43a181fb073a016c1b64057802a015c15b826d06fa42ec0f080a7824e3d1204dc533115e0df43a1875703f6280c3a3405b802a1ecc84d4057893625ea027c0990242142417984d90f9217a41d287788013012400a800900ae013c7d28437002a016c3098079013e3eba02dc05b00ce005404185331f623d7c1a383a901c5020e00a8fae80b70054366815f1f5d013e00484370092005402790d70a660ba4457837d10421d0c1a384d700020d143a4839d074a434c3ab8753212e020c1b6812d08e60264403809f10de06c40cb8728809f015c00484370092005404d804f0c2607bc03c855d0d8a158404f909f143a43b425c82b300b5027e2af855d0baa0a6c299837d0e860f5c39785690b3a075c13d404f802a026c027816b0a660ba41be8743068e0d141ce83a50792101420983f7025a19443db80ff1ff1026e00a83530a5a01ec309812d1ff614cc1be80ad0e85015e004804900ae029c0c7813b002a1844161848f0d92189434085610e2a39747c6887d0562016e260840c80af050c2d1897a8013012400a805700b63e947cc80490012019c00a8fb11f5e026c29988211ebe0d1c26b80c5075210147d54009802a1b347cc8faf137a2b5c299837d0011019e00a8f8c80b7015c02480150b463e9202bc049002a015c85b811b21ad015e024805700b6026c09680668137184c03c855d013614cc174837d0e860f5c1ce872f0ad2055c1b6409b8c26157403c8015217628742f984b880cf00547f78ffb0a660df4410834709ae0d1406283a5080a3fe202dc0152122427c29982e9115e0df43a181fb073a0db406e909a80af04b41a986130d9a00547f78ffb15ae05fc299837d02dd013e00a812d1fd10126024804f1db6013c024809a80a7046430e4049809e014c02490e11f4e43441be809f061e04b47fa82b710421d0c1a2909907460e9417987c902ca05c44e34049805e22bc0278fbb005e013c029804900b622bc033802f086242a4096805701323a6c082819c80b70124029804f00ce00bc457802f0a1204b404c805b220a131c506846f05162072033c02f034d013e027812f1d5a00bc45784c5009f014c027828700ce04bc061837d115e00bc0d08fb0818704bc7d7804900a6030c027812f086200bc02b8131025609cc04c406780a6019c02480c3009e04bc7d7812f03923f144c08fc08187014c09780a7814e3e92041d0fb11da4352027c083104204bc7d7812f1042013c7e04083810604bc7c6802f115e3e52041c053025e020c0658fae810701240298431005e22bc0618e331f6604c404c812b123a016c7808fc50706020c73040c3805e22bc7e040a7805e22bc7d940a3868a028c1a0405380a6029c76d8053014e026e01788af1dcd014e02980a71f4e029c01781d880a7029c0248053013643841be8533068a0d1c1d2840521ba03fc86d409b805e22bc096900501364414070910081370bcc1598875024e3d3c04d87631c8e079474d405380a6438484c837d018502b61ce80ac80a700bc45790a900a622fa053c0a706fa0d141d28341068e22bc01780070e860e74056812f1f1a038e2028fab01fe3ea2056c2ad0d9a02b2053c4c5025e3ebc024812f01c604c4179802f08663d9403c812b1e02026c0828e331cc2029c15880fb09a612bc7e288090d8a459c3c6819481c704c47b280531f29030e03d82ad0d9a1d0c1a08345073a02b61ff81690ca1028e1a383a50809019e3b587ee8093012428f8049018623b40568067014502b602480ac81873b4c0978eaa815b23b4776405f8cb2084a024c04900be03a405680e301fa438c85c90d1213210bc04a8697013e0bcc2e7809921c20df445786910a6604f400386cf068e030c0458e8f0fee0b6207ec05f0092038c05680fd06fa067c0d0c345074a22042f7812f120a3e32071c05f015a0c3c02481a121a2027c870837d1f4e1c1c15b809901c617c444c41a1815a017c0ee80cb86fa0adc3f740ad81d2017c02480ad06fa03fc0d081db21c6426486e813d05e6437c065887483b7017c07480ad0092067c0d080ff06fa04f41a283a5025e3e347d68fab08e6032e3c0880710de032a0d0c6cd15ae080a07ec05f03b903a602f81f8815b017c0ee90e080bf00bc45780ad00be028c07e90c080b71b1c01783c100ee0b3c43882ab00b60bf410f809706e648c2056c05f00ce23b486080fd00cf03a40178697016e2cdc23d88ed00ce1c641cc88e280bf23b488088ed0a8901260d08049015a080c4c081db04023e6c85f812d05e6017c4b08470840300bc0978f9f1f420df41f341db950a1b8a056cad7132a1b2c1008205015a3e9c86e82f3025a076c23840ad825e04c40568fae840b1dfc84c420191da028a024c1a1009242f40978f9c809301240fcca4321b502b63b5809880930804143899511da00bc2a28fbb025a017c4b689ed068e07e4056804884032a148518a8507d50686364861703422b5c5fa86c915ae23b410090c08343068430b88ed0a8a2f3a101cb772171080630b879a8343185c0d0861702622612045c7c70115026e219809a83f320bc21d90a483d301e4362870283cb134c28541e18d1608820efc435070506ce2f48568832f15841e64149885e0522041c4c910621c8404141458b120f32083c06f0df5) (q (ReplayFast.packedGroup 6 0x542044147805e012434f826b028e233c611839707f609c2140c04904b23b8207ac26b01e9087e00e869f06ce05cc10f824684ff22f4386427b83ae224c19085e10b2619b4301856884f30014137424b84960f6209cc365027109de0f9804884e72c0c258875e83db307c0f6837d127509c618587110d7109be76f801508e9051e13587a9059a1b1c0a382c103c6091212cc667115e0df42998223068a095439e424b802a3b1a121c269129509067bd812f20cd08fe7bd80fd825a3f72068c0fd06f2034211ec69f0492092c16d876880af015c82d421f8d3e087a11cc39b073e0922119c1ad04571ea4412866711dd00f601e8fe48437086c8404185a0d60af473b403d826241ea008c0110842061401e421f8ed205cc1b4421b825e3e2210bc1a5209906b60d6804881e301c40784205825e20e20ffc1291fb906960978f7682bb020478f40b780763f82040c1271efd015e0978f78803700547bf862f016e1a5c23d8e3101023ddc0ff8ea900363df40b58e5905e603ec0958ef30f5a0e3c26083171f05006e24d862f03fe3aa40408f771c6211ec00a8f7f0a120bcc00d8f890bde015c07d8ad71cb20694367401b81023ddc0ff8ea905e614243178e3108f61a5c00a89811f0616d472c801b02ba478422b88db098218f42ef836f1ece00143c3859683ff02dc00a81ff1efd020605b80151efe02040ffc02d03fd02060408f7d1d5211ec34b80b7002a3dfc43181311eb604ac0ff84cf1de600047c4859123c217bc7c285610c3621244378451088e3e0c1a38792810300547bf86cd010220e20ffc12b06963bca063c31b018e160c0ff80a8840712f43ec84ba8403137c063818d03ff1f0c1eb41e5a0f6076e0978f82804b10d4012416b803613945e14059879a15f42b0859501be01641ba834707d1040e0b58ef902523d7a037c06f03ae184c08141d980a6075c00b831f016604640e4405380a60d5c0c2832080a71a6c0eb883d012e05f402941c985c61ac41e541a987be07220b4c375086a260c03a861302d21a6c0eb855f12ba0f5c04b81bd0b52043c07280e7031a06a2091c7970245038e00c80e2839319f409388c8838b17bc43341b187821e420d3c3c1056e1f9418241a1878201dc0e0419f88661fc20cec1271f71065e095812f1df906564008fb482e3008435284db07c605c20c7c8cb0c3105c63a5877308b505be1ad894482d704b433a416986f6055a0b2c15f002a2284291415f8aba17e40604159802a28620abc3bb0689051601081c4827b00741b08121113a0d0c1a083af139e0e5407e413b858a091c19382a6824307fc165806d0daa1a2c34c8243053a0aa41a0839310f2205a07ec0fd139d046e1b0834106860fd400e81d70d360c84489887907d104361d28c6a820317bc4da408f89a6023a07ec94d07d1023e15a808f0fc103a63fd884f09922f1c4bf40e382f6091a06ec01f0b161d42065c06909da14d2064c5bd0b9903160988fe280e701cc4ac408589b60fa202dc01f124a163c042815900b5010e2178042806b10dc01a40c3802a1c62060c0150e2902b63338476814f005450e40a3802e1b9a04fc015180d026e019901a8013089c004403380660122045c565225d013e027808b0092406a045c04915e5019e00b806b03ae0c8406b839507d1010e08281a509ea075c03580b300860c7a02ed229078a2e242d9890c80b716ac8c1405780ba1292027c015202e0126027804911da00247b6812f00b5013e0278009002a03ac3d9902e809f013c024804f00120054819404f80ae00240278ec10012005475f404f80ae00240278f6f002a3db2027c37d00ae002402d801501d60dd437a804f204a1d5c344404f86fa002402b805b068a0e9429984d7002a04b47e8804f013e13bc815405b91da40b202bc00900ae04bc4768f6c80af002406440498012032481d40098092019c1be8345115e000429984d710420ba400480150fd6016c3a1839d00ae027c2ab81b1079a0db43a98edc80b70124033837d068a14cc41082e90012005404d8743073a016c328808b050e0f2420982851d5a028c07f897a81470df405183ec8117019c1be8049068a026c3a185330fd60ba41ce805b0ca2145c0048015011605fc768409b8092019c29984d7001200540c7808b813204b4756408786e60432033c00900920054770405b87ee0ffc1e44057873a07ec1b687b31405013e29984d7002a184c14d83d7013e15a48c480c113a90026024805b010e019c02780a700ae10dc004849b0a120bcc2e78099015a020a043c05b00ae002424d8049025a026421b8015010e14cc457837d1042135c0008345013e0e942f481b1120a26f409382a3079a3ca2043c509002a10d484f8953010e43b474985d300d6022c41b81271e8a005c0eb83cd028a15842be84a1087e09e487484c108de1a4c18f86b70dc21a4202dc05b009200547d787571f51016e02b8009093601244bd8015056e09b4223837d0d8e0d1c876809d024e3a4c0c58f44809f0124004849b028602641c4812d00ce126c0a1804e80af002402480570136016c03380830a660ba4457837d0e8607ec1a2839d074a0db40808904814f00547d8409b802a3e6202dc01501363eba02bc0090936012402b812d0132016c0538015217602b6299837d09ae0d14216809e814f012408d80a7002a) (ReplayFast.packedGroup 6 0x363b181d700d6005c006889306421784021827b0b26035427480b280871d8c0eb80170d1e01940db804323ad00363b1835706ba0d9400680a3008e187418f80d509d2164c3378a5500b2055c04b40598ec6011c30e80d5001a028c1b2831f09d201642c94047801a028c2b080df06ca06ec1ae83470c2e046c15782e30086073419683310c061964260859307de177c35f80cb203900361b2811b06ba0d5c3b1843303ae01ac00b8047001a0b8c0218413039a0cb4198841f095a017c51e83a30d7e1a9c348400d83ae01ac00b861d001a0354369919500b3104c415405383ae01ac2f4895d037a0ec41dd803f00a6187418f80590ec613a406a806506ae0d9404b811900ce028c085919480cf17a44ae806b03ae06f42c9866f0a5d019644983210682178448b405980a6187418f85470bd225741d8803f077601ac0eb81bd09f219b433b863d0509014e00580df00fa17a4021c76312ba0ec408d82e306620cb4210806b03ae06f406f80170086256c51e80e707d212fc1b2833b0d161c1c0a59068808725741d8811b05c607342608421055e00fc1dd83a500d6075c0de8b8901be013c021834706ca06ec022c0ab209a41548288279208d010e06f806b064209ec1a0826100ce0dfc4629068807f002c06f811b03ae01ac03e84e50171002e005803f0642075c03583410d3620f41ca8096801700fc44983210bc2126c06f81d700d6005c0058c5f020a161c1a18341038e0e9448b81bd0bd202c4140400b8936062c01f8893039a18f42608421082615844b680df03ae01ac00b804306964a0c0e3800b0bd2186433884f902fa1bac896813e808700fc1a183a50682126c0c581cd0842224c19085e101be075c0358017122e475c02280470662085c05885e9037a037c24d818b007e0d040338893038e113435d9068807f075c035835706ba20f404b81cd08260164021849b03ae01ac00b803f0cde17942f380650426256c375832d06621afc02940658cde19dc90f80ce80a7037c834403f808605440eb80170486037c1ab83650086054424d803f12ba0cec032806b03ae06f44ae8017046a15a410e814f00a621da032c01713da011c45981d1210d00fe24d80590316010c06f81d700d6005c2f480650cb224341d2811d13da05a406b803f016241220b4c04302a2075c00b8234823b126c021805900ca19c431c815103ae01ac00b84f900a608d2032c639015218640dc84ed050648a202cc04302a20d741ab83470236075c03580170aba20f42f48097079a0734007816880870d741ab81d700d6028c021857d107a025c0e6805903720ae430581bc80b30d741ab806b03ae010c41e8097039a130400b80a30b06161c17580150ac2037c1b281bb068e126c08d84f9023a150c8eb82af065a01940659023202a016480f40cba472417c831805d8f0218b2021c0a306ba0d5c24d811b03ae01ac00b818b0196010c10e800f108601740d383bb03b2014c04b81b30232110c8eb832d00c9032e0c5835d06ae046c0eb806b0c7a0c7c0e6883d02fa0b8a021c0a306ba0d5c24d81d700d6005c02180cb12d606ca065c35d06ae075c035801713da162c06580a90c1e082c0d381bd0776195c04b810f0dd60c9407941b386ca0d741ab81d700d6164c41e867f012e13e40e6404381460d9400b81b30b2627b402181da817302e40e682e283b7046c02780df0936062c1a3805d034e0e940ed904d080a41ea0edc1db080a06920d9c0df0146075c03580170cfe162c12784c100ae028c337856103ae01ac0d9912c850b005c1218212850705440eb80170676257448686390cb213e452a867f0487003c11a41cd83ae01ac00b80b3065e0c7a0e3c34106420e5444985e10686046c0359195043a003c0a781d900a621dc52a41a783ae01ac00b895d121a196430c86770c6e18e405180b3007e08d20c5c1d7099e0f040d0890d0cb2186431b863911260c7c1ae82c7034d05a6006804f09820abc0e384a2820b01ac0eb883d086a0414121818a81bf046c0e6804880df15f40eb806b002a184c037855f02d2037a140c015209109fe00a821684f3170c3c0889110e61b7a138c73700910036035861d007e0032137c12f003509a61d48fdc84871a6c22383c106ae21844bb42398c16082c912422984724652103c991121506ee7c2906d002a06ea09dc0210d4a01dc1e082070276069a0e0c1ef08c106ee097907c82430d84090407d80fa41cc00a9064801f0874392400d801e0874006405f8382017c0dd400b801625e209fc309086210cc187824b085e416447d813e843b10d410e843120ce04bc431421d8d1a116401940278cfe1d7c10840138cce004c013826902f60d841ad876705e2199c10e825682f7199c12183410d5a0f441bc817a81871f3455080c2826f0d8c1358c23059204dc11441938c1200bc3ed85210cde18543e640a583260124052826f049300044578237983e117c1bc89728327012413c80a58092067c38e827105020a1c0c980490d3e116413f823705060294142823d0c420cfa052c69f0eaa02944ba824704920eb417342878092051e467837d028d08de024827105021a7c22c819304fe0a1c3aa82370de10a1e02486ef0de20b5411b830b06f225d2142c8130de109fe017827f0a02196c33787cc85071a7c166829e84e30a04024802f0fe6)))) (q (q (ReplayFast.packedGroup 6 0x25c02f808106860224076811300ca01bc12b40898572107c0604081800201bc12b8001009201bc040833b0472001c0088015236e12cc19980f10a36020e29d86f0810301c403b83450f5e094c199806501e2107c05340018002001e1dd91be800300040f6816f0d3e1e14333807702e61da4057815f0062180427d86f10f9e085412b400182de1a7c3c28667000e0004015829b04a220f403dc1730ed2091a03bc8af04b201ba004c01500e607a4004902b0d3e1e143574009802a01dc0044073802a01cc4a1819f0092045c7fd4077822e435a039c07300ee0054027869f0f0a040a03bc117025a020a039c0150012045c0968fae80b3004400a8551209201cc05180591e360f0c02b8f7b004a39dc46c807d0d8a07bc07e4073802a1a7c3c28ba880d7265436184351a6e01cc00a806a80e7012408b806f00921b0c3e7807305f6098a039c6c300de1f3c8e0884100921e8412b826308020cb419a833300d201cc10780c101e617fc3a786f080e70ae434280f280db1da4071406585a203da02fc2fb0606025a02ec02b1835015e00a905680a323644a98e7e809b03cc023c2b9041d01160f1816680870de43e740318ce219fc0ac401180620044056837907720d12020c1930cfe0054061403581a60582018c1ad0021009e018869904d6052c4a88027185d00c634c805f0db6254410840179de6002c72c4011808a04bc021801100ae006c7c04011808a04c4008801701320114097803109fe3e0a018c043002200c405e801700fa00b41258029008a131c095813100ca02640058035094621243dd812f1cb220c47184031802e004401880990262011201ac077008a004400b807d0bd217bc07381a3078e013406b4031808600c400b807d099e0f04073804700ae01442648035019a061a01ac01700fa010c02380570782133c0738051098e011401a800b0081014600b807d008a17bc021812b011206ec3478064808f07c410280458062005c03e8047008a01440a48e7b099a05d483d4051808a13040238043006200045e19078808b005c03e8011008600c404d805d0052027c7bf8e39025a3f8405f803110921eec0288105008a291a02ec031008e00ec7f081f102b9011e018804700a23c7a023c031002e011c05b4011808600c4113805d01aa3c7c09e801d00e610c4402802900da01dc1b0801106820a341a18825084d0176095805180620202021c2410063005401880b11ced00c603f8031002a010c35280210f0e1e0c78d835b027607fa021c01700fa01fc01880150aa2028c028906b030a13340218f1b04424624479891d0bd224b425181f72281010e00b807d002a014483584cd00fe154405181850062014c0dd834d0f3e010c3fc80e70f7e447c049405182ea00c2021c2bd00b900c600a8ba9002e01f400a90570aa2009473b8f7b025a3f7444e826d088e028c3638347013a41aa012c0150161005e00b823300861b340e04017808601ec00b80df021a1b3401886130856046c46885030cee0092018c2330086005411f4025802a031c06480a8802f005c1198043002a41ba00bc043046601ec0598031004a0804063801702821b5c29e82c7016a01ec36684d50246014413e82e105760e842ab874480a3158c02840318086077c00a82330062010c0858233002a1b3439880c720dd042e1198043002a08048374017802e080406386d70a8206d2021c10b0466010a08dc66d0ce2183442b410d821608cc0868042823315ec39c85d90ab50436119801502fe1a4c834410b8aa2042c115803280bf099c02f410b8a5a0f044f141079cee134c83541059cf6002c78f40e78436005483840e5821a023a06fc01f125246240f085870f7a181c0f38a0709c207f425d40d381a6465206cc223026d016e34b805a81af210417240678822019a05ec0bd1811003e007827680ab1a3c169816d00aa00ca05ec0bd009d02d605a81de81ab03545798073003a04ac03240d5809e04c4097812b1de622747ad40d3a32e176c40e40cf8cbe197436c40cb80663d9a05cd05700af005402b40b3803a0482035c43500d502c65d4800b047d02ae1108ba88147026c00a901680df00ac024406b845a41a2033c40f07fa073a032c0151e3e04bc779405f8db61ae2029c05303f6005402f88af21d1017e02f8059802a049c7bd40538b0a156c35080530bb21cca029c0590b0a014c2ae405f828a07ec06980151e863c6c0248425029a040a02cc6a10ea64512029c0150986156a023d05b00fa002c267889d078239ec840809b0d1e13240dd90670862011483c834308a20d1c02e907a808b0abc15e81b10d8e41ea021cf7f025a1d647f0403f86c208a40ad400d8e3e03ba005c0df001601f4006861300de1572006c1d7001a0f040d0818b121a19640cd876301ca1742006c00b01be01f4035800d03ae005c3628d5309d61d8c059810701b215043228202801b003434d803e801b002c06f807d0c2e014c06f811b03ae01ac006890d112e06f41d283bb0c1a010c027804704f606ec1a38357012e0734260804503ca0acc8269055208e18d445585c2808f1d8c0eb806b002e0d9444980650b1a0634059404380d6075c0de86030c2e005c51e804706420fa4021839505a5011e48683bb00d6075c0de8897002e0d5c04b81cd0dd6043c3fa88d701e5010e44988f90641) (q (ReplayFast.packedGroup 6 0x1c099809b00163f84082801700fa03e430b8e3901ce41fc83c80ff0272242c83d81bb0f7e1fec2698781011a10f401c822e802f0004002809b0266002c7f081050562006c00384c9002e092c103890b00521efc5238e38802f0004099800b1fc20414002809b0036001c0168206800b00040998005002e0034002c00500fa0d8400e801b084631ac0cf9083074a023a002c01d06c2001434f8782800b000400d801d06c200144b68c6b074a023c01e40058002007400281bb06c2006c07381c501ca41ea00dc00301710036099800c802f041405b400d825e005c4f1400780020902001c0010006006c003862f0481001e00f80030036001c84390691cfa11f41068029210611a4282802500fa0c74006402580521dbc0e9401f8006006c3c390170c5e407200dc001041200ca001c001000600cc07a801b21d2000400186f30065006e0008003003e004400380330d4a00bc06e80010066010c1b08025007d003600884370019000e00d800304de2ccc001401b914e000e00090790002006c00187870135006e000907e800700040038e7b0022000c158801f20ce0dac5e1805b049613040c0807c8017000401d40078002002c3c3800700363f8c01d8787000e002c062801b8f0e001c005801b013205ac7ee401b80021e1c003813120ce04b400d400d800204cc004800b001a007c011800300661bcc352802680471e1c011402786c2414c84f866708b200bc1f48043004b087c26d40238002008a006c6c10019005600686c10002003400480151e2e00cc0128f330ace009c79b85ef0202022c7288f3100320b744848f2e804f1dac79a4025800207b4019401580020054011c03303490056005836112da007400281a50de642d474381c5216500360008f2d209a00540194009801a002200ac6f321510036000878b001a0c42007c2490009003600080330de60d8406d85448013070c7ec4003a09a0006000804b00ae0092000c02500ee002402580250002004400a8373004e01242128003001e0254339827507ca0bb4006827300b20184147880f217603a486b807502121ed401881590e2e0c8c35f400d809609d43398095001e0de41b98425012e0004008869501220154444841d12de28bc08a81190d9e097c3da80a8800700941bc83730096009c0248425012e01bc00080110006014c34a809100aa0534444841d12de011c08c86cf081601d423c802301de044405087c30971000e025802506e6009c024842500de0de4000801504e6003434b8ad7126201642018003024a00dc02387cb00d201d446680a6806f000400880bb02861b3a001c04b0d2e00043388489018200dc35b8457170a15340788002801b00941b9827306f2012c0138049084a025c0378435009a1a2c131806500a219e433880310182260c34d80470c3e01d4287800d0e6101460258001002a1c5c02886be80cb0054025802506e6009c024842506f201bc026868b04c6000400881c9012e0974201807300ca07bc038869b01d601ac86b4065802a10d4012804900de011c0348685014e146c25a809300c901a607980f700d227e2039c6790ce200c4060869b0c3e011c2878760809b09cc04b804b00020164201807311c61adc018853f0a9a1a6c0264073802a0c8c24a853d0a9619c46f740598d7a052a013c04b0002005434c81f304d603640a58273004e0844057854900a1002601280770011015e1a2834104e20d5412a405186461252012c011002a412400a906f009600547bd8025037624ac5d34025802a3dec025802500a2405c2118ba680a3000400a906b1cee0ad402c805700a2041c03e840d0ac2157416185e90c2641c413483a680b3005434b80aa80970054025807721d1012e00a9068800f368c0244001802a0004003804b001607a4357404b800e01cc02c400780b2000403b849b01021a7c3c28237096e060c003804a8103126c02c800100ee01240378081013a001c04183b10112027c17d808700bd027e034801501da03dc0888155014d020e0038069002a1f9411c896902fa043c21282fb227a146c2258082813b01640008049002a01bc21a80939306040a040c059000201246d1806f086a260c24d8077009601640378081013a016403b806f000210d402489831b4600c40af86010c1602a419182730332024a04ec05900de0124003801500ee000421a898301d6368c034825d11aa05f4035805f049a207a035c03102be180430580a90b82126c00a851b0bd2064407b841f03560d0c1a382310ff2213c25284a30a4e1c0438285071bf2289c10c8ade8013004400a909e8003016403b80090936000404e806b0132027c1e18011002a427c00a8e93002a40cc00a88d92175027e00a807702523d12035c34300d600441a0837907920f7403b869f0f0a08dc4b3804a813b01640008009093601dc21a80930d261a4404e86670f0a08dc135804b02961b84057409d812601640008015009201bc21288550f9e0de404b835d0205024e02c80770139012e03581648003002424d800100de012c040c3730f9d012e004849b000201240378435247601dc040841b128a0d7c40f843907620f8413982390126012c126809d0d2606640a583230269027600a90e8809703c42d081250096095a049c015093643a400a851b0e1e020a040c001009201bc038800700ee) (ReplayFast.packedGroup 4 0x308c4a3814b06f208540b9835b0489002634f807a800f000404d812f019500160088017000e0014017802d13e60022003c03100520014011843703d6001c00a4031800a00bc2188029116a0022016c02d126600c2016c01d005300a41128030802b00c4011843702560052011c001005a1b0401189328073034411e4037879e099c132802f00421884022825b03a900d601780cf00ce084a018c001005b00b400188f0805b00047c740298002089c0198026802b0054795402780060814000815c804b00040d4401b8cce072c1ad806c802f000400b89550002005c0018f40802f2ccc03b81dc801b0004019826b0eaa1c344e18288800b0004008821680070004001800500660d8406d81f880070014001800b800200cc1b0817a8007000c0028007800200bc019801d0cce01541b08034800b0044002827f000d0016006801700fa002c00d8005099200942aa804e804b006c005801700fa0014003802d040e2bca00bc01b000a001c00b804f12b6193c0a98e6908de407c00fc29909a60ad437c874c802f005c006c00d0015005e003800b12161fec00b801f01f2278a00fc007003638ec0708e3f1c7a04e426991590375005e00d80070562242c3df87fb002e134c005812f1f0603847c04017887a291c237864f0495002e000801b000a))) (q (q (ReplayFast.packedGroup 3 0x1c740a38f48801b000400180130056001400680a501f601fc017801f0e3a15c42148015000200bc03b8189018619fc08f88e502ee3ed200fc0010056003c0ce400d80023914721802f0029001600186d1000a11bc0068028800b00ac0018005000200bc2188025116a2522002c01f000900660178019035e23d403b8040805704ac097800300ee3c0200ec027000e007433380170c9208ea00ec01d0cce00ac1bc835b00be1da412b40298002065c0ca401d8002199c0018649068605e40d4400b843e103c34f8367003a002c1b081f50071008e0018163000224da004c667047a0d6c0044015801e01dc333869f04d6) (ReplayFast.packedGroup 2 0x9941338379003600240028097006a05c46188025000200cc010866b0d4a00dc03c81bf031e195432b86d8800b0004008803306ce0d841bc800b00360212001c017000e009c011801d000a00ac0098003003200044a4400580020014015800300c60004001802b001a00540078f4c802b000400680030056)) (q (ReplayFast.packedGroup 1 0x143c3815c800b000400280330d4a005c01b8344800b0004019842f00120174010923b0d4a07ac002802480130044000803300421a9400b8459079e) (ReplayFast.packedGroup 0 0x9c00180010065000e1138003000e1e1c00282050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43618 : (runProg 6 (evenMask 217) (s43618,get4 s43618 0) p43618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h75 h89 h119 h121 h126 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s43618 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R Z7466 u59 59),(R u65 Z19 65)⟩,⟨Z743,Z5067,Z743,Z743⟩,⟨(R u32 Z1627 32),Z5832,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2328,Z6610,Z2328,Z2328⟩⟩,⟨⟨Z261,Z3826,(R Z7617 u19 19),Z261⟩,⟨Z1039,Z5249,Z1039,Z1039⟩,⟨Z1851,Z6044,Z1851,Z1851⟩,⟨(R u112 Z2482 112),(R (R Z6969 u19 19) u59 59),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z360,Z4762,(R (R Z7821 u52 52) u59 59),Z360⟩,⟨Z1188,(R Z5479 u126 126),Z1188,Z1188⟩,⟨Z1975,(R Z6198 u35 35),Z1975,Z1975⟩,⟨(R u55 (R u51 Z2804 51) 55),(R (R Z7186 u59 59) u75 75),(R u55 (R u51 Z2804 51) 55),(R u55 (R u51 Z2804 51) 55)⟩⟩,⟨⟨Z590,Z4904,Z590,Z590⟩,⟨(R u32 Z1419 32),(R Z5649 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2168,Z6348,Z2168,Z2168⟩,⟨Z3163,(R (R (R Z7326 u19 19) u52 52) u75 75),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R (R Z7499 u19 19) u59 59),(R u65 Z71 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5107,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),(R Z5864 u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2346,(R Z6672 u52 52),Z2346,Z2346⟩⟩,⟨⟨Z286,Z3862,Z7660,Z286⟩,⟨Z1082,Z5288,Z1082,Z1082⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6082,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2556 113),(R (R Z7025 u52 52) u59 59),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z403,Z4802,Z403,Z403⟩,⟨(R u32 Z1219 32),(R Z5506 u126 126),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),(R Z6238 u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2959,(R (R Z7221 u19 19) u52 52),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z631 9),Z4933,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1457 96),Z5720,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2193,(R Z6402 u19 19),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7360 u59 59) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3654,(R (R Z7555 u52 52) u59 59),Z173⟩,⟨Z927,(R Z5171 u127 127),Z927,Z927⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5934,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z6847,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z309,Z3881,(R Z7752 u59 59),Z309⟩,⟨Z1119,Z5330,Z1119,Z1119⟩,⟨Z1924,(R Z6118 u19 19),Z1924,Z1924⟩,⟨Z2680,Z7088,Z2680,Z2680⟩⟩,⟨⟨Z472,(R Z4837 u127 127),Z472,Z472⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5554,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),(R Z6274 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3046 u115 115) u121 121) u127 127),(R Z7258 u35 35),(R (R (R Z3046 u115 115) u121 121) u127 127),(R (R (R Z3046 u115 115) u121 121) u127 127)⟩⟩,⟨⟨(R Z669 u73 73),Z4984,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u89 Z1509 89),(R (R Z5752 u126 126) u127 127),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2242,Z6456,Z2242,Z2242⟩,⟨Z3380,(R (R (R Z7386 u52 52) u59 59) u75 75),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z190,Z3733,(R (R Z7595 u19 19) u59 59),Z190⟩,⟨(R (R Z1014 u19 19) u52 52),Z5211,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1800,Z5998,Z1800,Z1800⟩,⟨(R u48 Z2456 48),(R (R Z6930 u59 59) u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z341,Z4742,(R (R Z7780 u35 35) u59 59),Z341⟩,⟨Z1142,Z5433,Z1142,Z1142⟩,⟨Z1955,Z6160,Z1955,Z1955⟩,⟨Z2764,(R (R Z7143 u35 35) u59 59),Z2764,Z2764⟩⟩,⟨⟨(R Z509 u73 73),Z4869,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1341 89),Z5581,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2136,(R Z6316 u35 35),Z2136,Z2136⟩,⟨Z3103,(R Z7299 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z714,(R Z5027 u126 126),Z714,Z714⟩,⟨(R u96 Z1556 96),(R Z5801 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z6544,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3451,(R Z7416 u19 19),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R Z7476 u52 52),(R u65 Z27 65)⟩,⟨Z749,Z5075,Z749,Z749⟩,⟨(R u32 Z1636 32),(R (R Z5837 u126 126) u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,(R Z6624 u59 59),Z2333,Z2333⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3830,(R Z7624 u19 19),(R (R Z268 u2 2) u5 5)⟩,⟨Z1044,Z5263,Z1044,Z1044⟩,⟨Z1856,(R Z6052 u19 19),Z1856,Z1856⟩,⟨(R u112 Z2487 112),Z6994,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z378,(R Z4767 u127 127),(R Z7834 u52 52),Z378⟩,⟨(R Z1197 u119 119),(R Z5486 u126 126),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u55 Z1993 55),Z6208,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2840,Z7195,Z2840,Z2840⟩⟩,⟨⟨(R Z612 u75 75),Z4912,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1426 32),(R Z5671 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2172,Z6362,Z2172,Z2172⟩,⟨Z3180,(R (R Z7331 u19 19) u75 75),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R Z7529 u59 59),(R u65 Z118 65)⟩,⟨Z894,Z5118,Z894,Z894⟩,⟨(R u96 Z1656 96),(R Z5869 u126 126),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),(R Z6704 u59 59),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z290,Z3868,(R Z7671 u59 59),Z290⟩,⟨(R Z1091 u81 81),(R Z5297 u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1900,(R Z6094 u59 59),Z1900,Z1900⟩,⟨Z2666,(R (R Z7055 u19 19) u75 75),Z2666,Z2666⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4808,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1235 96),(R Z5520 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6246 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7229 u35 35),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z647,Z4942,Z647,Z647⟩,⟨Z1486,Z5727,Z1486,Z1486⟩,⟨Z2218,(R (R Z6416 u19 19) u35 35),Z2218,Z2218⟩,⟨Z3326,(R (R (R Z7364 u35 35) u52 52) u75 75),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z177,Z3661,(R (R Z7569 u19 19) u35 35),Z177⟩,⟨(R Z933 u81 81),Z5183,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1752,Z5958,Z1752,Z1752⟩,⟨(R u48 Z2405 48),(R Z6869 u52 52),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z4512 u127 127),(R Z7758 u52 52),(R (R Z322 u3 3) u5 5)⟩,⟨Z1125,(R Z5389 u127 127),Z1125,Z1125⟩,⟨Z1931,Z6130,Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R Z7099 u19 19),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z497,Z4851,Z497,Z497⟩,⟨Z1322,(R Z5558 u127 127),Z1322,Z1322⟩,⟨(R u112 Z2073 112),(R (R Z6286 u59 59) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3052,(R Z7272 u52 52),Z3052,Z3052⟩⟩,⟨⟨Z680,(R Z5001 u127 127),Z680,Z680⟩,⟨Z1516,Z5769,Z1516,Z1516⟩,⟨(R u48 Z2253 48),Z6466,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3388,(R (R Z7395 u59 59) u75 75),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3758,(R (R (R Z7599 u19 19) u35 35) u52 52),(R u65 Z221 65)⟩,⟨Z1018,Z5218,Z1018,Z1018⟩,⟨(R Z1814 u115 115),(R Z6008 u52 52),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u48 Z2465 48),(R Z6946 u19 19),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z345,Z4746,(R (R (R Z7785 u35 35) u52 52) u59 59),Z345⟩,⟨Z1146,(R Z5453 u127 127),Z1146,Z1146⟩,⟨Z1959,(R Z6170 u75 75),Z1959,Z1959⟩,⟨Z2779,(R Z7158 u52 52),Z2779,Z2779⟩⟩,⟨⟨(R u9 Z516 9),Z4876,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1350,(R (R Z5586 u126 126) u127 127),Z1350,Z1350⟩,⟨Z2146,Z6324,Z2146,Z2146⟩,⟨Z3109,(R Z7308 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z720,Z5051,Z720,Z720⟩,⟨(R u32 Z1575 32),(R Z5809 u126 126),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R Z6564 u59 59),Z2295,Z2295⟩,⟨Z3456,(R Z7425 u35 35),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3525,(R Z7486 u59 59),(R u65 Z63 65)⟩,⟨Z774,Z5094,Z774,Z774⟩,⟨(R u96 Z1644 96),(R Z5848 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2338,Z6636,Z2338,Z2338⟩⟩,⟨⟨Z275,Z3845,(R Z7643 u35 35),Z275⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z5276 u127 127),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1863,Z6064,Z1863,Z1863⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7004 u35 35),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨Z383,Z4774,Z383,Z383⟩,⟨(R u32 Z1203 32),Z5494,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,Z6216,Z2010,Z2010⟩,⟨Z2879,(R Z7206 u35 35),Z2879,Z2879⟩⟩,⟨⟨Z618,(R Z4920 u127 127),Z618,Z618⟩,⟨(R u96 Z1440 96),(R Z5692 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2182,Z6374,Z2182,Z2182⟩,⟨(R u55 Z3225 55),(R (R Z7337 u52 52) u75 75),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3620,(R Z7534 u35 35),(R Z139 u75 75)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5146 u126 126),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5874,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2362 48),(R (R Z6766 u19 19) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z294,Z3873,Z7679,Z294⟩,⟨Z1101,(R Z5305 u126 126),Z1101,Z1101⟩,⟨Z1907,Z6102,Z1907,Z1907⟩,⟨Z2672,(R Z7065 u75 75),Z2672,Z2672⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4817,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1242 96),Z5537,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R (R Z6258 u35 35) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2992,Z7233,Z2992,Z2992⟩⟩,⟨⟨Z654,Z4957,Z654,Z654⟩,⟨(R u89 Z1498 89),Z5733,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2229,(R Z6424 u19 19),Z2229,Z2229⟩,⟨Z3335,(R (R Z7369 u35 35) u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z182,Z3670,(R Z7573 u19 19),Z182⟩,⟨Z979,Z5187,Z979,Z979⟩,⟨Z1757,(R Z5966 u75 75),Z1757,Z1757⟩,⟨(R u48 Z2410 48),Z6905,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z329,(R Z4728 u127 127),(R Z7769 u35 35),Z329⟩,⟨Z1131,(R (R Z5417 u126 126) u127 127),Z1131,Z1131⟩,⟨Z1942,Z6138,Z1942,Z1942⟩,⟨Z2734,(R Z7109 u35 35),Z2734,Z2734⟩⟩,⟨⟨Z501,(R Z4858 u127 127),Z501,Z501⟩,⟨(R Z1330 u25 25),Z5563,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨(R Z3078 u52 52),(R Z7278 u52 52),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z694,Z5014,Z694,Z694⟩,⟨(R u32 Z1531 32),(R (R Z5788 u126 126) u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z6484,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R Z7402 u35 35),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3763,(R (R Z7604 u19 19) u35 35),(R u65 Z231 65)⟩,⟨Z1023,Z5227,Z1023,Z1023⟩,⟨(R (R Z1839 u35 35) u52 52),Z6028,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u112 Z2474 112),Z6952,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z349,Z4754,(R Z7801 u59 59),Z349⟩,⟨(R u55 Z1163 55),Z5459,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z1967,Z6178,Z1967,Z1967⟩,⟨(R Z2784 u126 126),(R Z7173 u75 75),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u9 Z524 9),(R Z4888 u127 127),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R (R Z1381 u19 19) u25 25),Z5621,(R (R Z1381 u19 19) u25 25),(R (R Z1381 u19 19) u25 25)⟩,⟨Z2156,Z6332,Z2156,Z2156⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7314 u52 52) u75 75),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z735,(R Z5055 u127 127),Z735,Z735⟩,⟨(R u32 Z1580 32),(R Z5813 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,(R Z6574 u35 35),Z2313,Z2313⟩,⟨Z3467,(R Z7451 u59 59),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3564,(R Z7493 u19 19),(R u65 Z67 65)⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z5100 u126 126),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),(R Z5858 u126 126),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2342,(R Z6656 u52 52),Z2342,Z2342⟩⟩,⟨⟨Z282,Z3858,(R Z7653 u35 35),Z282⟩,⟨Z1072,Z5281,Z1072,Z1072⟩,⟨Z1870,Z6074,Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z7017,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z391,(R Z4783 u127 127),Z391,Z391⟩,⟨(R u32 Z1212 32),(R Z5502 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,Z6230,Z2021,Z2021⟩,⟨(R Z2891 u119 119),(R Z7217 u19 19),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u9 Z624 9),Z4927,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1450 96),(R Z5704 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2186,Z6392,Z2186,Z2186⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7353 u35 35) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z7547,Z160⟩,⟨Z922,Z5160,Z922,Z922⟩,⟨Z1723,(R Z5891 u75 75),Z1723,Z1723⟩,⟨(R u112 Z2376 112),(R Z6811 u19 19),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z298,Z3877,(R Z7734 u35 35),Z298⟩,⟨Z1112,(R Z5309 u127 127),Z1112,Z1112⟩,⟨Z1919,Z6110,Z1919,Z1919⟩,⟨(R Z2676 u115 115),(R Z7073 u35 35),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u9 Z465 9),Z4827,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1250,Z5543,Z1250,Z1250⟩,⟨(R u48 Z2050 48),(R Z6266 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2996 u121 121),Z7250,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z664,Z4971,Z664,Z664⟩,⟨(R u89 Z1503 89),(R Z5746 u127 127),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2238 u75 75),(R Z6440 u19 19),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3352,(R Z7380 u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z186,Z3708,(R Z7589 u19 19),Z186⟩,⟨(R (R Z986 u81 81) u115 115),(R (R Z5192 u126 126) u127 127),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1762,Z5982,Z1762,Z1762⟩,⟨(R u112 Z2431 112),(R (R Z6919 u19 19) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z333,Z4736,(R Z7775 u35 35),Z333⟩,⟨Z1138,Z5426,Z1138,Z1138⟩,⟨Z1950,(R Z6148 u52 52),Z1950,Z1950⟩,⟨Z2754,Z7136,Z2754,Z2754⟩⟩,⟨⟨Z505,Z4865,Z505,Z505⟩,⟨(R u89 Z1337 89),(R Z5571 u127 127),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2130 u121 121),Z6304,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3092,(R Z7285 u59 59),Z3092,Z3092⟩⟩,⟨⟨Z703,Z5022,Z703,Z703⟩,⟨(R u32 Z1535 32),Z5797,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),(R Z6534 u35 35),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3433,(R Z7411 u19 19),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3814,(R (R Z7612 u19 19) u52 52),(R u65 Z238 65)⟩,⟨Z1031,Z5237,Z1031,Z1031⟩,⟨Z1846,Z6036,Z1846,Z1846⟩,⟨(R u112 Z2478 112),(R Z6963 u19 19),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z353,Z4758,Z7809,Z353⟩,⟨Z1177,Z5474,Z1177,Z1177⟩,⟨Z1971,Z6186,Z1971,Z1971⟩,⟨(R u55 (R u51 Z2794 51) 55),(R (R Z7179 u35 35) u75 75),(R u55 (R u51 Z2794 51) 55),(R u55 (R u51 Z2794 51) 55)⟩⟩,⟨⟨Z573,(R Z4897 u127 127),Z573,Z573⟩,⟨(R u89 Z1397 89),Z5634,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2164,(R Z6342 u59 59),Z2164,Z2164⟩,⟨(R (R (R Z3154 u121 121) u126 126) u127 127),(R (R Z7322 u19 19) u75 75),(R (R (R Z3154 u121 121) u126 126) u127 127),(R (R (R Z3154 u121 121) u126 126) u127 127)⟩⟩,⟨⟨Z739,Z5063,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5819,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2318,(R (R Z6595 u35 35) u59 59),Z2318,Z2318⟩,⟨Z3495,(R Z7456 u35 35),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3514,(R Z7468 u52 52),(R u65 Z20 65)⟩,⟨Z746,Z5068,Z746,Z746⟩,⟨(R u32 Z1629 32),(R Z5833 u126 126),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2330,Z6612,Z2330,Z2330⟩⟩,⟨⟨Z262,Z3827,(R (R Z7618 u19 19) u52 52),Z262⟩,⟨Z1040,Z5253,Z1040,Z1040⟩,⟨Z1852,Z6046,Z1852,Z1852⟩,⟨(R u112 Z2483 112),(R Z6973 u35 35),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z366,Z4763,Z7824,Z366⟩,⟨Z1191,(R Z5480 u127 127),Z1191,Z1191⟩,⟨Z1976,(R Z6200 u35 35),Z1976,Z1976⟩,⟨(R u55 (R u51 Z2805 51) 55),(R Z7189 u19 19),(R u55 (R u51 Z2805 51) 55),(R u55 (R u51 Z2805 51) 55)⟩⟩,⟨⟨Z591,Z4906,Z591,Z591⟩,⟨(R u32 Z1420 32),(R Z5651 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2169,(R Z6352 u19 19),Z2169,Z2169⟩,⟨Z3165,(R (R Z7327 u19 19) u75 75),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z87,Z3613,(R Z7500 u19 19),Z87⟩,⟨(R u112 (R u96 Z822 96) 112),Z5108,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),(R Z5865 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2347,Z6680,Z2347,Z2347⟩⟩,⟨⟨Z287,Z3863,(R Z7667 u52 52),Z287⟩,⟨Z1083,(R Z5290 u126 126),Z1083,Z1083⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6084,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2557 113),Z7028,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z404,Z4804,Z404,Z404⟩,⟨(R u32 Z1221 32),(R Z5507 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),(R Z6240 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2962,(R Z7222 u19 19),Z2962,Z2962⟩⟩,⟨⟨Z634,(R Z4936 u127 127),Z634,Z634⟩,⟨(R u96 Z1458 96),Z5721,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2211 u35 35),(R Z6404 u19 19),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7361 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z174,Z3656,Z7558,Z174⟩,⟨(R Z930 u81 81),(R Z5177 u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1749,Z5942,Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R Z6863 u52 52),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z310,Z3886,(R Z7754 u52 52),Z310⟩,⟨Z1121,Z5345,Z1121,Z1121⟩,⟨Z1925,(R Z6120 u19 19),Z1925,Z1925⟩,⟨(R u113 Z2712 113),Z7090,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z475,Z4844,Z475,Z475⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5555,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),(R Z6276 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3047 u115 115) u121 121) u127 127),(R (R Z7259 u35 35) u52 52),(R (R (R Z3047 u115 115) u121 121) u127 127),(R (R (R Z3047 u115 115) u121 121) u127 127)⟩⟩,⟨⟨(R Z670 u73 73),Z4992,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 Z1510 89),(R Z5760 u127 127),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2243 48),(R Z6458 u35 35),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3382,(R Z7389 u75 75),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z191,Z3735,(R Z7596 u19 19),Z191⟩,⟨(R Z1015 u52 52),Z5213,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1809,Z6002,Z1809,Z1809⟩,⟨(R u48 Z2457 48),Z6932,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z342,Z4743,(R Z7781 u35 35),Z342⟩,⟨Z1143,Z5434,Z1143,Z1143⟩,⟨Z1956,(R Z6162 u59 59),Z1956,Z1956⟩,⟨Z2770,(R Z7152 u52 52),Z2770,Z2770⟩⟩,⟨⟨(R Z510 u73 73),Z4871,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1342 89),(R Z5582 u126 126),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2138,Z6318,Z2138,Z2138⟩,⟨Z3104,(R Z7300 u75 75),Z3104,Z3104⟩⟩,⟨⟨Z715,(R Z5028 u127 127),Z715,Z715⟩,⟨(R u96 Z1557 96),(R Z5805 u126 126),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),(R Z6548 u52 52),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3452,(R (R Z7417 u19 19) u52 52),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3521,(R (R Z7477 u52 52) u59 59),(R u65 Z30 65)⟩,⟨Z765,Z5078,Z765,Z765⟩,⟨(R u32 Z1639 32),Z5843,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2334,Z6628,Z2334,Z2334⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3831,(R (R Z7625 u19 19) u59 59),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1063 u5 5) u17 17),(R Z5266 u126 126),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1857,Z6054,Z1857,Z1857⟩,⟨(R u113 Z2507 113),(R Z6999 u59 59),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z379,Z4769,(R (R Z7835 u52 52) u59 59),Z379⟩,⟨(R Z1198 u119 119),(R Z5487 u127 127),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u55 Z1997 55),(R Z6210 u52 52),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2843 55),(R Z7200 u59 59),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R Z614 u75 75),Z4915,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1430 32),(R Z5678 u126 126),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,Z6364,Z2177,Z2177⟩,⟨Z3181,(R Z7333 u75 75),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R Z7531 u35 35),(R u65 Z126 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z5120,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1657 96),(R Z5870 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),Z6708,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z291,Z3869,(R Z7673 u52 52),Z291⟩,⟨(R Z1093 u81 81),Z5298,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1901,(R Z6096 u59 59),Z1901,Z1901⟩,⟨Z2669,(R Z7058 u75 75),Z2669,Z2669⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z4811 u126 126),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1236 96),Z5524,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6248 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7230,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z648,Z4952,Z648,Z648⟩,⟨(R Z1487 u25 25),Z5728,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨Z2223,(R Z6418 u19 19),Z2223,Z2223⟩,⟨Z3328,(R (R Z7365 u35 35) u75 75),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z179,Z3663,(R Z7570 u19 19),Z179⟩,⟨(R Z934 u81 81),Z5184,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1753,Z5960,Z1753,Z1753⟩,⟨(R u48 Z2406 48),(R Z6871 u52 52),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z4620 u127 127),Z7760,(R (R Z323 u3 3) u5 5)⟩,⟨Z1127,(R Z5413 u126 126),Z1127,Z1127⟩,⟨Z1932,Z6132,Z1932,Z1932⟩,⟨(R u113 Z2725 113),(R Z7100 u19 19),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z498,Z4852,Z498,Z498⟩,⟨Z1325,Z5559,Z1325,Z1325⟩,⟨(R u112 Z2074 112),(R (R Z6288 u59 59) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3068,Z7273,Z3068,Z3068⟩⟩,⟨⟨Z689,Z5002,Z689,Z689⟩,⟨(R u32 Z1521 32),(R Z5784 u126 126),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z6468,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3392,(R (R Z7397 u59 59) u75 75),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3759,(R (R Z7600 u19 19) u35 35),(R u65 Z225 65)⟩,⟨Z1019,(R Z5220 u126 126),Z1019,Z1019⟩,⟨(R Z1815 u115 115),Z6012,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u48 Z2471 48),Z6949,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z346,(R Z4750 u127 127),(R Z7788 u35 35),Z346⟩,⟨Z1147,Z5454,Z1147,Z1147⟩,⟨Z1960,(R Z6172 u75 75),Z1960,Z1960⟩,⟨(R Z2781 u126 126),(R Z7160 u52 52),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z518,Z4878,Z518,Z518⟩,⟨Z1353,(R Z5597 u127 127),Z1353,Z1353⟩,⟨Z2150,(R Z6326 u52 52),Z2150,Z2150⟩,⟨Z3115,(R Z7310 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z721,(R Z5052 u126 126),Z721,Z721⟩,⟨(R u32 Z1576 32),(R Z5810 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2303,Z6568,Z2303,Z2303⟩,⟨Z3458,Z7427,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3528,(R Z7488 u59 59),(R u65 Z64 65)⟩,⟨(R Z775 u75 75),Z5095,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1645 96),(R Z5849 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2339,Z6644,Z2339,Z2339⟩⟩,⟨⟨Z276,Z3847,Z7645,Z276⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5277,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1865,(R Z6066 u35 35),Z1865,Z1865⟩,⟨(R u113 Z2549 113),(R (R Z7007 u35 35) u59 59),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z4775,Z385,Z385⟩,⟨(R u32 Z1206 32),(R Z5498 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2014,Z6224,Z2014,Z2014⟩,⟨Z2885,Z7208,Z2885,Z2885⟩⟩,⟨⟨(R u9 Z619 9),Z4922,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1444 96),Z5693,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,(R Z6378 u52 52),Z2183,Z2183⟩,⟨(R u55 Z3226 55),(R Z7338 u75 75),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R Z7537 u35 35) u59 59),Z141⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5147 u127 127),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5879,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2363 48),(R (R Z6777 u59 59) u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z295,Z3874,(R Z7685 u59 59),Z295⟩,⟨Z1102,(R Z5306 u127 127),Z1102,Z1102⟩,⟨Z1911,Z6104,Z1911,Z1911⟩,⟨Z2673,(R (R Z7066 u59 59) u75 75),Z2673,Z2673⟩⟩,⟨⟨Z459,Z4821,Z459,Z459⟩,⟨(R u96 Z1244 96),Z5538,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R (R Z6260 u35 35) u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2993 u121 121) u126 126),Z7235,(R (R Z2993 u121 121) u126 126),(R (R Z2993 u121 121) u126 126)⟩⟩,⟨⟨Z658,(R Z4964 u126 126),Z658,Z658⟩,⟨(R u89 Z1499 89),Z5743,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2232,(R (R Z6426 u19 19) u52 52),Z2232,Z2232⟩,⟨Z3337,(R (R Z7375 u59 59) u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z183,Z3672,(R (R Z7576 u19 19) u59 59),Z183⟩,⟨(R Z983 u81 81),(R Z5188 u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1759,(R Z5968 u75 75),Z1759,Z1759⟩,⟨(R u48 Z2411 48),Z6910,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z330,(R (R Z4732 u126 126) u127 127),(R (R Z7770 u35 35) u52 52),Z330⟩,⟨Z1133,Z5420,Z1133,Z1133⟩,⟨Z1943,Z6140,Z1943,Z1943⟩,⟨Z2748,Z7130,Z2748,Z2748⟩⟩,⟨⟨Z502,Z4861,Z502,Z502⟩,⟨Z1333,(R Z5564 u126 126),Z1333,Z1333⟩,⟨Z2084,Z6296,Z2084,Z2084⟩,⟨Z3080,(R Z7280 u52 52),Z3080,Z3080⟩⟩,⟨⟨Z695,Z5015,Z695,Z695⟩,⟨(R u32 Z1532 32),Z5792,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),(R Z6486 u59 59),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,(R Z7405 u52 52),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3764,(R Z7605 u19 19),(R u65 Z232 65)⟩,⟨Z1024,Z5230,Z1024,Z1024⟩,⟨(R (R Z1843 u35 35) u52 52),Z6030,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2475 112),(R Z6959 u19 19),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z350,Z4755,(R Z7803 u52 52),Z350⟩,⟨(R u55 Z1164 55),(R Z5463 u127 127),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1968,Z6180,Z1968,Z1968⟩,⟨(R Z2785 u126 126),(R (R Z7175 u19 19) u75 75),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u9 Z525 9),Z4889,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u89 Z1388 89),(R Z5623 u126 126),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2158,Z6338,Z2158,Z2158⟩,⟨Z3151,(R (R Z7318 u59 59) u75 75),Z3151,Z3151⟩⟩,⟨⟨Z736,(R (R Z5056 u126 126) u127 127),Z736,Z736⟩,⟨(R u32 Z1582 32),(R Z5814 u126 126),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,(R (R Z6580 u35 35) u52 52),Z2314,Z2314⟩,⟨Z3488,(R Z7453 u35 35),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3566,(R Z7494 u19 19),(R u65 Z68 65)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z5101 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),(R Z5859 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2343,(R Z6662 u52 52),Z2343,Z2343⟩⟩,⟨⟨Z283,Z3859,(R (R Z7654 u35 35) u52 52),Z283⟩,⟨Z1076,(R Z5283 u126 126),Z1076,Z1076⟩,⟨Z1871,Z6076,Z1871,Z1871⟩,⟨(R u113 Z2553 113),(R Z7020 u59 59),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z392,Z4785,Z392,Z392⟩,⟨(R u32 Z1215 32),Z5503,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),Z6232,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2892,(R (R Z7218 u19 19) u35 35),Z2892,Z2892⟩⟩,⟨⟨(R u9 Z625 9),Z4928,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1451 96),(R Z5706 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2187,(R Z6396 u59 59),Z2187,Z2187⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7355 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R Z7550 u59 59),Z161⟩,⟨Z923,Z5161,Z923,Z923⟩,⟨(R (R Z1733 u33 33) u50 50),Z5895,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2378 112),(R (R Z6812 u19 19) u52 52),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z299,Z3878,(R (R Z7739 u35 35) u59 59),Z299⟩,⟨Z1113,(R Z5311 u127 127),Z1113,Z1113⟩,⟨Z1920,Z6112,Z1920,Z1920⟩,⟨(R Z2677 u115 115),Z7077,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u9 Z466 9),Z4828,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u89 Z1281 89),Z5547,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2058 112),(R Z6268 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2997 u121 121) u126 126),Z7252,(R (R Z2997 u121 121) u126 126),(R (R Z2997 u121 121) u126 126)⟩⟩,⟨⟨(R Z665 u73 73),(R Z4978 u127 127),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u89 Z1504 89),(R Z5748 u126 126),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2239 u75 75),(R (R Z6444 u19 19) u59 59),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3372,(R (R Z7381 u59 59) u75 75),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z187,Z3710,(R Z7590 u19 19),Z187⟩,⟨(R (R Z988 u81 81) u115 115),Z5198,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1763,Z5990,Z1763,Z1763⟩,⟨(R u112 Z2432 112),(R Z6920 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z334,Z4737,(R (R Z7776 u35 35) u52 52),Z334⟩,⟨Z1139,Z5427,Z1139,Z1139⟩,⟨Z1951,Z6150,Z1951,Z1951⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7138 u35 35),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z506 u73 73),(R Z4866 u126 126),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1338 89),Z5577,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6310,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3093,(R (R Z7294 u19 19) u75 75),Z3093,Z3093⟩⟩,⟨⟨Z704,Z5023,Z704,Z704⟩,⟨(R u96 Z1546 96),Z5798,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),(R Z6536 u35 35),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3434,(R Z7413 u19 19),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3816,(R Z7613 u19 19),(R u65 Z239 65)⟩,⟨Z1036,Z5242,Z1036,Z1036⟩,⟨Z1847,(R Z6038 u75 75),Z1847,Z1847⟩,⟨(R u112 Z2479 112),(R Z6964 u19 19),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z354,Z4759,(R Z7815 u59 59),Z354⟩,⟨Z1180,Z5476,Z1180,Z1180⟩,⟨Z1972,Z6188,Z1972,Z1972⟩,⟨(R u55 Z2795 55),(R Z7181 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z574,(R Z4900 u127 127),Z574,Z574⟩,⟨(R u89 Z1399 89),Z5638,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2165,(R Z6343 u59 59),Z2165,Z2165⟩,⟨(R (R Z3155 u126 126) u127 127),(R (R (R Z7323 u19 19) u35 35) u75 75),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨Z740,Z5064,Z740,Z740⟩,⟨(R u96 Z1603 96),Z5828,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2319,(R (R Z6596 u35 35) u59 59),Z2319,Z2319⟩,⟨Z3496,(R (R Z7459 u35 35) u59 59),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R Z7472 u59 59),(R u65 Z23 65)⟩,⟨Z747,(R Z5072 u127 127),Z747,Z747⟩,⟨(R u32 Z1632 32),(R Z5834 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2331,Z6620,Z2331,Z2331⟩⟩,⟨⟨Z263,Z3828,(R (R Z7620 u19 19) u52 52),Z263⟩,⟨Z1041,(R Z5257 u127 127),Z1041,Z1041⟩,⟨Z1853,Z6048,Z1853,Z1853⟩,⟨(R u112 Z2484 112),Z6975,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z374,Z4764,(R Z7825 u59 59),Z374⟩,⟨Z1195,Z5483,Z1195,Z1195⟩,⟨Z1977,Z6202,Z1977,Z1977⟩,⟨(R u55 (R u51 Z2806 51) 55),Z7190,(R u55 (R u51 Z2806 51) 55),(R u55 (R u51 Z2806 51) 55)⟩⟩,⟨⟨Z605,Z4910,Z605,Z605⟩,⟨(R u32 Z1424 32),(R (R Z5652 u126 126) u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2170,Z6354,Z2170,Z2170⟩,⟨Z3177,(R (R Z7329 u19 19) u75 75),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R Z7503 u35 35),(R u65 Z115 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5111,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),(R Z5867 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),(R Z6684 u59 59),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z288,Z3864,Z7668,Z288⟩,⟨Z1084,(R Z5291 u127 127),Z1084,Z1084⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6090,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2558 113),(R Z7029 u59 59),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z405,Z4805,Z405,Z405⟩,⟨(R u96 Z1229 96),(R (R Z5508 u126 126) u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),(R (R Z6242 u19 19) u75 75),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2965,(R (R Z7225 u19 19) u59 59),Z2965,Z2965⟩⟩,⟨⟨(R u9 Z637 9),Z4938,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1466,(R Z5723 u126 126),Z1466,Z1466⟩,⟨(R (R Z2214 u35 35) u59 59),(R Z6412 u19 19),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z3318,(R (R Z7362 u35 35) u75 75),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z175,Z3658,(R Z7559 u59 59),Z175⟩,⟨(R Z931 u81 81),Z5178,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1750,Z5954,Z1750,Z1750⟩,⟨(R u48 Z2403 48),Z6864,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z320,Z4236,(R Z7756 u52 52),Z320⟩,⟨Z1122,(R Z5362 u127 127),Z1122,Z1122⟩,⟨Z1927,Z6122,Z1927,Z1927⟩,⟨(R u113 Z2713 113),(R Z7097 u19 19),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,(R Z4848 u127 127),Z478,Z478⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5556,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),(R Z6282 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3048 u121 121) u127 127),(R (R Z7263 u35 35) u59 59),(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨Z671,Z4993,Z671,Z671⟩,⟨(R u89 Z1511 89),Z5764,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2248 48),Z6462,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3384,(R (R Z7390 u59 59) u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z192,Z3741,(R (R Z7597 u19 19) u35 35),Z192⟩,⟨Z1016,Z5214,Z1016,Z1016⟩,⟨(R Z1812 u115 115),Z6004,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2458 48),Z6934,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z343,Z4744,(R (R Z7782 u35 35) u52 52),Z343⟩,⟨Z1144,Z5439,Z1144,Z1144⟩,⟨Z1957,(R Z6164 u59 59),Z1957,Z1957⟩,⟨Z2773,Z7155,Z2773,Z2773⟩⟩,⟨⟨(R u9 Z513 9),(R Z4874 u126 126),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1343 89),(R Z5583 u127 127),(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2144,Z6320,Z2144,Z2144⟩,⟨Z3105,(R (R Z7305 u59 59) u75 75),Z3105,Z3105⟩⟩,⟨⟨Z716,(R Z5041 u127 127),Z716,Z716⟩,⟨(R u96 Z1559 96),(R Z5806 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),Z6552,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3454,(R Z7418 u19 19),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3522,Z7480,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z772 u75 75),Z5091,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1642 32),(R Z5845 u126 126),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2336,(R Z6632 u52 52),Z2336,Z2336⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3832,(R (R Z7630 u19 19) u59 59),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1064 u17 17) u53 53),(R Z5267 u127 127),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1858,Z6056,Z1858,Z1858⟩,⟨(R u113 Z2509 113),Z7000,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z4770,Z380,Z380⟩,⟨(R Z1199 u119 119),Z5489,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2004,(R Z6212 u52 52),Z2004,Z2004⟩,⟨(R Z2866 u52 52),(R Z7202 u19 19),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z616 u75 75),Z4916,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1431 32),(R Z5679 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2178,Z6370,Z2178,Z2178⟩,⟨Z3182,(R (R Z7334 u35 35) u75 75),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R Z7532 u35 35),(R u65 Z127 65)⟩,⟨(R (R Z905 u17 17) u50 50),(R Z5137 u127 127),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),(R (R Z5871 u126 126) u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2360 48),(R Z6710 u59 59),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z292,Z3870,(R Z7675 u52 52),Z292⟩,⟨(R Z1094 u81 81),Z5303,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1905,Z6098,Z1905,Z1905⟩,⟨Z2670,(R (R Z7059 u35 35) u75 75),Z2670,Z2670⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z4812 u127 127),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1238 96),(R Z5531 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R Z6254 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2987,Z7231,Z2987,Z2987⟩⟩,⟨⟨Z652,Z4954,Z652,Z652⟩,⟨(R Z1489 u25 25),(R Z5730 u126 126),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2226,(R Z6420 u19 19),Z2226,Z2226⟩,⟨Z3331,(R (R Z7367 u35 35) u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z180,Z3665,(R Z7571 u19 19),Z180⟩,⟨Z967,(R Z5185 u126 126),Z967,Z967⟩,⟨Z1755,Z5962,Z1755,Z1755⟩,⟨(R u48 Z2407 48),Z6875,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z4692 u127 127),Z7762,(R (R Z326 u3 3) u5 5)⟩,⟨Z1128,(R Z5414 u127 127),Z1128,Z1128⟩,⟨Z1934,(R Z6134 u35 35),Z1934,Z1934⟩,⟨(R u113 Z2726 113),(R (R Z7101 u19 19) u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z499,Z4854,Z499,Z499⟩,⟨Z1327,Z5561,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z6290 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3075 u59 59),Z7275,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z692,Z5007,Z692,Z692⟩,⟨(R u32 Z1522 32),(R Z5785 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),(R Z6472 u52 52),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3393,(R Z7398 u19 19),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3760,(R (R Z7602 u19 19) u35 35),(R u65 Z226 65)⟩,⟨Z1021,(R Z5221 u127 127),Z1021,Z1021⟩,⟨(R Z1817 u115 115),Z6020,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2472 112),(R Z6950 u35 35),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z347,Z4751,(R (R Z7789 u35 35) u59 59),Z347⟩,⟨Z1148,Z5455,Z1148,Z1148⟩,⟨Z1963,Z6174,Z1963,Z1963⟩,⟨(R Z2782 u126 126),(R (R Z7161 u52 52) u59 59),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z519,Z4879,Z519,Z519⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨Z2153,(R Z6328 u52 52),Z2153,Z2153⟩,⟨Z3121,(R (R Z7311 u35 35) u75 75),Z3121,Z3121⟩⟩,⟨⟨Z723,(R Z5053 u127 127),Z723,Z723⟩,⟨(R u32 Z1577 32),Z5811,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,(R Z6570 u35 35),Z2310,Z2310⟩,⟨Z3460,(R Z7432 u59 59),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3531,(R Z7491 u19 19),(R u65 Z65 65)⟩,⟨Z777,Z5097,Z777,Z777⟩,⟨(R u96 Z1646 96),(R Z5851 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2340,(R Z6648 u59 59),Z2340,Z2340⟩⟩,⟨⟨Z277,Z3848,Z7649,Z277⟩,⟨Z1070,Z5279,Z1070,Z1070⟩,⟨Z1866,Z6070,Z1866,Z1866⟩,⟨(R u113 Z2550 113),(R Z7014 u59 59),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,Z4778,Z386,Z386⟩,⟨(R u32 Z1209 32),Z5499,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R Z6226 u59 59),Z2016,Z2016⟩,⟨(R Z2887 u119 119),(R Z7213 u59 59),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z621,Z4923,Z621,Z621⟩,⟨(R u96 Z1445 96),(R Z5697 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,(R Z6380 u52 52),Z2184,Z2184⟩,⟨(R Z3234 u59 59),(R (R Z7341 u59 59) u75 75),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z158,Z3633,(R Z7544 u59 59),Z158⟩,⟨Z920,Z5157,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5882,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2364 48),(R Z6808 u19 19),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z296,Z3875,(R Z7687 u59 59),Z296⟩,⟨Z1105,Z5307,Z1105,Z1105⟩,⟨Z1912,(R Z6106 u75 75),Z1912,Z1912⟩,⟨Z2674,Z7068,Z2674,Z2674⟩⟩,⟨⟨(R u9 Z460 9),Z4822,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1245 96),(R Z5540 u126 126),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6262 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2994 u121 121) u126 126),(R Z7236 u59 59),(R (R Z2994 u121 121) u126 126),(R (R Z2994 u121 121) u126 126)⟩⟩,⟨⟨Z659,(R Z4965 u127 127),Z659,Z659⟩,⟨Z1500,Z5744,Z1500,Z1500⟩,⟨Z2236,(R (R Z6428 u19 19) u52 52),Z2236,Z2236⟩,⟨Z3339,(R (R Z7377 u52 52) u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z184,Z3675,(R Z7577 u19 19),Z184⟩,⟨(R (R Z984 u81 81) u115 115),(R Z5189 u127 127),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1760,Z5970,Z1760,Z1760⟩,⟨(R u112 Z2428 112),(R Z6915 u59 59),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z331,Z4733,(R Z7773 u35 35),Z331⟩,⟨Z1134,Z5422,Z1134,Z1134⟩,⟨Z1945,Z6142,Z1945,Z1945⟩,⟨Z2749,(R Z7131 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z503,Z4862,Z503,Z503⟩,⟨(R u89 Z1335 89),(R Z5565 u127 127),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u9 Z2090 9),(R Z6298 u19 19),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3086,(R (R Z7281 u52 52) u59 59),Z3086,Z3086⟩⟩,⟨⟨Z697,(R Z5019 u126 126),Z697,Z697⟩,⟨(R u32 Z1533 32),(R Z5794 u126 126),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R Z6488 u59 59),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3399,Z7406,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3810,(R (R Z7606 u19 19) u52 52),(R u65 Z233 65)⟩,⟨Z1025,Z5231,Z1025,Z1025⟩,⟨(R Z1844 u52 52),Z6032,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2476 112),(R Z6961 u19 19),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z351,Z4756,(R Z7805 u52 52),Z351⟩,⟨(R u55 Z1168 55),(R Z5472 u127 127),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1969,(R Z6182 u19 19),Z1969,Z1969⟩,⟨(R Z2786 u126 126),(R Z7176 u75 75),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z565,(R Z4893 u127 127),Z565,Z565⟩,⟨(R u89 Z1390 89),(R Z5624 u127 127),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2159,Z6340,Z2159,Z2159⟩,⟨(R (R (R Z3152 u121 121) u126 126) u127 127),(R Z7319 u75 75),(R (R (R Z3152 u121 121) u126 126) u127 127),(R (R (R Z3152 u121 121) u126 126) u127 127)⟩⟩,⟨⟨Z737,Z5058,Z737,Z737⟩,⟨(R u96 Z1599 96),(R Z5815 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,(R Z6584 u35 35),Z2315,Z2315⟩,⟨Z3489,(R Z7454 u35 35),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3572,(R (R Z7495 u19 19) u52 52),(R u65 Z69 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5105,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),(R Z5861 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2344,(R Z6664 u52 52),Z2344,Z2344⟩⟩,⟨⟨Z284,Z3860,(R Z7655 u35 35),Z284⟩,⟨Z1077,(R Z5284 u127 127),Z1077,Z1077⟩,⟨Z1873,(R Z6078 u52 52),Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R Z7022 u52 52),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z395,Z4799,Z395,Z395⟩,⟨(R u32 Z1216 32),(R Z5504 u126 126),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R Z6234 u75 75),Z2025,Z2025⟩,⟨Z2946,(R Z7219 u19 19),Z2946,Z2946⟩⟩,⟨⟨Z628,Z4930,Z628,Z628⟩,⟨(R u96 Z1452 96),(R (R Z5707 u126 126) u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2188,Z6398,Z2188,Z2188⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7356 u52 52) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3652,(R Z7552 u52 52),(R (R Z165 u2 2) u3 3)⟩,⟨Z924,(R Z5163 u126 126),Z924,Z924⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5918 u35 35),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),(R Z6813 u19 19),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z300,Z3879,(R Z7748 u52 52),Z300⟩,⟨Z1114,(R (R Z5312 u126 126) u127 127),Z1114,Z1114⟩,⟨Z1922,Z6114,Z1922,Z1922⟩,⟨(R Z2678 u115 115),(R Z7082 u19 19),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u9 Z469 9),Z4829,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z5550 u127 127),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),(R (R Z6270 u52 52) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2998 u126 126),(R Z7255 u59 59),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z666 u73 73),Z4981,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1505 89),(R Z5749 u127 127),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2240 u75 75),(R Z6448 u19 19),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3375,(R (R Z7383 u52 52) u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z188,Z3712,(R (R Z7591 u19 19) u52 52),Z188⟩,⟨Z989,Z5203,Z989,Z989⟩,⟨Z1796,Z5992,Z1796,Z1796⟩,⟨(R u112 Z2434 112),(R (R Z6923 u35 35) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z335,Z4740,(R Z7777 u35 35),Z335⟩,⟨Z1140,(R Z5429 u126 126),Z1140,Z1140⟩,⟨Z1953,Z6152,Z1953,Z1953⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7139 u35 35) u52 52),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z507 u73 73),(R Z4867 u127 127),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1339 89),(R Z5579 u126 126),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6312,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3099,(R Z7297 u75 75),Z3099,Z3099⟩⟩,⟨⟨Z706,Z5024,Z706,Z706⟩,⟨(R u96 Z1547 96),Z5799,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6538,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3436,(R (R Z7414 u19 19) u35 35),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z244,Z3817,(R Z7615 u19 19),Z244⟩,⟨Z1037,(R Z5246 u127 127),Z1037,Z1037⟩,⟨Z1848,(R Z6040 u75 75),Z1848,Z1848⟩,⟨(R u112 Z2480 112),(R (R Z6965 u19 19) u52 52),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z356,Z4760,(R Z7818 u52 52),Z356⟩,⟨Z1185,Z5477,Z1185,Z1185⟩,⟨Z1973,Z6194,Z1973,Z1973⟩,⟨(R u55 Z2796 55),(R (R Z7182 u52 52) u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z581,(R Z4902 u127 127),Z581,Z581⟩,⟨(R u89 Z1401 89),(R Z5642 u127 127),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2166,(R Z6344 u59 59),Z2166,Z2166⟩,⟨(R (R Z3156 u121 121) u126 126),(R (R Z7324 u19 19) u75 75),(R (R Z3156 u121 121) u126 126),(R (R Z3156 u121 121) u126 126)⟩⟩,⟨⟨Z741,Z5065,Z741,Z741⟩,⟨(R u96 Z1604 96),(R Z5830 u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2326,Z6604,Z2326,Z2326⟩,⟨Z3509,(R Z7460 u35 35),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7474 u52 52),(R u65 Z24 65)⟩,⟨Z748,Z5073,Z748,Z748⟩,⟨(R u32 Z1633 32),(R Z5836 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2332,(R Z6622 u59 59),Z2332,Z2332⟩⟩,⟨⟨Z267,Z3829,(R (R (R Z7621 u19 19) u52 52) u59 59),Z267⟩,⟨Z1042,Z5259,Z1042,Z1042⟩,⟨Z1854,(R Z6050 u19 19),Z1854,Z1854⟩,⟨(R u112 Z2485 112),(R Z6980 u59 59),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z377,(R Z4766 u126 126),(R Z7832 u59 59),Z377⟩,⟨(R Z1196 u119 119),Z5484,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u55 Z1991 55),Z6206,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u55 Z2807 55),(R Z7193 u35 35),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z606,Z4911,Z606,Z606⟩,⟨(R u32 Z1425 32),(R Z5662 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2171,Z6356,Z2171,Z2171⟩,⟨Z3179,(R (R (R Z7330 u19 19) u59 59) u75 75),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R Z7510 u59 59),(R u65 Z117 65)⟩,⟨Z883,(R Z5114 u127 127),Z883,Z883⟩,⟨(R u96 Z1655 96),(R (R Z5868 u126 126) u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),Z6688,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z289,Z3866,Z7670,Z289⟩,⟨(R Z1089 u81 81),Z5293,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1899,Z6092,Z1899,Z1899⟩,⟨Z2574,(R Z7051 u59 59),Z2574,Z2574⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4806,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1232 96),Z5513,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R (R Z6244 u19 19) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7228,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z646,Z4939,Z646,Z646⟩,⟨Z1475,(R Z5724 u127 127),Z1475,Z1475⟩,⟨Z2217,(R (R Z6414 u19 19) u35 35),Z2217,Z2217⟩,⟨Z3322,(R (R Z7363 u35 35) u75 75),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z176,Z3660,(R Z7568 u19 19),Z176⟩,⟨(R Z932 u81 81),(R Z5182 u127 127),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1751,Z5956,Z1751,Z1751⟩,⟨(R u48 Z2404 48),(R Z6867 u59 59),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4392,(R (R Z7757 u52 52) u59 59),(R (R Z321 u3 3) u5 5)⟩,⟨Z1124,Z5368,Z1124,Z1124⟩,⟨Z1930,Z6124,Z1930,Z1930⟩,⟨(R u113 Z2714 113),(R (R Z7098 u19 19) u35 35),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,Z4850,Z496,Z496⟩,⟨Z1307,(R Z5557 u126 126),Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R Z6284 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z3051 u115 115) u121 121) u127 127),(R Z7270 u59 59),(R (R (R Z3051 u115 115) u121 121) u127 127),(R (R (R Z3051 u115 115) u121 121) u127 127)⟩⟩,⟨⟨Z676,Z4994,Z676,Z676⟩,⟨Z1512,(R Z5767 u127 127),Z1512,Z1512⟩,⟨(R u48 Z2249 48),Z6464,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3385,(R Z7391 u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z193,Z3756,(R (R Z7598 u19 19) u35 35),Z193⟩,⟨Z1017,Z5217,Z1017,Z1017⟩,⟨Z1813,(R Z6006 u52 52),Z1813,Z1813⟩,⟨(R u48 Z2462 48),(R Z6944 u59 59),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z344,Z4745,(R (R Z7784 u35 35) u52 52),Z344⟩,⟨Z1145,(R Z5442 u127 127),Z1145,Z1145⟩,⟨Z1958,Z6168,Z1958,Z1958⟩,⟨Z2776,(R Z7156 u59 59),Z2776,Z2776⟩⟩,⟨⟨(R u9 Z515 9),(R Z4875 u127 127),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1347,(R Z5585 u127 127),Z1347,Z1347⟩,⟨Z2145,Z6322,Z2145,Z2145⟩,⟨Z3108,(R (R Z7307 u19 19) u75 75),Z3108,Z3108⟩⟩,⟨⟨Z719,Z5042,Z719,Z719⟩,⟨(R u32 Z1574 32),Z5807,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z6560,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3455,(R (R Z7421 u19 19) u59 59),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3524,(R Z7481 u59 59),(R u65 Z62 65)⟩,⟨(R Z773 u75 75),Z5093,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1643 96),(R Z5846 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2337,Z6634,Z2337,Z2337⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3842,(R (R Z7632 u19 19) u59 59),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5272,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1860,Z6062,Z1860,Z1860⟩,⟨(R u113 Z2516 113),(R Z7002 u35 35),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z382,Z4773,Z382,Z382⟩,⟨(R Z1200 u119 119),(R Z5493 u127 127),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2007,Z6214,Z2007,Z2007⟩,⟨Z2878,Z7205,Z2878,Z2878⟩⟩,⟨⟨Z617,(R Z4919 u126 126),Z617,Z617⟩,⟨(R u32 Z1432 32),(R Z5686 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,Z6372,Z2180,Z2180⟩,⟨Z3184,(R Z7336 u75 75),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R Z7533 u35 35) u52 52),(R u65 Z130 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5143,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5872 u126 126) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2361 48),(R Z6712 u59 59),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z293,Z3872,(R (R Z7676 u52 52) u59 59),Z293⟩,⟨Z1095,Z5304,Z1095,Z1095⟩,⟨Z1906,Z6100,Z1906,Z1906⟩,⟨Z2671,(R (R Z7062 u52 52) u75 75),Z2671,Z2671⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4816,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1241 96),Z5534,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R Z6256 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,(R Z7232 u52 52),Z2988,Z2988⟩⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨(R u89 Z1497 89),(R Z5731 u127 127),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2227,(R Z6422 u19 19),Z2227,Z2227⟩,⟨Z3333,(R (R (R Z7368 u35 35) u59 59) u75 75),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z181,Z3668,(R (R Z7572 u19 19) u52 52),Z181⟩,⟨Z968,(R Z5186 u127 127),Z968,Z968⟩,⟨Z1756,Z5964,Z1756,Z1756⟩,⟨(R u48 Z2408 48),(R Z6904 u19 19),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z328,(R Z4720 u127 127),(R Z7766 u59 59),Z328⟩,⟨Z1130,(R Z5416 u127 127),Z1130,Z1130⟩,⟨Z1937,(R Z6136 u35 35),Z1937,Z1937⟩,⟨(R Z2731 u119 119),(R Z7102 u19 19),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z500,(R Z4857 u126 126),Z500,Z500⟩,⟨(R Z1329 u25 25),Z5562,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2079,(R Z6292 u75 75),Z2079,Z2079⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7276 u59 59),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z693,Z5013,Z693,Z693⟩,⟨(R u32 Z1523 32),(R Z5787 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z6476,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3394,Z7399,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3761,(R (R (R Z7603 u19 19) u35 35) u59 59),(R u65 Z227 65)⟩,⟨Z1022,Z5225,Z1022,Z1022⟩,⟨Z1818,(R Z6024 u59 59),Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z6951,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z348,Z4753,Z7798,Z348⟩,⟨Z1162,Z5456,Z1162,Z1162⟩,⟨Z1966,Z6176,Z1966,Z1966⟩,⟨Z2783,Z7164,Z2783,Z2783⟩⟩,⟨⟨Z522,(R Z4882 u127 127),Z522,Z522⟩,⟨Z1360,Z5618,Z1360,Z1360⟩,⟨Z2155,Z6330,Z2155,Z2155⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7313 u75 75),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z724,(R Z5054 u126 126),Z724,Z724⟩,⟨(R u32 Z1578 32),(R Z5812 u126 126),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R Z6572 u35 35),Z2312,Z2312⟩,⟨Z3462,(R Z7444 u35 35),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3533,(R (R Z7492 u19 19) u35 35),(R u65 Z66 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5098,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),(R (R Z5852 u126 126) u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2341,Z6652,Z2341,Z2341⟩⟩,⟨⟨Z281,Z3854,(R Z7652 u35 35),Z281⟩,⟨Z1071,Z5280,Z1071,Z1071⟩,⟨Z1869,Z6072,Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z7016 u52 52),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z389,Z4779,Z389,Z389⟩,⟨(R u32 Z1210 32),(R Z5501 u126 126),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,(R Z6228 u59 59),Z2018,Z2018⟩,⟨(R Z2890 u119 119),(R Z7215 u19 19),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z622,Z4926,Z622,Z622⟩,⟨(R u96 Z1446 96),(R Z5701 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2185,Z6384,Z2185,Z2185⟩,⟨Z3264,(R Z7342 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3635,(R Z7546 u52 52),Z159⟩,⟨Z921,Z5158,Z921,Z921⟩,⟨Z1712,Z5887,Z1712,Z1712⟩,⟨(R u112 Z2375 112),(R Z6810 u19 19),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z297,Z3876,(R Z7733 u35 35),Z297⟩,⟨Z1107,(R Z5308 u126 126),Z1107,Z1107⟩,⟨Z1918,(R Z6108 u75 75),Z1918,Z1918⟩,⟨(R Z2675 u115 115),(R Z7069 u19 19),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u9 Z463 9),(R Z4825 u127 127),(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1247 96),(R Z5541 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6264 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2995 u121 121) u126 126),Z7237,(R (R Z2995 u121 121) u126 126),(R (R Z2995 u121 121) u126 126)⟩⟩,⟨⟨Z660,Z4969,Z660,Z660⟩,⟨Z1502,(R Z5745 u126 126),Z1502,Z1502⟩,⟨(R Z2237 u75 75),(R Z6432 u19 19),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3341,(R Z7378 u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z185,Z3677,(R (R Z7588 u19 19) u35 35),Z185⟩,⟨(R (R Z985 u81 81) u115 115),(R Z5191 u127 127),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨(R u112 Z2429 112),(R Z6918 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z332,Z4734,(R (R Z7774 u35 35) u59 59),Z332⟩,⟨Z1137,Z5423,Z1137,Z1137⟩,⟨Z1948,Z6144,Z1948,Z1948⟩,⟨Z2750,(R Z7135 u59 59),Z2750,Z2750⟩⟩,⟨⟨Z504,Z4863,Z504,Z504⟩,⟨(R u89 Z1336 89),Z5568,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2110,Z6302,Z2110,Z2110⟩,⟨Z3087,Z7284,Z3087,Z3087⟩⟩,⟨⟨Z702,(R Z5020 u127 127),Z702,Z702⟩,⟨(R u32 Z1534 32),(R Z5795 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6492,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3432,(R Z7409 u59 59),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3813,(R (R Z7610 u19 19) u59 59),(R u65 Z237 65)⟩,⟨Z1027,(R Z5234 u127 127),Z1027,Z1027⟩,⟨Z1845,Z6034,Z1845,Z1845⟩,⟨(R u112 Z2477 112),(R (R Z6962 u19 19) u35 35),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z352,Z4757,(R (R Z7806 u52 52) u59 59),Z352⟩,⟨Z1175,Z5473,Z1175,Z1175⟩,⟨Z1970,(R Z6184 u19 19),Z1970,Z1970⟩,⟨(R u55 (R u51 Z2792 51) 55),(R Z7178 u75 75),(R u55 (R u51 Z2792 51) 55),(R u55 (R u51 Z2792 51) 55)⟩⟩,⟨⟨Z567,(R Z4896 u126 126),Z567,Z567⟩,⟨Z1395,(R Z5631 u127 127),Z1395,Z1395⟩,⟨Z2162,(R Z6341 u59 59),Z2162,Z2162⟩,⟨(R (R (R Z3153 u121 121) u126 126) u127 127),(R (R Z7320 u19 19) u75 75),(R (R (R Z3153 u121 121) u126 126) u127 127),(R (R (R Z3153 u121 121) u126 126) u127 127)⟩⟩,⟨⟨Z738,Z5062,Z738,Z738⟩,⟨(R u96 Z1600 96),(R (R Z5816 u126 126) u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2317,(R Z6592 u35 35),Z2317,Z2317⟩,⟨Z3491,(R (R Z7455 u35 35) u52 52),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7496 u19 19),(R u65 Z70 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5106,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),(R (R Z5862 u126 126) u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2345,(R (R Z6668 u52 52) u59 59),Z2345,Z2345⟩⟩,⟨⟨Z285,Z3861,(R (R Z7658 u35 35) u59 59),Z285⟩,⟨Z1078,Z5287,Z1078,Z1078⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6080 u52 52),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2555 113),(R Z7024 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z401,Z4801,Z401,Z401⟩,⟨(R u32 Z1218 32),(R Z5505 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2026 u119 119),(R Z6236 u75 75),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2958,(R Z7220 u19 19),Z2958,Z2958⟩⟩,⟨⟨(R u9 Z630 9),Z4932,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1456 96),Z5712,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z6400,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7357 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3653,(R Z7554 u52 52),Z172⟩,⟨Z926,(R Z5164 u127 127),Z926,Z926⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5930 u52 52),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2387 112),(R (R Z6816 u19 19) u59 59),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z308,Z3880,Z7749,Z308⟩,⟨Z1115,Z5318,Z1115,Z1115⟩,⟨Z1923,Z6116,Z1923,Z1923⟩,⟨(R Z2679 u115 115),(R Z7086 u35 35),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z471,Z4831,Z471,Z471⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5551,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),(R (R Z6272 u52 52) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3035,(R Z7257 u35 35),Z3035,Z3035⟩⟩,⟨⟨(R Z667 u73 73),Z4982,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1508,(R Z5751 u127 127),Z1508,Z1508⟩,⟨(R Z2241 u75 75),Z6454,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3378,(R (R Z7385 u52 52) u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z189,Z3716,(R Z7592 u19 19),Z189⟩,⟨(R Z1010 u19 19),(R Z5207 u127 127),(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1798,(R Z5996 u35 35),Z1798,Z1798⟩,⟨(R u112 Z2436 112),(R Z6925 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z336,Z4741,(R Z7779 u35 35),Z336⟩,⟨Z1141,(R Z5430 u127 127),Z1141,Z1141⟩,⟨Z1954,Z6158,Z1954,Z1954⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7142 u35 35),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z508 u73 73),Z4868,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1340 89),(R Z5580 u127 127),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6314 u35 35),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3101,(R (R Z7298 u35 35) u75 75),Z3101,Z3101⟩⟩,⟨⟨Z707,Z5025,Z707,Z707⟩,⟨(R u96 Z1548 96),(R Z5800 u126 126),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6542,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3437,(R Z7415 u19 19),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z247,Z3823,(R (R Z7616 u19 19) u59 59),Z247⟩,⟨Z1038,Z5248,Z1038,Z1038⟩,⟨Z1850,Z6042,Z1850,Z1850⟩,⟨(R u112 Z2481 112),(R Z6966 u19 19),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z357,Z4761,(R Z7820 u52 52),Z357⟩,⟨Z1186,Z5478,Z1186,Z1186⟩,⟨Z1974,Z6196,Z1974,Z1974⟩,⟨(R u55 Z2797 55),(R Z7183 u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z588,(R (R Z4903 u126 126) u127 127),Z588,Z588⟩,⟨(R Z1411 u75 75),(R Z5646 u127 127),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2167,Z6346,Z2167,Z2167⟩,⟨(R (R Z3157 u121 121) u127 127),(R (R Z7325 u19 19) u75 75),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z742,Z5066,Z742,Z742⟩,⟨(R u96 Z1606 96),(R Z5831 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,(R Z6608 u52 52),Z2327,Z2327⟩,⟨Z3510,Z7461,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43618 ok43618)
