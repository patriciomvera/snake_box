import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s31630 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 927851487487967304) (lf 1106053) (lf 1106053)) (node (lf 12684992683) (lf 9372063002007264231514) (lf 12684992683) (lf 12684992683)) (node (lf 1695823) (lf 9224281838754483224584) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 9224254832549881741348) (lf 16174948529) (lf 16174948529))) (node (node (lf 112711552966797) (lf 9372080975723843518480) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443154597) (lf 1157518572252381198) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400518164) (lf 9002920912068589207564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243696219) (lf 9224263857341322543172) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 47832447000599) (lf 7600833264370896437278) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 909817295487451172) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 9076707889463073259534) (lf 138003407855819) (lf 138003407855819)) (lf 3522833)) (node (node (lf 1026919682631049348) (lf 9372026949020989390894) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7896134315035445444742) (lf 7231754255613330292744) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876163) (lf 765702099425329174) (lf 1876163) (lf 1876163)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 7822104113566684741648) (lf 11208351879) (lf 11208351879)) (node (lf 11142112670088899641358) (lf 1157515273314795528) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893197967) (lf 738667307118788620) (lf 13893197967) (lf 13893197967)) (node (lf 13724918087124272185396) (lf 7231889380094826070054) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 113809185431687) (lf 8043492068447412797464) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639449) (lf 10804707348) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 1098956382188765198) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792889672658288700) (lf 9076743949046417866822) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373277) (lf 9372062969021915398174) (lf 14698373277) (lf 14698373277)) (node (lf 516153) (lf 1157560355305472038) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 135247849242644) (lf 16980353237) (lf 16980353237)) (lf 3309861)) (node (node (lf 26940786663461) (lf 9372026953419035902006) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 74768267247624) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023655) (lf 882798990016725014) (lf 2023655) (lf 2023655)) (lf 3195235))) (node (node (node (lf 110512261111941) (lf 7379409277394614468624) (lf 110512261111941) (lf 110512261111941)) (node (lf 7010555477762724118670) (lf 725157614727577612) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448465) (lf 1098955282677153804) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 9076707902657212792870) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44531361898505) (lf 7822338305145354944536) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548475) (lf 141301337702420) (lf 1548475) (lf 1548475)) (node (lf 1108007568621101266) (lf 7305649321597894688782) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 17114816703)) (node (node (lf 12684861581) (lf 7600959370658021179432) (lf 12684861581) (lf 12684861581)) (node (lf 2105505) (lf 1157533969039278148) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 1098969576328445972) (lf 14967070879) (lf 14967070879)) (lf 3457327)) (node (node (lf 828759099802173604) (lf 8855392028460266979400) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1486246157188972619) (lf 909801896485765128) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361844068073512) (lf 1107994367903711254) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3178869))) (node (node (node (lf 1400971) (lf 7379481334988652527632) (lf 1400971) (lf 1400971)) (node (lf 11879653521) (lf 945832896219463692) (lf 11879653521) (lf 11879653521)) (node (lf 7718264915) (lf 7453250294686092181516) (lf 7718264915) (lf 7718264915)) (node (lf 66528440393785) (lf 9002902914162754109482) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 188437) (lf 9371720694350722990108) (lf 188437) (lf 188437)) (node (lf 4094074909) (lf 141300532297750) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 7748398200965493506062) (lf 14564368537) (lf 14564368537)) (lf 3449251)) (node (node (lf 1319069) (lf 9372062974519473537064) (lf 1319069) (lf 1319069)) (node (lf 125907571875973) (lf 1157562556476244038) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826977) (lf 909835981346619412) (lf 1826977) (lf 1826977)) (lf 3342661)) (node (node (lf 837765199746654346) (lf 9150548947436481200212) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249052440094493409292) (lf 7453250292487068925960) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138554572898476) (lf 7748380198661611896868) (lf 138554572898476) (lf 138554572898476)) (lf 3244411)))) (node (node (node (node (lf 1597575) (lf 1144031966183538774) (lf 1597575) (lf 1597575)) (node (lf 11879686285) (lf 9372081032898448162936) (lf 11879686285) (lf 11879686285)) (node (lf 12322848423588720590862) (lf 9076897037348888281096) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8255365235) (lf 9076689887159191650340) (lf 8255365235) (lf 8255365235))) (node (node (lf 7527046286980976582794) (lf 7379400274593406222360) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424767508519) (lf 1157533965415399438) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206611) (lf 9076743917160580661260) (lf 134705007206611) (lf 134705007206611)) (node (lf 114248065300118170422165562) (lf 9224281871739832057924) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 47832447049751) (lf 7600959365160463040542) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1125990077601628196) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 9224317870850037137422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473689)) (node (node (lf 1324114369164148775) (lf 9371864822732938641460) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1646665) (lf 9076428662987640897544) (lf 1646665) (lf 1646665)) (node (lf 1876165) (lf 945846087204503574) (lf 1876165) (lf 1876165)) (lf 3293523))) (node (node (node (lf 22541666230281) (lf 6346382602065745772560) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318524477583) (lf 1157518571849728008) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 909804095509004300) (lf 14966972559) (lf 14966972559)) (node (lf 136905641074869) (lf 9076563787469136674854) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 96217938911367) (lf 7379454317788934766616) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639513) (lf 91270269943828) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 747675606019391502) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067245789) (lf 9224480031222948347974) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 102265185861770) (lf 7822230227550390878248) (lf 102265185861770) (lf 102265185861770)) (node (lf 1564857) (lf 891806195512819754) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 882795691481792532) (lf 16980353181) (lf 16980353181)) (lf 3260711)) (node (node (lf 2751782921) (lf 9150485882748046737466) (lf 2751782921) (lf 2751782921)) (node (lf 7969930299079227113608) (lf 882780298318872584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 1098971775351734294) (lf 16577781927) (lf 16577781927)) (lf 3342691))) (node (node (node (lf 7379382255801213173892) (lf 8043492064049366286352) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703087) (lf 88520081457164) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 7748371178268217606156) (lf 16174948553) (lf 16174948553)) (node (lf 113039213249465437307715638) (lf 9224317884044176670758) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 82209907429036952849055752) (lf 9372080980121890029592) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845873339) (lf 141303753916436) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 9076536752677232869390) (lf 5973401685) (lf 5973401685)) (lf 1056893)) (node (node (lf 52228882882575) (lf 9150485872852442087464) (lf 52228882882575) (lf 52228882882575)) (node (lf 1663171) (lf 1157540566109143108) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 891806189405683732) (lf 17114587343) (lf 17114587343)) (lf 3473723)) (node (node (lf 828759099802157192) (lf 9150666034429723279432) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 981897982156300482) (lf 1125974681820774408) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8255266859) (lf 1107996566926999574) (lf 8255266859) (lf 8255266859)) (lf 3162487))) (node (node (node (lf 24740957921293) (lf 7527091316375616405520) (lf 24740957921293) (lf 24740957921293)) (node (lf 12483739828) (lf 1157559254048997388) (lf 12483739828) (lf 12483739828)) (node (lf 117661972979906) (lf 7305793435686459179020) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153058410315284664) (lf 9002920928561263624234) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704458261) (lf 7822203199355556839452) (lf 5704458261) (lf 5704458261)) (node (lf 8389107741) (lf 141301337702422) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 7305793436785970806798) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3178761)) (node (node (lf 29140078370853) (lf 9372026947921477763116) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 1126010968322555978) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810593) (lf 1126008766681628692) (lf 1810593) (lf 1810593)) (lf 3260743)) (node (node (lf 102266259726474) (lf 9298239993616737894484) (lf 102266259726474) (lf 102266259726474)) (node (lf 13758980293) (lf 7305793433487435923464) (lf 13758980293) (lf 13758980293)) (node (lf 16174932143) (lf 7231889378995314442276) (lf 16174932143) (lf 16174932143)) (lf 3391869)))) (node (node (node (node (lf 11074084997) (lf 5829855753602429288464) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 630578723279699976) (lf 12684992653) (lf 12684992653)) (node (lf 14027448519) (lf 639588114377064460) (lf 14027448519) (lf 14027448519)) (node (lf 66528306159701) (lf 9076707901557701165092) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 25840603766799) (lf 6198817661073102192664) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512784544570728470) (lf 945833995731091470) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9003002018649834406084) (lf 78066802130958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204578660539) (lf 9076897070334237114436) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107210760) (lf 9150485867354883948574) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 882796797234806822) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 90162369576980) (lf 8389369933) (lf 8389369933)) (lf 3440925)) (node (node (lf 127005875314855) (lf 7896107283534492270646) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528713) (lf 6051171642093026263048) (lf 4899528713) (lf 4899528713)) (node (lf 15369543845) (lf 765703198936973334) (lf 15369543845) (lf 15369543845)) (lf 3318163))) (node (node (node (lf 1188989886728962057) (lf 7526974222785304559632) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 96218744414351) (lf 1157533965012746248) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 1125976880844013580) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982748852) (lf 9002893904764476096550) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6420178585566483398790) (lf 7379508360984463310872) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16711622839) (lf 141298653020180) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 909805195020648462) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345000124) (lf 9076897073632771997770) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119859250970762) (lf 9150404808059149271080) (lf 119859250970762) (lf 119859250970762)) (node (lf 1548465) (lf 945849385739436065) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 1098968476816801812) (lf 6376054863) (lf 6376054863)) (lf 3195179)) (node (node (lf 97318121824421) (lf 9150566947541339553850) (lf 97318121824421) (lf 97318121824421)) (node (lf 972891882211803272) (lf 1098953083653881864) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121016393) (lf 909834881834975254) (lf 8121016393) (lf 8121016393)) (lf 3309929))) (node (node (node (lf 7379454317793767399556) (lf 6715389541134645952528) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703081) (lf 765700456734605324) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 7305658327697637818380) (lf 1728595) (lf 1728595)) (node (lf 1144050661371723990) (lf 7305793452179133595690) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 114908697059465) (lf 7526983236581629083676) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845889723) (lf 91270269943830) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 7453232281387094294542) (lf 5973385241) (lf 5973385241)) (lf 2105597)) (node (node (lf 14966579343) (lf 9150548923247225389096) (lf 14966579343) (lf 14966579343)) (node (lf 1459212463857270853) (lf 1126007669787672644) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778321) (lf 1107978974740693012) (lf 778321) (lf 778321)) (lf 3506497)) (node (node (lf 1342104577880981547) (lf 9372062992111659581512) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 7748371176069194350600) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 1126015363751493654) (lf 16980517069) (lf 16980517069)) (lf 3309943))) (node (node (node (lf 1206988891270283277) (lf 7896107262643771342864) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1482805) (lf 88520215658510) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 9076680866765797359628) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 9076743933653255077930) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 7822338307344378200092) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 137449758998550) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 9076680867865308987406) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 99517413531813) (lf 7600959373956556062766) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229558850879559) (lf 1157562557281550418) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 2105553) (lf 1126010965704917012) (lf 2105553) (lf 2105553)) (lf 3195211)) (node (node (lf 90671650296583557193433100) (lf 9372081013107238862932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980237) (lf 9224254817156718952456) (lf 13758980237) (lf 13758980237)) (node (lf 139654084739246) (lf 9002776810074652622884) (lf 139654084739246) (lf 139654084739246)) (lf 3383707)))) (node (node (node (node (lf 13221798021) (lf 6862873421732043227152) (lf 13221798021) (lf 13221798021)) (node (lf 34637770743847) (lf 88519813005320) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893198023) (lf 9002650696090946486284) (lf 13893198023) (lf 13893198023)) (node (lf 66528305913909) (lf 9224317882944665042980) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1216014783430656015) (lf 6862900447727854010392) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16577454263) (lf 1107974028549603342) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269653364932) (lf 882783596853755918) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139654822838458) (lf 9002920943954426413126) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 118759605141657) (lf 7896125284738862252062) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819226783) (lf 909818394999078950) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 108856348950548) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 1035923583082487942) (lf 9150539923744552026166) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912455614661) (lf 7453124191697502322696) (lf 114912455614661) (lf 114912455614661)) (node (lf 843815) (lf 945847186716147734) (lf 843815) (lf 843815)) (lf 3490145))) (node (node (node (lf 110511187370119) (lf 9371648630159615164432) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452175) (lf 1157540562082611208) (lf 11745452175) (lf 11745452175)) (node (lf 7583965201) (lf 882782497342144524) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 9076689888258703278118) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581174406) (lf 7822320290746845429784) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622809) (lf 141300532297748) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 1125977980355657742) (lf 135804653068499) (lf 135804653068499)) (node (lf 14093889002893308837950) (lf 9224471030620763357266) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10478164982626875768844) (lf 8855274917277769089064) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1515681) (lf 1157560355573907498) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 882796790993436692) (lf 8523603999) (lf 8523603999)) (lf 3375405)) (node (node (lf 101716168335497) (lf 9298276008120105762874) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829979623499) (lf 747672307484508168) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098281) (lf 1126007667169984534) (lf 8121098281) (lf 8121098281)) (lf 3441009))) (node (node (node (lf 13624254603) (lf 7895981161854204739600) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 1157533965281181708) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 9076545758776975998988) (lf 6107603027) (lf 6107603027)) (node (lf 1144050110474928310) (lf 9076680883258471776298) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7674566190327676371080) (lf 6641584557038233780252) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845856939) (lf 93469293232150) (lf 16845856939) (lf 16845856939)) (node (lf 16711885015) (lf 9224119712466432475150) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 270365) (lf 9150666016837537234984) (lf 270365) (lf 270365)) (node (lf 178126521466949) (lf 1157536168196784198) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827037) (lf 945863679390810132) (lf 1827037) (lf 1827037)) (lf 3195205)) (node (node (lf 102816082665643) (lf 9372062994310682837068) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 7453232278088559411208) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980222125) (lf 6272640672762163413028) (lf 16980222125) (lf 16980222125)) (lf 3449251))) (node (node (node (lf 112709673787525) (lf 9150503874056812068880) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622757) (lf 738678859104550926) (lf 12416622757) (lf 12416622757)) (node (lf 48933972254741) (lf 9002902897670079692812) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827377979451) (lf 9224480015829785559082) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3691192343) (lf 7379454321087469649950) (lf 3691192343) (lf 3691192343)) (node (lf 12684992669) (lf 882795697723179044) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 9076689875064563744782) (lf 122610245066955) (lf 122610245066955)) (lf 3408145)) (node (node (lf 810742502202318980) (lf 9298086850338686091310) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 113812943986823) (lf 630578715964833800) (lf 113812943986823) (lf 113812943986823)) (node (lf 942183) (lf 1108019656671526932) (lf 942183) (lf 942183)) (lf 3342667)) (node (node (lf 97318390292621) (lf 9372081014206750490710) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 9224263824355973709832) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 7453367401470543560740) (lf 1974385) (lf 1974385)) (lf 900827138461597726))))) (node (node (node (node (node (lf 1138821) (lf 1080973874818842696) (lf 1138821) (lf 1138821)) (node (lf 11611234445) (lf 9298276037806919712880) (lf 11611234445) (lf 11611234445)) (node (lf 52232104534087) (lf 9002956938666584981512) (lf 52232104534087) (lf 52232104534087)) (node (lf 7986913395) (lf 7453376408669798318116) (lf 7986913395) (lf 7986913395))) (node (node (lf 6346382602072256233604) (lf 5829873772398985314328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098981675520925860) (lf 882794047180668942) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311307530437) (lf 9076707888363561631756) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827243696187) (lf 7748542345840383574084) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 3691241495) (lf 7379481342685233922078) (lf 3691241495) (lf 3691241495)) (node (lf 4228309039) (lf 1157536165915082788) (lf 4228309039) (lf 4228309039)) (node (lf 14698569931) (lf 9224281842053018107918) (lf 14698569931) (lf 14698569931)) (lf 3277079)) (node (node (lf 1368103) (lf 9372062977818008420398) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 7305541231908302716936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 882795691481792534) (lf 1892547) (lf 1892547)) (lf 3539279))) (node (node (node (lf 13355835527) (lf 7895891089861657165840) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510375) (lf 747686057956655112) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966972615) (lf 747674506507747340) (lf 14966972615) (lf 14966972615)) (node (lf 13724936101522781667380) (lf 7305676356389798494246) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 113810124972175) (lf 6346436649659320827928) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 17247158292) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 1107963581577723918) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227422780) (lf 9224317901636362715206) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698143883) (lf 9372080983420424912926) (lf 14698143883) (lf 14698143883)) (node (lf 516145) (lf 1157562554328760358) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 137447140933652) (lf 14832803997) (lf 14832803997)) (lf 3326245)) (node (node (lf 22542605918217) (lf 9372062982216054931510) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 738665108095533064) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892551) (lf 891806189405683734) (lf 1892551) (lf 1892551)) (lf 3228003))) (node (node (node (lf 110512261177481) (lf 7526983229984559317008) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719405) (lf 1157503178955145228) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 1107962482066112524) (lf 14027432137) (lf 14027432137)) (node (lf 113039213253971786519593046) (lf 9224281855247157641254) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 44531361882121) (lf 7896125281440327368728) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845873339) (lf 134151224066068) (lf 16845873339) (lf 16845873339)) (node (lf 1108004270019068102) (lf 7453223274187839537166) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445881521099733975230)) (node (node (lf 14832345229) (lf 7822320299542938452008) (lf 14832345229) (lf 14832345229)) (node (lf 9445588753034933305504) (lf 909834887673495620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 1107976775717404692) (lf 14967038159) (lf 14967038159)) (lf 3506479)) (node (node (lf 792726454291169416) (lf 9150539933640156676168) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 120410416455883) (lf 945830694041600008) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621357445350228008) (lf 1126008766681628694) (lf 1621357445350228008) (lf 1621357445350228008)) (lf 3277173))) (node (node (node (lf 1663115) (lf 7527055287578597376016) (lf 1663115) (lf 1663115)) (node (lf 16174686377) (lf 1157540562351046668) (lf 16174686377) (lf 16174686377)) (node (lf 12470512453668972429395) (lf 7748398199865981878284) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 113643749955258445950812216) (lf 9076689890457726533674) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 679957) (lf 7379481341585722294300) (lf 679957) (lf 679957)) (node (lf 8389107765) (lf 111061479538710) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 9002776797980024717326) (lf 16711885001) (lf 16711885001)) (lf 3482023)) (node (node (lf 1319065) (lf 9372080988917983051816) (lf 1319065) (lf 1319065)) (node (lf 8412670172896167502018) (lf 1157540566511796298) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 945864778902454292) (lf 1810649) (lf 1810649)) (lf 3162439)) (node (node (lf 102266259734699) (lf 8855419056655101018196) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082885) (lf 7748398197666958622728) (lf 114912724082885) (lf 114912724082885)) (node (lf 138553767592108) (lf 9002758795676143108132) (lf 138553767592108) (lf 138553767592108)) (lf 3277179)))) (node (node (node (node (lf 1597579) (lf 1144046259834699888) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 10805583892) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 9224470989938833129480) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896979) (lf 9224263839749136498724) (lf 7986896979) (lf 7986896979))) (node (node (lf 7527046286980775231620) (lf 7526974227183351070744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 909815644944941070) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470319301) (lf 9224317869750525509644) (lf 134704470319301) (lf 134704470319301)) (node (lf 114248139087094465260372026) (lf 9002956971651933814852) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 10256777044239291973655) (lf 7822320294045380313118) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819325111) (lf 1157562554194542628) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 9076897040647423164430) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 1324114369164197927) (lf 9150539922645040398388) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933166964805) (lf 9224002615577585745928) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876133) (lf 1098968476816801814) (lf 1876133) (lf 1876133)) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 6420169578360718196752) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 882794046778015752) (lf 11879702695) (lf 11879702695)) (node (lf 8191291231262545068174) (lf 945832893064839180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 9224137740059081523238) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113810124955783) (lf 7527046284777389129752) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639157) (lf 141298384551956) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 765690004797308942) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599005) (lf 9002956974950468698186) (lf 16980599005) (lf 16980599005))) (node (node (lf 119857371906186) (lf 7379517376979811090472) (lf 119857371906186) (lf 119857371906186)) (node (lf 1564849) (lf 1157533967294447658) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 891802890870751252) (lf 6376087639) (lf 6376087639)) (lf 3309863)) (node (node (lf 3288670245) (lf 9298059835337991585850) (lf 3288670245) (lf 3288670245)) (node (lf 936859236700815496) (lf 891787497707831304) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 1107978974740693014) (lf 15503777959) (lf 15503777959)) (lf 3178857))) (node (node (node (lf 7379454313395251101828) (lf 7379454313390888255504) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703017) (lf 738678858970333196) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 9224110704167666089996) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672183) (lf 9076897053841562697766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 79724190736521) (lf 6346391615862070296604) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325099) (lf 137449758998548) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 9224110705267177717774) (lf 5973401673) (lf 5973401673)) (lf 1056889)) (node (node (lf 10551960982613844549654) (lf 9298059825442386935848) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1728707) (lf 1157559257807093828) (lf 1728707) (lf 1728707)) (node (lf 14966972575) (lf 909820588183601172) (lf 14966972575) (lf 14966972575)) (lf 3350935)) (node (node (lf 1400875) (lf 9298239987019668127816) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 6272631650169745866760) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7181262891) (lf 1126010965704917014) (lf 7181262891) (lf 7181262891)) (lf 3211639))) (node (node (node (lf 42333143965709) (lf 8043600150440423374864) (lf 42333143965709) (lf 42333143965709)) (node (lf 1491124) (lf 1107974028415385612) (lf 1491124) (lf 1491124)) (node (lf 119860996235458) (lf 7453367388276404027404) (lf 119860996235458) (lf 119860996235458)) (node (lf 9445854497302812229816) (lf 9076707904856236048426) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5704491029) (lf 7822230220953321111580) (lf 5704491029) (lf 5704491029)) (node (lf 12685107381) (lf 134151224066070) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 7453367389375915655182) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 160531650773029) (lf 9372080991117006307372) (lf 160531650773029) (lf 160531650773029)) (node (lf 1630279) (lf 1157562556744679498) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 945866977925742612) (lf 1777873) (lf 1777873)) (lf 3293511)) (node (node (lf 1417261) (lf 9372026969911710318676) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 7453367386077380771848) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503843503) (lf 7305676355290286866468) (lf 15503843503) (lf 15503843503)) (lf 3416479)))) (node (node (node (node (lf 13221568645) (lf 6198790635077291409424) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1157502079175065608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 6272532573176966791180) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159669) (lf 9224281854147646013476) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 43432789811215) (lf 6346391613663047041048) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639143) (lf 1157540562485264398) (lf 12416639143) (lf 12416639143)) (node (lf 990910679573217476) (lf 738668406630416398) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139654890217690) (lf 9224471022924181962820) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 84628054252200188107194376) (lf 9298059819944828796958) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 1157532867514368038) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 91262015422484) (lf 6241755165) (lf 6241755165)) (lf 3473693)) (node (node (lf 127004935774343) (lf 8855337975369133785142) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436416069) (lf 6124958618387998687240) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 882796790993436694) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 7600761199080276983824) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745452199) (lf 909815644542287880) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 738667307118805004) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982617780) (lf 9076680881059448520742) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7600770206283894702214) (lf 7822230218754297856024) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622761) (lf 107762944606228) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 945833992576483342) (lf 135804250415315) (lf 135804250415315)) (node (lf 2089087) (lf 9224471026222716846154) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 9371765736944066543656) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 945849388893880362) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1107975676205760532) (lf 8523604055) (lf 8523604055)) (lf 3244331)) (node (node (lf 101716168335525) (lf 9150666026733141884986) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 1107960283042840584) (lf 1663051) (lf 1663051)) (node (lf 8121016361) (lf 945863679390810134) (lf 8121016361) (lf 8121016361)) (lf 3342697))) (node (node (node (lf 9597722763) (lf 7527046280379342618640) (lf 9597722763) (lf 9597722763)) (node (lf 7583703057) (lf 882794047046451212) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 7453232280287582666764) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050661371723958) (lf 7453367404769078444074) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 97316510998665) (lf 7600770212876601507868) (lf 97316510998665) (lf 97316510998665)) (node (lf 1532075) (lf 91268122460182) (lf 1532075) (lf 1532075)) (node (lf 8120901657) (lf 7748380186566983991310) (lf 8120901657) (lf 8120901657)) (lf 2105593)) (node (node (lf 999903581619609742) (lf 9150566937645734903848) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1459212463857270853) (lf 1126007667640188996) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761945) (lf 1125993373518610452) (lf 761945) (lf 761945)) (lf 3522881)) (node (node (lf 1342130966160048171) (lf 9372081006510169096264) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 44535388921925) (lf 9076536749378697986056) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517037) (lf 1108019656671526934) (lf 16980517037) (lf 16980517037)) (lf 3342711))) (node (node (node (lf 1207006484530069517) (lf 7600977371862391160848) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 64325524299813) (lf 141296773791758) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158341) (lf 9224254819355742208012) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979507) (lf 9224317886243199926314) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 46732801155093) (lf 7822347314543632957468) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 141304022384662) (lf 12685058221) (lf 12685058221)) (node (lf 14832853203) (lf 7453376396575170412558) (lf 14832853203) (lf 14832853203)) (lf 3293453)) (node (node (lf 125906229469349) (lf 7600977388355065577518) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468229559387750471) (lf 1157560360539963508) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1712289) (lf 1098993765584617492) (lf 1712289) (lf 1712289)) (lf 3244363)) (node (node (lf 11068316686594672508940) (lf 9150666042126304673878) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432133) (lf 7453376393276635529224) (lf 14027432133) (lf 14027432133)) (node (lf 131956832059566) (lf 9076563786369625047076) (lf 131956832059566) (lf 131956832059566)) (lf 3473791)))) (node (node (node (node (lf 9597689991) (lf 7379382255796850196496) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 141296371138568) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 9076437672385918910476) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 9076897052742051069988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1216014783430770703) (lf 7379409281792660979736) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16577388711) (lf 1157560353694859278) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269854716100) (lf 891790796242714638) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2072701) (lf 9076707920249398837318) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454280) (lf 8855364983772758523934) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 1157536166049300518) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 111055640641556) (lf 16980353243) (lf 16980353243)) (lf 3195173)) (node (node (lf 1035927981128999046) (lf 8855401025763917086774) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119310502125765) (lf 7748272096877392019464) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 1098969576328445974) (lf 7986798663) (lf 7986798663)) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 6346391609265000529936) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015105872015) (lf 1098966828892192776) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 891789696731103244) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 9224263840848648126502) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7600842271574514024582) (lf 7896107267041817853976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 111061479538708) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 6125057700878335901710) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114816759) (lf 9224480037820018114642) (lf 17114816759) (lf 17114816759))) (node (node (lf 10478164998020239958036) (lf 9150422822457658785832) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105529) (lf 1125993376136511530) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 891803990382395412) (lf 14967070935) (lf 14967070935)) (lf 3391789)) (node (node (lf 97318121808009) (lf 9372062984415078187066) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486237360290627659) (lf 765686706262425608) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7583899689) (lf 909835981346619414) (lf 7583899689) (lf 7583899689)) (lf 3457393))) (node (node (node (lf 1171595) (lf 8043555114444149587984) (lf 1171595) (lf 1171595)) (node (lf 11879686313) (lf 909815644810723340) (lf 11879686313) (lf 11879686313)) (node (lf 7718215763) (lf 9224119711366920847372) (lf 7718215763) (lf 7718215763)) (node (lf 2039929) (lf 9224254835848416624682) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252850316) (lf 7379454319987958022172) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 141298653020182) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 7231889366900686536718) (lf 14564384921) (lf 14564384921)) (lf 3318163)) (node (node (lf 270361) (lf 9298239969427482083368) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 1157540566243360838) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 1098986069003108372) (lf 1827033) (lf 1827033)) (lf 3227973)) (node (node (lf 96218878664843) (lf 9372081008709192351820) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535388872717) (lf 7748380183268449107976) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554573095116) (lf 7231871364596804927524) (lf 138554573095116) (lf 138554573095116)) (lf 3506553))) (node (node (node (lf 112711552868493) (lf 9371864802941729341456) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443187381) (lf 747686058359308302) (lf 16443187381) (lf 16443187381)) (node (lf 51132995510293) (lf 9076689873965052117004) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732068443) (lf 7453376426261984362564) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 5838675991) (lf 9150341752166807830558) (lf 5838675991) (lf 5838675991)) (node (lf 16980091053) (lf 1157532867380150308) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 9224263827654508593166) (lf 138003676356819) (lf 138003676356819)) (lf 3440913)) (node (node (lf 1026919682631073957) (lf 8855401021365870575662) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023060679) (lf 630578716099051528) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 1126034055449444372) (lf 942187) (lf 942187)) (lf 3391821)) (node (node (lf 95119232770189) (lf 9298239996915272777818) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 7748542312855034740744) (lf 13758931085) (lf 13758931085)) (node (lf 1657395039200477232) (lf 7748515306650433257508) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 900827139132686376))))) (node (node (node (node (node (lf 1597573) (lf 963886881576763476) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 9372063014101892137072) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 9076743914961557405704) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 7748524313849688014884) (lf 8255348851) (lf 8255348851))) (node (node (lf 7526974222789667537028) (lf 6198808653873847435288) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 1157532865903755278) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 9224281840953506480140) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243499579) (lf 9002920942854914785348) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 5838725143) (lf 7379517371482252951582) (lf 5838725143) (lf 5838725143)) (node (lf 4228243487) (lf 1157559255659610148) (lf 4228243487) (lf 4228243487)) (node (lf 16846119123) (lf 9002956941965119864846) (lf 16846119123) (lf 16846119123)) (lf 3408153)) (node (node (lf 1324087980348211239) (lf 9372080992216517935150) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466154191170060422) (lf 7748263089678137262088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15436906690) (lf 891802890870751254) (lf 15436906690) (lf 15436906690)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 8043465042451602014224) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510351) (lf 1157516372826439688) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 882782497342128140) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028053) (lf 7453250308979743342630) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113811198713999) (lf 6420223625954293252120) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 90170758299668) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 1125977980355641358) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025498824769596) (lf 9076897071433748742214) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698373279) (lf 7379481348182792060968) (lf 14698373279) (lf 14698373279)) (node (lf 96718788214909369626001440) (lf 882798996258062378) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 747687700647411732) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 2751782949) (lf 9372080996614564446262) (lf 2751782949) (lf 2751782949)) (node (lf 119310502109321) (lf 747672307484491784) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892519) (lf 909820588183601174) (lf 1892519) (lf 1892519)) (lf 3260771))) (node (node (node (lf 110512261243017) (lf 7600770206279531741200) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719401) (lf 88520081440780) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 1125976880844029964) (lf 16174948557) (lf 16174948557)) (node (lf 113039213253971786519593014) (lf 9002956955159259398182) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 82209907429036952849072140) (lf 7822347312344609701912) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107371) (lf 141303619682324) (lf 12685107371) (lf 12685107371)) (node (lf 1108007568621101254) (lf 7748371179367729233934) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2105473)) (node (node (lf 990895282853224588) (lf 8043681228427855724584) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1614019) (lf 1157536168062566468) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 1125991174495322132) (lf 17114587351) (lf 17114587351)) (lf 3473717)) (node (node (lf 828755251310133384) (lf 8855401035659521736776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 113813212455051) (lf 1098953083653898248) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621361843396739112) (lf 945866977925742614) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3309941))) (node (node (node (lf 13624500363) (lf 7600842263873569800208) (lf 13624500363) (lf 13624500363)) (node (lf 16174686353) (lf 1098955282677243916) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 9002776796880513089548) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775325369) (lf 9224263843047671382058) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 679959) (lf 7527055294175667142684) (lf 679959) (lf 679959)) (node (lf 4094009373) (lf 115454224113686) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 9076563774274997141518) (lf 14564270233) (lf 14564270233)) (lf 3514795)) (node (node (lf 1319057) (lf 7527055302971760164908) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 1157559258209747018) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810641) (lf 1098987168514752532) (lf 1810641) (lf 1810641)) (lf 3211591)) (node (node (lf 95669055742090) (lf 9150566961834990714964) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027432139) (lf 9076563770976462258184) (lf 14027432139) (lf 14027432139)) (node (lf 16175128751) (lf 9076545771971115532324) (lf 16175128751) (lf 16175128751)) (lf 3309947)))) (node (node (node (node (lf 106661890015364) (lf 1144052856904466556) (lf 106661890015364) (lf 106661890015364)) (node (lf 12684992677) (lf 630578716837249032) (lf 12684992677) (lf 12684992677)) (node (lf 14027448523) (lf 9224479997138087886856) (lf 14027448523) (lf 14027448523)) (node (lf 8255332435) (lf 7748542328248197529636) (lf 8255332435) (lf 8255332435))) (node (node (lf 7527046286980976582788) (lf 7895909108658213191704) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65425170161703) (lf 945833992576573454) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771141) (lf 9076897039547911536652) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204713140411) (lf 9076743947946906239044) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 13745439023113) (lf 7896107270340352737310) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 765703206922960934) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 9224470993237368012814) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 100617059377319) (lf 9372026952319524274228) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 639585915219591176) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 1107975676205760534) (lf 16443547845) (lf 16443547845)) (lf 3424599))) (node (node (node (lf 1188972293469110281) (lf 6715317483540607893520) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702671) (lf 1157532865501102088) (lf 11879702671) (lf 11879702671)) (node (lf 5436465229) (lf 1098955282677137420) (lf 5436465229) (lf 5436465229)) (node (lf 134705544077493) (lf 7453367402570055188518) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113811198697607) (lf 7379481339386699038744) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639145) (lf 93461307203604) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 882783596853772302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598973) (lf 9076743951245441122378) (lf 16980598973) (lf 16980598973))) (node (node (lf 119859250970780) (lf 7896026211044618059816) (lf 119859250970780) (lf 119859250970780)) (node (lf 1564833) (lf 909820594022334506) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 909817289648668692) (lf 6376087631) (lf 6376087631)) (lf 3326247)) (node (node (lf 3825541157) (lf 9371846811632964010042) (lf 3825541157) (lf 3825541157)) (node (lf 972888033719779464) (lf 909801896485748744) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584145481) (lf 1125993373518610454) (lf 7584145481) (lf 7584145481)) (lf 3211625))) (node (node (node (lf 7379454317793297612932) (lf 7527028265980833103888) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288702993) (lf 1157515273583230988) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 6272640659568023879692) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 9224471006431507546150) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97316511015053) (lf 6420178592157042720796) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564859) (lf 90170758299670) (lf 1564859) (lf 1564859)) (node (lf 8120901719) (lf 6272640660667535507470) (lf 8120901719) (lf 8120901719)) (lf 1056881)) (node (node (lf 10551960982613844549646) (lf 9371846801737359360040) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1613893) (lf 1157560357318737988) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 945849385739436052) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 32438747504683) (lf 9372026963314640552008) (lf 32438747504683) (lf 32438747504683)) (node (lf 981896882577490058) (lf 7231862342004387381256) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16980517093) (lf 1098993765584617494) (lf 16980517093) (lf 16980517093)) (lf 3252619))) (node (node (node (lf 42334217707533) (lf 7600959357463881646096) (lf 42334217707533) (lf 42334217707533)) (node (lf 1523892) (lf 1157560353560641548) (lf 1523892) (lf 1523892)) (node (lf 119861130453186) (lf 7748515293456293724172) (lf 119861130453186) (lf 119861130453186)) (node (lf 1153058410315055288) (lf 9224281857446180896810) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5704687637) (lf 7379517370382741323804) (lf 5704687637) (lf 5704687637)) (node (lf 12685107373) (lf 135250735710230) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 7748515294555805351950) (lf 67626072694859) (lf 67626072694859)) (lf 3293449)) (node (node (lf 160532187643941) (lf 7896026214343152943150) (lf 160532187643941) (lf 160532187643941)) (node (lf 47834058006599) (lf 1157559258746617938) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 1098989367538040852) (lf 2105561) (lf 2105561)) (lf 3342663)) (node (node (lf 33538124898341) (lf 9298276022413756923988) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738507) (lf 7748515291257270468616) (lf 14832738507) (lf 14832738507)) (node (lf 17114456239) (lf 7453250307880231714852) (lf 17114456239) (lf 17114456239)) (lf 3506557)))) (node (node (node (node (lf 11074117765) (lf 6346364587667236257808) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 725157614459142152) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 7453124193896525578252) (lf 14027448463) (lf 14027448463)) (node (lf 68727597867093) (lf 9002956954059747770404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863553039) (lf 6420178589958019465240) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577405111) (lf 1098966829294845966) (lf 16577405111) (lf 16577405111)) (node (lf 1098999269854716114) (lf 747675606019375118) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139654890217658) (lf 9224480030123436720196) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 119309428007049) (lf 9371846796239801221150) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292319) (lf 891803996489564198) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 93461307113492) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 819750800968704134) (lf 9150485880549023481910) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973286981) (lf 6272532570977943535624) (lf 5973286981) (lf 5973286981)) (node (lf 974951) (lf 891803990382395414) (lf 974951) (lf 974951)) (lf 3440993))) (node (node (node (lf 110510650499207) (lf 7822122127965194256400) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015105904783) (lf 1157536164036034568) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436448785) (lf 747674506507763724) (lf 5436448785) (lf 5436448785)) (node (lf 1117027413064843444) (lf 7453376409769309945894) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 7600842263877932630150) (lf 7527091320773662916632) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622745) (lf 141300398063636) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 1098956382188781582) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243728991) (lf 9224480033421971603530) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 51131384569877) (lf 7379535391378320605224) (lf 51131384569877) (lf 51131384569877)) (node (lf 2105533) (lf 1157540564364312618) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 1125990074983677972) (lf 8523604047) (lf 8523604047)) (lf 3309867)) (node (node (lf 92919941079177) (lf 9298239979323086733370) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081294923) (lf 1125974681820758024) (lf 50033081294923) (lf 50033081294923)) (node (lf 6912811049) (lf 1098986069003108374) (lf 6912811049) (lf 6912811049)) (lf 3285391))) (node (node (node (lf 1155211) (lf 7600833256674315042832) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 1157532865769537548) (lf 11879702701) (lf 11879702701)) (node (lf 63227757764691) (lf 7748380185467472363532) (lf 63227757764691) (lf 63227757764691)) (node (lf 1144050661371592886) (lf 7748515309948968140842) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 114908697043081) (lf 7822131141761518780444) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845856939) (lf 141298384551958) (lf 16845856939) (lf 16845856939)) (node (lf 14564384981) (lf 9002758783581515202574) (lf 14564384981) (lf 14564384981)) (lf 2105585)) (node (node (lf 1318945) (lf 9298140890235679752232) (lf 1318945) (lf 1318945)) (node (lf 178125984563269) (lf 1157562556342026308) (lf 178125984563269) (lf 178125984563269)) (node (lf 729169) (lf 891820483057057812) (lf 729169) (lf 729169)) (lf 3547567)) (node (node (lf 1342130966965354539) (lf 9371900864724097204300) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388921869) (lf 6272640657369000624136) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174915757) (lf 1126034055449444374) (lf 16174915757) (lf 16174915757)) (lf 3408249))) (node (node (node (lf 112711552835723) (lf 7822338300747308433424) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 88520215674894) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 7453376395475658784780) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827377979499) (lf 9076897056040585953322) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 46732801187861) (lf 9372026939125384740892) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 747687708901818404) (lf 12685058205) (lf 12685058205)) (node (lf 14832853195) (lf 7748524301755060109326) (lf 14832853195) (lf 14832853195)) (lf 3211535)) (node (node (lf 99517413499013) (lf 8855364992568851546158) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229559387799623) (lf 1157562559563251828) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9445732885817342951584) (lf 1108000964973576212) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260747)) (node (node (lf 11068316686594672459788) (lf 9372026971011221946454) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724033677) (lf 7748524298456525225992) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654084542638) (lf 9224137738959569895460) (lf 139654084542638) (lf 139654084542638)) (lf 3506559)))) (node (node (node (node (lf 11208302727) (lf 7526956208386795044880) (lf 11208302727) (lf 11208302727)) (node (lf 34637770743823) (lf 88519813021704) (lf 34637770743823) (lf 34637770743823)) (node (lf 14966972619) (lf 9224011624975863758860) (lf 14966972619) (lf 14966972619)) (node (lf 13724936103172250681428) (lf 9224471005331995918372) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 87420906365063) (lf 7526983234382605828120) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974287311014) (lf 1125988427059118094) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 909805195020632078) (lf 1761367) (lf 1761367)) (node (lf 68727732084829) (lf 9224281872839343685702) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 972878685320454280) (lf 9298086841542593069086) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 1157540564095877158) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 115454224023572) (lf 14832853149) (lf 14832853149)) (lf 3227941)) (node (node (lf 1035927981531652230) (lf 9150548930943806783542) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 9002650693891923230728) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 1107976775717404694) (lf 7986798631) (lf 7986798631)) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 6420178585559972954128) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745419407) (lf 1157559253780561928) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 909804095509020684) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 7748542329347709157414) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1187857) (lf 9150485864056349065240) (lf 1187857) (lf 1187857)) (node (lf 1414197357364871227) (lf 141300800765972) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9076798002144061571270) (lf 6272631653468280750094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889919) (lf 9224480056511715786868) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10478164998020239958028) (lf 9297996775047603634216) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 1157562554597195818) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 909818389160312852) (lf 14967070927) (lf 14967070927)) (lf 3506477)) (node (node (lf 101716168319113) (lf 9371864833728054919240) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246156383649867) (lf 882780298318888968) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8120770601) (lf 945864778902454294) (lf 8120770601) (lf 8120770601)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 9150359758868735950864) (lf 11476787339) (lf 11476787339)) (node (lf 11879686289) (lf 945832893064945676) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 7231889365801174908940) (lf 6107619411) (lf 6107619411)) (node (lf 8121147509) (lf 7453376411968333201450) (lf 8121147509) (lf 8121147509))) (node (node (lf 7674638256168252850312) (lf 7600833263271384809500) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 107762944606230) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 7305676343195658960910) (lf 14564368585) (lf 14564368585)) (lf 3350935)) (node (node (lf 270353) (lf 9372026945722454507560) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 1157559257941311558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 1107993268392067092) (lf 1827025) (lf 1827025)) (lf 3260741)) (node (node (lf 102815948431499) (lf 9372026966613175435342) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132458639373) (lf 7231889363602151653384) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554573095084) (lf 7305658340891777351716) (lf 138554573095084) (lf 138554573095084)) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 7822347307946563190800) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685058213) (lf 1157516373229092878) (lf 12685058213) (lf 12685058213)) (node (lf 64327135043605) (lf 9224263826554996965388) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732068411) (lf 7748524331441874059332) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 30238650343447) (lf 6420241643651337650206) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 891802896977936420) (lf 16980091037) (lf 16980091037)) (node (lf 14967070931) (lf 7748542316153569624078) (lf 14967070931) (lf 14967070931)) (lf 3457297)) (node (node (lf 1026915284316102788) (lf 9150548926545760272430) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393151111) (lf 6124949611188743929864) (lf 118211393151111) (lf 118211393151111)) (node (lf 194621209395302) (lf 1126035154961088532) (lf 194621209395302) (lf 194621209395302)) (lf 3457357)) (node (node (lf 11611234469) (lf 9372026973210245202010) (lf 11611234469) (lf 11611234469)) (node (lf 14832738445) (lf 9002920909869565952008) (lf 14832738445) (lf 14832738445)) (node (lf 1974481) (lf 9002893903664964468772) (lf 1974481) (lf 1974481)) (lf 981891932425502760))))) (node (node (node (node (node (lf 1138823) (lf 981902379597906006) (lf 1138823) (lf 1138823)) (node (lf 11879686309) (lf 9372081028500401651824) (lf 11879686309) (lf 11879686309)) (node (lf 12322848423588720623630) (lf 9224317867551502254088) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 7852679251) (lf 9002902910864219226148) (lf 7852679251) (lf 7852679251))) (node (node (lf 7527046280383705464964) (lf 6346382606463792283672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772698647) (lf 891801246435426318) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785989) (lf 9002956940865608237068) (lf 121510330785989) (lf 121510330785989)) (node (lf 67627683373115) (lf 9076707919149887209540) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 5838921751) (lf 7527091324072197799966) (lf 5838921751) (lf 5838921751)) (node (lf 8523341871) (lf 1157560355171254308) (lf 8523341871) (lf 8523341871)) (node (lf 16846119115) (lf 9076743918260092289038) (lf 16846119115) (lf 16846119115)) (lf 3424537)) (node (node (lf 1324114368627277863) (lf 7822338320538517733428) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 8486466157489704943750) (lf 9002641686692668473352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007269) (lf 909817289648668694) (lf 2007269) (lf 2007269)) (lf 3277139))) (node (node (node (lf 1122313) (lf 5829873768000938803216) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 765700456466169864) (lf 11879702699) (lf 11879702699)) (node (lf 13893165199) (lf 891789696731086860) (lf 13893165199) (lf 13893165199)) (node (lf 136905641205941) (lf 7748398214159633039398) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 113811198697611) (lf 6641584554839210524696) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639529) (lf 141298250317844) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 738668406630432782) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599029) (lf 9224471024023693590598) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698373259) (lf 7379508369780556333096) (lf 14698373259) (lf 14698373259)) (node (lf 1564861) (lf 1157532867782803498) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 765702099425329172) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 3288670247) (lf 8855337977568157040698) (lf 3288670247) (lf 3288670247)) (node (lf 972891882211819716) (lf 765686706262409224) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16577781959) (lf 945849385739436054) (lf 16577781959) (lf 16577781959)) (lf 3309923))) (node (node (node (lf 6198790635083801870468) (lf 7895918111459421437968) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719377) (lf 141296639574028) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 6272631652368769122316) (lf 14027432081) (lf 14027432081)) (node (lf 113038991888536552793096246) (lf 9076743931454231822374) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 82209907429036952849072136) (lf 9372026936926361485336) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393259) (lf 135250735710228) (lf 138001394393259) (lf 138001394393259)) (node (lf 1108007568553951430) (lf 9002749776382260445198) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056895)) (node (node (lf 34636696838159) (lf 8855337967672552390696) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630403) (lf 945863684692525124) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 882798990016725012) (lf 14967038111) (lf 14967038111)) (lf 3522871)) (node (node (lf 828759099802173576) (lf 9150548940839411433544) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410282221707) (lf 1107960283042856968) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266891) (lf 1098989367538040854) (lf 8255266891) (lf 8255266891)) (lf 3342709))) (node (node (node (lf 1155085) (lf 7822230214356251344912) (lf 1155085) (lf 1155085)) (node (lf 12550856885) (lf 1098966829160628236) (lf 12550856885) (lf 12550856885)) (node (lf 981902380739748034) (lf 9076563773175485513740) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641107641) (lf 7748542331546732412970) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946361877) (lf 7600842270470639566876) (lf 1946361877) (lf 1946361877)) (node (lf 8389107757) (lf 115459526115350) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 9224137726864941989902) (lf 16711884953) (lf 16711884953)) (lf 3547567)) (node (node (lf 1351717) (lf 7600977387255553949740) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1157560357721391178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105565) (lf 1107994367903711252) (lf 2105565) (lf 2105565)) (lf 3227975)) (node (node (lf 102266125508746) (lf 9150666041026793046100) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912724082829) (lf 9224137723566407106568) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734767) (lf 9224119724561060380708) (lf 17114734767) (lf 17114734767)) (lf 3342715)))) (node (node (node (node (lf 9463472261) (lf 5756068777307456864272) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 725156514947497992) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 639588114242846732) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 9002920925262728740900) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 9150287705672744402968) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 945844441963970574) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 9224479999337111142412) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067032763) (lf 9224317900536851087428) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210772) (lf 8043681222930297585694) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 1157518573862993958) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 9224480000436622770190) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 96218610196615) (lf 9372080995515052818484) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 639585915353808904) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1125990074983677974) (lf 16443547813) (lf 16443547813)) (lf 3473751))) (node (node (node (lf 1188989886728896521) (lf 7379400270195359711248) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 105015105904807) (lf 891801246032773128) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465225) (lf 1107962482066096140) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982748884) (lf 7748515307749944885286) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 113811198828687) (lf 7600842268271616311320) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 93469293232148) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 891790796242731022) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549821) (lf 9224317903835385970762) (lf 16980549821) (lf 16980549821))) (node (node (lf 119859250954378) (lf 8855256902879259574312) (lf 119859250954378) (lf 119859250954378)) (node (lf 2105535) (lf 1157536166317735978) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 945846087204503572) (lf 6376087583) (lf 6376087583)) (lf 3162411)) (node (node (lf 2751766537) (lf 8855419042361449857082) (lf 2751766537) (lf 2751766537)) (node (lf 972891882211819656) (lf 945830694041583624) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584145449) (lf 891820483057057814) (lf 7584145449) (lf 7584145449)) (lf 3260777))) (node (node (node (lf 7379454317793767399558) (lf 6420241635954756255760) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288670225) (lf 747686058225090572) (lf 3288670225) (lf 3288670225)) (node (lf 8855378520966094717072) (lf 7231871351402665394188) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310192311) (lf 9224480013630762303526) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 97316511015049) (lf 7379409283991684235292) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845889723) (lf 91262015512598) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 7305658328797149446158) (lf 8120901717) (lf 8120901717)) (lf 2105599)) (node (node (lf 12819095695) (lf 9150539916047970631720) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 1126007667169984545) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 1098971775351734292) (lf 778329) (lf 778329)) (lf 3473729)) (node (node (lf 58827026571307) (lf 9298276015816687157320) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982089117834) (lf 7453223270889304653832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175112397) (lf 1108000964973576214) (lf 16175112397) (lf 16175112397)) (lf 3277175))) (node (node (node (lf 42334217805837) (lf 7822320286348798918672) (lf 42334217805837) (lf 42334217805837)) (node (lf 1523894) (lf 1125988426924900364) (lf 1523894) (lf 1523894)) (node (lf 1744981) (lf 9002893890470824935436) (lf 1744981) (lf 1744981)) (node (lf 1153058410180837560) (lf 9002956957358282653738) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 29139004497941) (lf 7600977378459460927516) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 141303753916438) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 9002893891570336563214) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 160532187676709) (lf 9150404811357684154414) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468220762757857351) (lf 1157560358258262098) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 1107996566926999572) (lf 1777825) (lf 1777825)) (lf 3162443)) (node (node (lf 24741897609229) (lf 9372062998708729348180) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 9076680864566774104072) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084739278) (lf 7748398213060121411620) (lf 139654084739278) (lf 139654084739278)) (lf 3359103)))) (node (node (node (node (lf 13221601413) (lf 6420151563962208682000) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 1157503178686709768) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439695047) (lf 7748272099076415275020) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867061) (lf 9076743930354720194596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43433863667727) (lf 6715326495137909162008) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292327) (lf 1157559254183215118) (lf 12819292327) (lf 12819292327)) (node (lf 1098997070630109380) (lf 765690004797292558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 138555311210682) (lf 7748542346939895201862) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 101165808427144) (lf 7600977379558972555294) (lf 101165808427144) (lf 101165808427144)) (node (lf 17114325175) (lf 1157533967026012198) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 107756703105044) (lf 14832853205) (lf 14832853205)) (lf 3359007)) (node (node (lf 1035927981531660455) (lf 9371846809433940754486) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4899512329) (lf 7305550239107557474312) (lf 4899512329) (lf 4899512329)) (node (lf 843847) (lf 909818389160312854) (lf 843847) (lf 843847)) (lf 3473761))) (node (node (node (lf 92919001325703) (lf 7895909104260166680592) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226795) (lf 945844441561317384) (lf 12819226795) (lf 12819226795)) (node (lf 5436416017) (lf 765688905285681164) (lf 5436416017) (lf 5436416017)) (node (lf 1135041811574325428) (lf 7748524314949199642662) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7600842271574581174410) (lf 7600959361861928157208) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622837) (lf 108862456250388) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1107963581577740302) (lf 122609976631495) (lf 122609976631495)) (node (lf 14093889002893577273406) (lf 9076897078030818508882) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10478020867438799912972) (lf 8043618178033072422952) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1515697) (lf 1157559256062263338) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 765703198936973332) (lf 6375989279) (lf 6375989279)) (lf 3326251)) (node (node (lf 97318121824393) (lf 9372026955618059157562) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829174317131) (lf 738665108095549448) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121098313) (lf 1107993268392067094) (lf 8121098313) (lf 8121098313)) (lf 3408241))) (node (node (node (lf 11476770955) (lf 7822194185559232315408) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 891801246301208588) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 9002758782482003574796) (lf 5839167571) (lf 5839167571)) (node (lf 1117028512710705334) (lf 9002893906963499352106) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6493974569610265067656) (lf 7895918118056491204636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 2056379) (lf 93461307203606) (lf 2056379) (lf 2056379)) (node (lf 14564384969) (lf 9076545759876487626766) (lf 14564384969) (lf 14564384969)) (lf 3187075)) (node (node (lf 270367) (lf 9371927866530652176424) (lf 270367) (lf 270367)) (node (lf 178126521434181) (lf 909835987185123398) (lf 178126521434181) (lf 178126521434181)) (node (lf 106390194915959185433296928) (lf 909834881834975252) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178821)) (node (node (lf 1342130966965370923) (lf 9372026965513663807564) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 51132458688581) (lf 7231871349203642138632) (lf 51132458688581) (lf 51132458688581)) (node (lf 15369609389) (lf 1126035154961088534) (lf 15369609389) (lf 15369609389)) (lf 3424633))) (node (node (node (lf 95117487743109) (lf 7896125277042280857616) (lf 95117487743109) (lf 95117487743109)) (node (lf 11363716799950966136852) (lf 141296773808142) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158293) (lf 7748524300655548481548) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 9224471008630530801706) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 2080579607) (lf 9372080982320913285148) (lf 2080579607) (lf 2080579607)) (node (lf 16980091061) (lf 765702107411333156) (lf 16980091061) (lf 16980091061)) (node (lf 16846135515) (lf 9002902898769591320590) (lf 16846135515) (lf 16846135515)) (lf 3244303)) (node (node (lf 125906229502117) (lf 9150512897748741242926) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 1157562559697469558) (lf 118211393167559) (lf 118211393167559)) (node (lf 876647) (lf 1126015363751493652) (lf 876647) (lf 876647)) (lf 3293515)) (node (node (lf 97318390292645) (lf 9372062999808240975958) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432077) (lf 9076689871766028861448) (lf 14027432077) (lf 14027432077)) (node (lf 139653413453998) (lf 7305793448880598712356) (lf 139653413453998) (lf 139653413453998)) (lf 900827137522073616)))) (node (node (node (node (lf 13355786375) (lf 7600743184681767469072) (lf 13355786375) (lf 13355786375)) (node (lf 11142112670088899674126) (lf 738678858701897736) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 122609439694991) (lf 76967290503180) (lf 122609439694991) (lf 122609439694991)) (node (lf 13724936103172250681396) (lf 9224480012531250675748) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 96216999387271) (lf 7600770210677578252312) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120639543) (lf 1157562552718147598) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 945833992576466958) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732084797) (lf 9002956972751445442630) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550660253) (lf 9372026940224896368670) (lf 12550660253) (lf 12550660253)) (node (lf 516157) (lf 1157559255793827878) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 134148203397140) (lf 14832804045) (lf 14832804045)) (lf 3260709)) (node (node (lf 1384489) (lf 9150666024534118629430) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 9076437670186895654920) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1125991174495322134) (lf 6912794663) (lf 6912794663)) (lf 3162467))) (node (node (node (lf 110510650499205) (lf 6862900443329807499280) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226767) (lf 1157560353292206088) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 945832893064855564) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 9002920926362240368678) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 9298059816646293913624) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107371) (lf 115459526115348) (lf 12685107371) (lf 12685107371)) (node (lf 999917878962176198) (lf 7231862345302922264590) (lf 999917878962176198) (lf 999917878962176198)) (lf 17114816735)) (node (node (lf 85837127663781805736230924) (lf 9371783751342576058408) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 891820489163980868) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 945847186716147732) (lf 17114587355) (lf 17114587355)) (lf 3359023)) (node (node (lf 6789194545579406164104) (lf 7896161336625625464904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188956235) (lf 891787497707847688) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621361844068073544) (lf 1098987168514752534) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3506545))) (node (node (node (lf 13624270987) (lf 9371720687753653223440) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 945844441829752844) (lf 16174686381) (lf 16174686381)) (node (lf 7718232147) (lf 7305676342096147333132) (lf 7718232147) (lf 7718232147)) (node (lf 66528440393817) (lf 7748524317148222898218) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7674638256168252833928) (lf 8043555121041219354652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074925) (lf 108862456250390) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 7453250295785603809294) (lf 16711885013) (lf 16711885013)) (lf 3416479)) (node (node (lf 1319071) (lf 9298275998224501112872) (lf 1319071) (lf 1319071)) (node (lf 117111478853765) (lf 1157560357452955718) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105567) (lf 1126007667169984532) (lf 2105567) (lf 2105567)) (lf 3293509)) (node (node (lf 102816082649227) (lf 9372081009808703979598) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249052440094493458444) (lf 7305676339897124077576) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131956697825452) (lf 7453232293481722200100) (lf 131956697825452) (lf 131956697825452)) (lf 3219847))) (node (node (node (lf 112711552835717) (lf 9372026932528314974224) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220149) (lf 765700456868823054) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400632852) (lf 7748542315054057996300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727731871803) (lf 9076689904751377694788) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 7527046288075924013086) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 1157533966891794468) (lf 4228341807) (lf 4228341807)) (node (lf 16846151899) (lf 9002920913168100835342) (lf 16846151899) (lf 16846151899)) (lf 3490065)) (node (node (lf 1026919682362613892) (lf 9371909855430677545006) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489772093634) (lf 6272523563778688778248) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 747687700647411734) (lf 1892581) (lf 1892581)) (lf 3490125)) (node (node (lf 103915460059277) (lf 9298276025712291807322) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 9076707886164538376200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974449) (lf 9076680879959936892964) (lf 1974449) (lf 1974449)) (lf 1144021519950659638))))))
set_option maxRecDepth 524288 in
private def p31630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e5251fc9890da21b542f086cf0da627644eb8fdf02ee176a4c4c6d10daa1b3c36989d913b6275c4c48a3f0c2e3f7c2c58f949fc300840064fdf8da21b542f081eb160a3e542c48b4b0b6e16e47eec3551f6b1ffc0b54a3f8da61b442c38630944b161c7ca49f78e1e1fac38247bb8dc61eea490c015050520260ee80fd0daa1b4c36789211f6a077408088090ada157c1a0833f06760cbc0a9805b1faa09ac3168fab04de0b4c0928fd913ee11b42628023001a3f7451f828f144a16ac0e4819a9fbb0cfc19a800f04263f6e36a86d10bb93f6636986cf0b42194a516ca2d146127de36a86d30d9e15b42af84c113ea16dc4fb4fd58da61b442c3862e9fa7083c2ee4fb583ba03f42af8341065e3f540a9805b03ba03f40808fd30712202419d833504d60a0c7da800d0036008c518858b06ce28b61c68a2c90131b3c2b6855f068e0d2c25f88089f6b05d47da4fd38ada159c7e9849a9faf00cc0064fd38abe0d041978fd51fa6054a7eac6d50da61b3c490c91f0b6e24827e9c05b1fa30d1436a86cf067e0cec7e985b70b7a3f444ae4fd3868a1b5436986cf067e0cec50285bb12c23f467e78021001a006400981c89f9f0cfc19d81c1038e02860088ee6813f027c05085f49f9b05c41414fcb80c600327e4c59f1f8f0dcc7e2c3571f873bc43b14fc187fe17827dfc2e30d493b3e3f587e893473b3c0ea4997932e0d6236bc6d70e3205ba4d0c351132f1d84391816e92673d440c447ff8e421d7e3c8875e83bb1b3c36989a30daa26843ff86d10ae215b42dc85b71266265c0ee85870bba176c3178fbf06b60e9a7bbc5ab0b09077636786d513421b4c4d185b7132e16e449987ff06760cd4137826b03ba162c14147b982261c1c37087b90bf5077636a86d1067e0cec2ee85db02e2072401d8041001a077403a8f769f7f1b4c368833f0676161431885ab02e207027dec03b00820032564c65d15913eee1aa87578afa1d5c7dcc7dd0f3d3ede10985dc9f6b1b543688fb38b1617727d8c56d06820cec08c4faf85ae09ba7d6c6090af93eae2c78f109f53016c0984fa78b4217ba7d2c2d702513e8e2d183869f4301540064f9f8ae215b400b800f07613e7601787250dd31f743744f3f8da21b3c28286928e5b1cb479f83729f370cfc1978025004609027ccc05b00193e5e13a816e9f2b1b5436885da9f271b3c2a48574870f0d1c1c34f8588863e127c8c6cf0be13e3e21e800d0fde0d141d44f8d80aa021a7c5c74d0a693e260b082ef06160d0a7c3c095012622527c2c35b07513e0e26e849492130d1421e853d161e24242ba83c309ba0da27c0ca5314aa0d0a766c35b0a3e0ffa587c5170a320da2553caa7154a0d0a457c3c30855227e44f8091115d25c62be8ecd03a5242621e8b0f0ae9240e48480950126240a484c909012225c27bfc34506cd1d363a683249efb05c40e44b0f873610aa3f7c34706f200323ccc05501051dfe373879c8e7b2c3c09b43e18dca1e642ab41f58a2207d41f0873d0f361dfa3a6c74d0fe21fba7bdc1c7004a0eba57ccafb15f20d0a7bcc2cf149b0a5c1374a4b84b60bcc0b88a4d14960d0a7bbc25b05e605c41094b0996122c2c1a14f7582c63da42b683429ee70bcc12d8342822f058c08b4b0f8e2a0c94372875095572aa455583429123057c0b18890961b2c3458783429ee300940064ab1955e2ac41a14f6f877a3db678581d49ed716242c24f6982c6046a37ac6f50fbe1dc2794c57d1e52061a7b3c5a30b093d962d085848def1f3437b4f6386920f3a7b0c6bb0b42196235cc2d503d10dfe1a3837e8a6b1b1c29a86b89ebf1fac387477b8ef61fac3db4f5d8f9a1f8249cc5a10cad1c0e3da8702926b1b54369893b126a16dc49c4f399e720dc276cc7910ed51b6636c8ed89eb708540eb4f598436075a7abc01b01653d560c38f5382da3d4678d87249e9f1b4c2b685670c1e126c23e89c29e43014c79046db8e6a1b6c3bb83bf1e9b0f442ed49f38daa1b4c4f946dd8dba1cda7a5c5cb1e930f047a3cf0b03ad3d1677b83709e871b743964f418e5a0dd479fc6dd0ed93cf6008817c9e77061c79cc76b0f221caa4cfc6d50da616ec2de899e93e716ec2de89f29e6f004c7734f0f9e1e15f279ac7cd0ee51c8e36e87229e4f1b543688f269e670d2400b83eb06d13cc60b78f2f9e361cba3c2cef10f093cb636a86d11e591e263c887888f0f1ed43c34f2d83fa1772795c57d1e531c9c3ef87a09e4f0fa42ed4f25834a05b2791c38d06e13c8600b800c9e3f03cc5624f1d891618ba78dc7dd0e311bc63ee86f09e333c0c1df4ecb9d961dca78bc03501b93c56065801b1e27014c05a49838c82260a788c6d30da20a043184f0f8f4e3c241e04f0d9de60d52785c7351e131e443bb4f07834a2c0a782c1a515f53c0e3bb857d0db61e9a780c1a516093bfe0298efd8046003277dc3c11df30dd477bcedb0ee13bd61df83591de71dbc778c7dd0ead3bbe36986cf09761942776c19f030d3bae14781889dd3014c773c01b00193b96029800c9dc7180c2be4ee19d92075a76fc57d06ea3b763d08edb8fbe1d9276cc73303a93b5e2be8ecd03ad3b563e687329da71e8c2be4ed1897e1942767c57d1d9b1ccc765c7cd0f453b263988ec78fbe1c9a762c6d50d9e08cc2f84ec385363b062d486529d7f0cfc19d818d0381) (ReplayFast.packedGroup 6 0x19fc4fe846513ea03fc48f815302463f42123c6d10d9e1b54503851505d2009c05589eb1f62231c3698a0509a60aa4063856d0ace04cc30780ef131a0cec19a8283093616447f341338e2a1b943f686cf0daa10d2063c159026502ae36786d30daa28143688a0705d214542b683410676031a051c6d10d9e1b5450382e90a2a1b4c502856d06820cec0558027014627ac063c0c7099e056415480f10267044c4fb813a814702ac36a86cf014627f4281806303ea15b42b384930daa1b3c405856d0abe0d0419d832f0026003400d801f02a612fc48f89f501fe031e08c88c681571b5436780c7015627aa063c6cf0da61b54502833f065e0cd419d8f75118e0aa42698571068200d406f887f0da2281c174851502b215b430a80f1054604ec36f87110e0a1b84089878b005612044e6834d076102ae36786d5067e0cbc19a833b03ea3dd44638571068200d406f887f014627f42818063101602ac00680c7026600a47fa41338d9e1b542b8833f068200d406f887f0ada284c218806b1f0a05da063c6cf0daa0cfc197833506763dd44638571068200d406f887f0ada157c4e68f1f00561c1c51c84bf1fe228c2055c6cf0daa0cfc1978335067607d47ba88c70ae20d0401a80df10fe028c4fe85030156273401580e5147102ae2b8856d06be0ec2051c0630d9e1b54405856d0abe0d0419784eb0266153c2a8852d0a5e14ac4ee891f13ea054c04780a3015e02ac20d887f130212fc26282470c72003423581f10e8e056436786d30daa2814362856d0ace0d0419d80270026031c08c849b0df6231c30786e105521f5c331413389d6018c099812f09d6018c01a86d50d9e202c368856d0ace0d0419f833b066a0b4c08c870f118e03bc078898d13d60f341f4849b0c5a3eac7db470f806a1b54367856d06820cec08c8a47118e1b3c36986d5140a0aa426986d1140e0ba428a8159006a1b142b88341067e04ec38786df0e0a1e4c0898557004e030c7f4473b88ca124a173c6d50da217820fac6d10d9e1b5450382e90a2a1b4c50286c506760cd40fa86df0fd20b9c7df86a5131a183c14142e78b163e5436a86cf0da2281c3698a0505d207d436f87e90a2a1b14352861513d6183c173856d0ace0d6c24d46f980ba0032373c59106cd0b9e36786d515463c7c373898d01de0b9a373c17302e23f6a319c05f001910de36a86cf017a01a44b4801102e23ec402844358da2281c17485150d8a1a92151c6cf0daa1fa43688a0705d214543698a050d8a185435241f58da21b3c36a8a0705d2056401a86d3140a15c42b68341067e1c14151898d1f62231c26982a90222043c01380f101be27ac43f8029005625744e6843702ce05c44b48069076209341a6835b02ee10d40fa4437867e0cec0e442a38d9e1b4c36a8a050e0a0a8c173cfb1118d0a8e151815909a603bc087424f95922b120f8c6d30d9e3b0a04fc29b0ca500de36986d11e3900d602a80350d9e1b54405800d002e005401b88c70da2281c3698a050ada159c19d8335013e3eac02a80350daa1b3c405833f067600340078f9f03923c7a0c7c4930c65027e24d828313d63b2c4c640358d9e1b540c7809f0d9e1b4c36a8a050ae20d0419f80dd006a00cc4a6418f8d9e1b5443f824f031e00ec4e684370abe006c197834102a6247c00e801f004e00dc463833f067607040f88241130202441738a770b421b9a173c6d50d9e063c00e833f065e006c43f8027049e00ec4e68437067607040f882411f2107c60b386cf0daa00dc463815b00ce1b4450381cb03f625a4173824d03e2032439d87eb0df13e4636a8f90831f093c36a833f0676063a3f7c6cf0bdd1c1e19f833b004a071a127c6cf0daa21fc01b88c712ba093c78f80290ae215b41d78431800e000436a86cf0abe0d0419787ef0046277450b81530126247a127c6cf0daa21fc4ae824f006e231c014800700021b4c50282a909a6056c03386d1140e1b142b6855f06820cbc00d801f003a01440a9891f0862032437d86e10e0e1f5c08886e701fe03f431c89f503ba198c25f86150c2e27ac4c6846504ce04c2218c6cf0daa15c42b6855f086a10c40bb89dd08560fac1d34ff5937a25727f9c15b0226032438387d90df51d1e2b8856d067e0cec0e383af1e3d1b9e36a86cf0ada157c19d832f098a0a744fa810103b900e63738746806f0cfc19d8335065e3dd400786d50d9e202c3698a0500aa003401b803912993fc625289f49fdf1e6c3854fe180be3f827f6c6d50d9e169411e85f09fcf0f447ca4fbf8c2e3efa516cfed145a0e445a0418f838e064c0c78f90929b1b54367894d0b6e3f9a4a6c6d50d9e25344e64f7d867e0cec7be46e38dc61bf238bc7f10e2d1f2e3ef87ca9fdb0e5c5164feb80b200327f4c0df10fd3f9e2de895c9fcb163c0bf494d8b7225327f1c6d10d9e1b4c50486d5140e15c42b683b11fbf16dc4e94f7b8da61b443678a090c7e27e278fc6d50da61b3c502895d0b7a2732765c6171e3d28fe3ff835493b30d643ffc7ff02d9275e007800c93ab3b742be49bd8ae215b419f833b00763dea4d0c6d10d9e0b5434a49898afa3b2c1de4177944a262413886d10daa17840f586cf0da627644ed89d70ae215b42b38a3f0c2a27540bb8f950afe1624248865d0b6e26f41d38eef169a268458341778da2262436a85e102ee)) (q (ReplayFast.packedGroup 6 0x32402086d10d9e1b4c504802b0682157c19f833b065e16e44b181c90086011444088c902a6248c0488093130a277c75f83770861093e1098fc082372a5c32e8a9a8223124423989f081eb162c79640c98da21b3c3698a0900560d042b8833f0192220406e8fdf0da21b3c3698a090056010c29640c980820a9c36886cf0da6282401583410ada159c19a811b0192051447b8551073a126c21b89f1158a29a407a85b900d2263c4b1817112d50326013802b0872094c0ae86d10d9e1b4c504806701921c0437e87550f7a1e743848fdf004e010415386d10d9e1b4c504802b0d8a0d042b685670abe0cbc1ce849b13e2133c1278437152e2d2c2dc847b12c6155c02288c90552120408844378da21b3c3698a09054e15b42b3849b13e2093c23b8617169219745a6835b8b4e3bba127cac5156a093c23985a71dde2b0208dc35b002a046c09a435b8d9e1b441a0833b0ada04744648167054e00ac2b38335028a1b9447b80f101de27c44c7849b0dfe01a4035896b13b605c41ad84368dff1b4436786d3141200ac19d832f142616dc01489d312c60d6c52582e68aa31b3c36885508df70ea451689d28dcb291c50d80bf14e51b861f580590109010636886cf0ae2010436fc6d3141200ac2b685b7075e274a09ac6d10d9e20347d0404182361b4436786d31412203401580270b6e16e44e989630dbe01140218041119222040ad82a909a610e437080c91fe61bfc38086fd0f361d543de87510f3a1c240888fa10da21b3c2af832f0682054c49186c50ace0cd45218145028e052447b8325026a155a370c6cf0da200ac3698a090b6e274c2dc89630086220402288c90dbe009c1a08567066a019c37086e5028a23dc03480ef12d605c44c746e5805610e436886cf0da6282446484d30552056c36287b88dc3019c01586cf0da21b4c50485b713a616e44b1804511920cfc19d81c10dc20a9c36886cf0da628240f8824e8dc30a9c36886cf0682159c19d8335028a0a0c47b80ef131d1b7e01586d10d9e094412989630086220230bc2a70da21b3c2b68567069a11f430b4655854e1b4436786d3141215b42b3833b066a0a0c24d898f0c3227c208dc6d10d9e1b4c504802b02363f7a30bc49b13e1046e2b8856d02360de430b83ae82371b4436789df0c2e195444083410ada157c19d832f0236054c46489230126285c01489bd12c5198e3df879b0dfd19561a08571067e3c5a316c25308720312240c1530292248a153c6d10d9e1b4c504802b1fbe1b44367834109020cd42b382a7028a01544068f9f0019185e36886cf0da62824015803b0a59120636786d10da62824015848113a626f4296461588ca04aa153c2a70d9e1b443698a09005615c42b685b713a6091c1d342a78d9e1b44153855193a6120601586d10d9e1b4c2db8a08854f1b3c36888f70ae215b41538247075d0a9e36886cf0da6282424082a70552258c02288c889030e7401380370c1e1b4436786d3141200ac362856d0abe154446484d30b72258c021888104a610e430a86630c7212f44fc861713b60d6c4f880f11582120455c461782b2144c03580c90e021bf43aa87bd0f3a1c242ab84a902211856015843904a61b4436786d31412134c0ac87d70fb61f643cd86fb0e160324089806b01e2276c1ad89f08aa31b4436786d3141200ac022852d8b72258a240c6d10d9e15b42af8639094612f44fc4431934a1954218443792c616ec4e940378b1a00da218c6d10d9e3dec21889f8886b1e6c38a443182022bba151c5870b09091e1a385871ecd07d636886cf0d2905de36a86d1027b161c2ee412380561b4c36789bb0b7224fa063c58d0b09030e36a86cf0157168c2f74035806a20e4037885e806b01ac03688e080571b54367856706820cd401a802b028a23d2051c05b1df900ae01a86d10d9e1b5450386d3140a15c41a0833f06760cd419780ab01be3dd443f88c7005605dc0358a13005225745128a690c2e26347be85e080571b3c36986d5140a0cfc1978335067602ac7ba88c70ae20d0401a80df10fe028c3688a070186031c30a861713d6263476689cd1e3e00ac50980691f9a25a2063c0c30d9e1b5419f832f066a0cec0fa80ab1eea231c51e810d1589030e2b880350146159c1ff85890d9e1b4c36a8a05067e0cbc19a833b03ea02ac7ba88c70552134c1a080df10fe1b4450382e90a2a0564362856d0abe183c01b86a50fd21b7c3c987d50cc618e426089f5094e12a45318a390186155a055c0a303ea1b4436786d5140e0ba428a803510161b4c50286c50ae215b42b3855f06760cbc01380ab13d63ec446384d30552031c307812302ee3b341ff89cd0916202435287e9129a1b7c3ea86630c72130414e89f5003a064425384ab070a2d6a091c3d1144a031e36886cf0daa281c28a82e9004e02ac4f58fb1118e1b4c50284d30552031c077898d0ada159c19d833509360a0c2c88f950da21b3c36a8a070a2a0ba401380ab13d63ec446386d3140a134c15480c70ada159c077898d06760cd424d801305060564091813d006a202c2b88341067e0d6c21b887f01b604ce00d8f9882471b3c36a8027015627ac7d888c70da2281c28a82e90da6281426982a9018e03bc4c681f50d8a15b42b3855f06820cbc38a86e50fda04cc30784950936091c0bb835b139a20243518267136e) (ReplayFast.packedGroup 6 0x1c9c3f086d308f618f432087a28fc31b4c3f0847a8fb715c42b687db074d1f8631e8641138d1f6e2bf8f268143169405047d782de1c662be8fb90e3102862d180a08fab1b4c367802b140216e44ab47b98daa1b4401589fb0cf226ba380c65d1339028605087b90e011f3679c818a8f7f3b1c3ac47b983b608e43d4c2d303d11e763ab83588e03168453e833b065e0a74380479b8e6e1e745af47378f361cda3d2c4770cba27823d1c9f312a11e863cd879d96b6129c570479b894612ac57447778d9e1b443b940a18d9e1b44050877385ae1a523b5c47b0daa1b4c3a38679126a26cc2de89a68e8f1b5436986d10e8d1d961478ada8e6f2dbc2528aee8e673b641ba447b8da61b3c015894d08f616ec4e8472d8b06140c23646db8e6e1a2c3a587e681431b6c2d285a30b4202840ed85830daa1b3c39984210bea0f3c10a85030e1e0aec3968b1d01ca2b523a8c7a50af91cb62b6855f097a1cb42c181db1f9e1d445af8765051e2b823a8c58303b60f2c2c987510eca172436a86d30ed60a3c57484a31dc2061c4f989c50b72271a3b5caef01ca2dba3b2c33b065e0a74393c6d50da61c9c4cf89930b7226523a8cb7716e2128c3a8818b051e2bca3a8c72b0f221dac1b983e90e0d1cce2d285a106760cbc14e85a30b4216943808a7c8e4f1b54369892f126216dc495470195122a6c36a86d30ada157c53b84c5051e12ac4ce899b0b7216dc1b346fb9e560622050c0a10db72a042d285a30b42076c2c18fcf16562ce419f832f06760cd458686d50da615b42af8adb098a0a7414784ab133624b42dc899c8c7719e433b8f4888f71b4c367894d12c1077636986cf08f6077431e863b12d9077636786d308f6077431f897e8d073d040c540a18b4a168432a8683042a1b6c5b58b1b16ce1724304859301423ca236dc683042a168c2d085a50b2615fc36a86d10b961c0436d86fb03ae1cd439987910f9a1ddc3d185db07a20efc2768fad0b0615b42af8b6f098a11b201bcb7316de00dc5a646db8d0608542e585a10b4a15fc36a86d109d61bec36d81d68e03172c2d085a50b260cfc19d8335065e2c8c5bb870f0576075c39887330fbe1f3439387a3030e3b8c0d2870116e91c563d4857c8d07168c32a85a10b4a164c36a86cf0bea10043418b6b16ce2d642e486090e2a1d4476f47558f4215f23a8c583093a128c2368b628e2b2dac5b386090b922c6c2c984eb0df602842be86090f421e8c3ef87cd0eca1c9c3f083750312190434540a183b6160c78381a9014228d237dc33b065e0aec37e46838daa1b3c2fa84010b4616842e586fb0d061c523a3ca0312b616f44e5472d83b6160c2b8856d074e3cdc1d747158afe1b5436885db0bba0f440f586e48d07172c34186858d0a19fc020470f86760cbc37e468387821dcc3e687a30b96164c2bf86d50da2176c2ee83d103d61a0c372470b802a05f2341c57d0cfb1a0c33e80408df7164c2bf86d50da21bec7a683bc8df72d843b887730fbe1f343b287a306e21bec383c38d16a91c161e883be8e033eac58446ff8b0615fc00b83648dfb0a7413746fb96ee2d84771837516ea128c01b8b708dcb172c7b74617871a0d520edc1db0c2d1b7e4318873012e210a0edc05d0ae201942bf86d50da21b3c2af85a3085617d40ed85dc8c2f1b542bf86d10bb6185c1f4805b0ca91b162be8edd06e119562b8855f0ca9185e2b8855f0c2e01640298655899e168c21546178afe1b5436885710ace185c1ff85da8c2f017c267857f0daa1b441e285da8aa3240c436452d8ace15b424d833b066a0a0c3698abd16ce2d145818b6504ea11f432e898a899f1b54367833f065e17d42f780518b4a0902027c0510002013a17cc2f90269120612e80da88f725bc4c1897c875b0d2c098846d0a8e054a1d5c44d04ca0372173c3ab0ad60eb2153c43b115d092622185190ae9051612485fa827f18ac29086b0826b05840a2411d868609e410940c98b120d92061c4d70a8610f42ba404582b20b94034813e80831b3c36880411f622322020c0c900820b9c00d80c300ba011415386d10d9e2034562800d00221952064c045054e1b4436783410ada159c19a849b08f6051406440c3808a010436886cf0ae215b4061801b00461bea061c0c3023a04d223dc11d0082014c36886cf101a3b9c173c0451fc50476022800f002a0472061c045054e1b44367833f066a030c1738011042619544b58b0514d207bc59b42e78ace15c402282e707fe010402f80c300361b44367880d00190b9e36886d5067e0cd417340c38da21b5419f833501860b9e1738213086f162c2ed40c38ae20114020856707fe10dc20d80c2886f1b3c36885710dbd0d9e2cf872d0311011636886cf0da62824406802b0ae215b402283670b6e16e44e989631f7a0eba1b3c05b0081046e2c48366808b1b4436786d3141200ac0228fde822308c40f440c993e203c447b4045873a1b3c36880410046011400c880d1f31011636886cf0da62824015833f0676072429640418da21b3c3698a0900560cfc19d8041019201142db85b913a6258c1ce81c8808b011402082a70da21b3c3698a0902220d6c08d44319f6a0d5a088c045150a0a9c54b86d10d9e15b42b381111525047615386d10d9e0d042b6856706760cd4141811d0caa126c4c788c9158a03cc4f840458aa2))) (q (q (ReplayFast.packedGroup 6 0x3b0e13a8c2296570a141354b1d8956360a587cd2901c2360a046c0e1176d0226046800301112c262358469096229da581c41113f52bbe0708d5a8cd70ac43354ae987822b86275846a891312242354adb8712067c7ee47df880a1f7a36cc6d90e391f7e3ef8370871716741c5849f06e52b56769857d1e6a1d7c1df8ac989d611ac2378358930b08544c24ab99b1603846984aa38a0a11aa54dc58d09160da24a2c38912892a5e0ea82bb04d925ee39a8ed50ebe3c247698355077a164c4bd4a939952038464a4a899b2a038469d4a81893a11a253ec49d144929de27884fb0ae929ce26b846894c7005c1b24a4b851e1eb2523c48708d5290e78d89f8947338bc10d8cec9463122c2344a2589d611b24deced30afa3cd43af89bc88b311641ac40cd819a020a50dc57d0e6710143994a179db20dca509c0e5194d28260728d84940f03946574a0581ca36ba500c12b02c2050c2ba49fd8dba074a3a9c2a90ea527ee1cc838293f3068c0b549f581ca36524f9c0e51b0527c6147818a93d716740c5428d8436062a144c28d05121d4a4efc9d506e527760728d7e93b70aec09449d39de60ef24e6c1a91e51272e769821b1daa074a4e2c2bb050a09ba4dec35908b20efa4ddc21b03a526de1c883729367157426049af850a067c0cd49a78cba18824d2c2c304d9266e140818085930b244cd499f880226224cec5910fdd266e168834285fb14a417e8134932b169411581b103310fe61fc836893270c540a9498f817e01ca4c6c2710c69261635985f6928b25141c14983835e05aa4c0c2851f5d25fe11e819892fb08543bf497b871210041c1496f9e5e05aa354c6a90d2d25b610a85f90be525ae78683bc92d31b740b581d3033e08540cc4963868a0032063c345018d258632e87f58eaa1f2c32343e187c21fd24aec0e51b35256e2c8836892af0a1432349538502227a4a6c59100320da24a2c4010779227e16b826c8fdf00640c047df877a1f761c483d106c91f661ce801f00911f060ea82bb0f811f5e7698ed503aa1f5c3e1c2bb0f851f36155829c8f8709c413647c184da09c40b747bd880a0dd23dac5fb0f76155a08ec2f302391cf60ac873c8f5b166447a43cf80c60f3a3d0c59b0f41046e1a2811a8f4b3e1c44f41db8682076a3c8c0630f491d2e2cf87cc828b1b340a246c985663dca09dc159027504de0ac81368273056409c46b78d8e1ada062c15d0189044e0ad8112821f056c08746a18d921a82352c6c90d491a8e36486a28bf71b342fd46ef8e961bba379c7910de51bb63c886ec8efb1ef43be47418f7a1d023c6c7d90f191e2e3ec878a8f571ed43e147a78fbe1eb2375c7df0dd51e5e3ee87c08f2b1f743d5457d8f4e15f22abc7970aad1e4e3ca85568e9f1e4c2ab43258e9e0c9217cc6d501421fba0abc3451e41052e0ab814a829b055c0a6407d80fa0be2153c53d054d24fe2cf818a827f1b4409f448182ca1202370c0170dc11b9e00c86e681930d14064462d82ba18b249ac0a11f2124c61a28b0e81bf059406f40d982ca036206bc16501ad03760b280dc86cb0d141b240db82ca036a1e5c3490795054e0af815286d30d141b44469869611a2233c34b08cd24be2e583be86c70d141b14385868e0e121c0c34707010e0e1a3838288d70d2c23543c986920f2208cc16302310f361a483cc8cdf1b4c337466d8da619b2335c6d30cd519a636986688d871b3c36146b18da21ac2431c05710c50eae0b283aa925b0d0459549238b4a3b123bfc5f9080217ca3a9c3250aae1dfc3a9491f8b46109c011838691ef014c065808691eb06940c448e18b8e166c25184ed1df523262378356918f0cec19a82830fe30b4c136473f8fe21cfa457c6d10d9e1a4a440c37110ff3b6c38d486d8e3205aa3cfc79f0af9044602e8110879f0d241e781250175217e78183c109d6217c236c34b08d9218e10181e690bf127476f48399dee0f02406c38d10173f141b848099f860d523f5c5bb12691c3e02e80ba875b003c7d0434181421b3c36a85f1047215c42f7855f08561c3c0328341065e140c16983ac899f1b4436784ce8e1f1c3c3f4c0a10da61b3c2b6855f1da11f9e1c687e388e60d5a3f0c38d06a11c3e05082d31d8a1c3a3edc0a10da61b3c3298651050a1274341c59f0d0519561c687631de20d4231ec4ab06e9076e595838d164d02862d1863d0142023c0ed856d0abe168439686548c7b169419785a1067618f23c7c65d0c8d1e063c087bd0f1d1f3e0d481888f4b140c1e747a38da21b3c28086928e5b131439647a186ea191c3b487658f6a1f3a39bc7b50fc5076e2d181da8e03007c00641db8b4a076a267c5070d25076e2d0856d0abe12f40ed8b5f0e0202845908b3904360cfc197808f0482164c26784010e6e1b54369897b12fa0dd42dc8f3a8e4f254c2db89448e030cec197863d853a0776169826e83b7076c2b6855f097a0cec197829d067e0cbc050808f048207743d0857f0da618f4788876504361c9c3808b368ecb15b42b384950da60cfc19d8335065e2c7458f87a5155518f6050808f0caa15fc36a86d10c7a1772393c21b0ec918f62bf86d50da20cfc19a821307e2176a0edc0f503b618f437ec2d303cd18f619d832f0c7a076437e463d86760cbc14e856d0abe12f4050808f0daa1b3c2b885f508561f6c19f833b0382) (ReplayFast.packedGroup 6 0x165476946418b120d1c80744bd808202643cd8b6516e6171c3048595097a19f459b87151da61e7c3918f351de219043d18b4b0b121c147ca47a38daa1b441aa83d1147a19ee80985e08c8302645b289350daa1b44275864109da07645b685e10bba0f442c4846b0cf62d2a3cdc041068e1bde05082a28c831a1436886cf0c8119f658280f5166d19064d68677135501060208589068a403a01bc6090c1a00da25ec5c90afa1c5478486dd0c81010604c8341097a010430485950cfa2cbc5938b370b8e161c36986d11ffa18ba33ec5c9013224d410a879f0afa1c547788f090dba19045a28b651f821b5436885e11faa0f4433dc46f06a119062e48935042a1b5436881d303ae07ac34287050bc101061a08099126a08545b38b5f1672171c2cb84cf1dde19f40208f48899f028436a86cf099d12f61a0809901421b543678605097a2d9c5af8b390b8e165c77784cf880217ba25ec605126a085436986d10d9e165432e89cf13a219d433c87150dba075c1a0833f06760cd41978b2704a33d3c55840998da61b4436785710ada3c9c3ed8b1f06820e9c5ae80990ce229545a085c9167219744e7867513a1026679387db163e133c5ae86410cf60be42008afb0ada15c41d38935042a1b5436986cf097a1e8c5bb865d084227244e88a9f06e21d8c3b387950dee171404d809904a20c2429c84390d6e3ee42fd44bd8c822d7458f856d0ae23c9c1d387db0c1e159c2af8491097a253c3cd89be929f157c5ae856d163e12f479387db099e19042b883a70da611cc4e3467b8ada15c41d3860f0da6159c5b08b5f0f4619742488aff16b519065ae8935163e0d0458b84cf0fb6183c79386d50da61b3c2b685670abe28b433d87a3092212f45b78b5b16be11cc32e89e713de27842dd8641129e26640da8ebe96df0e342674b5d926a2c7c1a081f1162d2d060ed85c90cf52c5e05086d50d9e0cfc1978241084217ba57fc4731385271e5b7865d0f36271a52acb1f14aa2bee2ca85990b2e2d7c0f88b1694b3165c4964a558fb618147938b1f126a085436a86d114aa162c2ed85dd07a207ac7d84a558fb618142678f27163e24d410a86d50da229542f083d107e22bec3cf8ef106aa296457f81ef1f612bee0ed8fba94ab1f6c30286711e4e2c7c1a0860f126a0cfc19a82131f6e100452a892d03b63f6a52ac1eb12e308544b846c5871a1b12267cf27163e0d043ed8935042a1b54368833f066a2d04593859716ba29542f081eb042601641e68afb099e2d54302897095f70d0459385c90a0e2d5252acb5d1e4e2bec58f8341164e1f6c49a821507a20fc452a81ef201a133c5aa500d86822c9c5a085970c0a17247d846438cba190a5aec34901423c0258fc0a10daa1b3c20c85ee8fb70be420c82f908023c9c806901116960d045ae8b37071a165c2e48935042a1b14304809f16e61f6c58f50159db20dc2809c1eb02d51b6e36d81d6813f028436986cf0c12027c5b9500da01a40462c38349201f02842c2500d899e2dd2805c3d106a9402649a86d50da21b3c2f081d90d291e3e301878ea00f181c2398462a00b007c1c250038406015c0f2500196ea180c3038b7706b62dc24b7c96f03a93fd60b587211fea1c727ffc1d31f7b07ac7de4ff18ae215b47f8824e9ffb11bc7fdc75706ad3fde7fb86489d9b3b342e24af396e203945794eef8afa3c2438a86dd0daa1b444c483c107a21a1477785e09ff319147fbc7650ea13fd67848ed507821a140ea4ff380c21ae2562cac116da11d45624ac188e611f45604ff180220ec27f4c5951e393f9e499816a9fc71d543d385c49fbf3d141de4fdb967a2cdc30286c49fa30dc4377876c9f9b00840ab4fc183d6074a7dfc01904ce06027dec3d10bc13ee63dd87f28e0f06d47da468196b20e345a2467b8e0e2d82020c67b0d020102127c6d50da215c42b3833f066a093a57fc33f06760cd41978af9071a2bfa52cc33f06760cd41978a59071a3e027dbc05907e20f2a7dac01d03313ec61a08ed30afa3b543af81d3164e076c1aa486d83de21b2793c5891e4d20261c688089f5b3f0c1b8480990120dc2780c58b0b0929a62cb86c4947b059c0cf8f01035e2c7c51e82f9014200940cc821514d210645b24a6988021b5436883d10bc207ac3678fad14d2248c0078b370b96074c39a8f09078213ac3498b7509da3cbc5b64fad87a20f645a585891f293eae158866c81b3001c00180db01b209840264fa180320d927c8c02503393e1e26e84d506fd3e160708d92950b2a0c54285748b8319742e04f7d8166096406f4f7b85761b927bac4a306e93dce6c980e11a713dbe2c0800c95c311bc570449f88d611b426a849b0ab21312144c49f05113bb610d8eec9e9b12747a0c46f08d1119e23784669e7714142364f39984a038461c4f2f86963e82796c34b1f313c86179825506853c7e2d183829e3b19742e24f1789d624ba315c62b0d2d188e23986228c3f197430f4eed9da61d5476a8ec703a607ac776817c9e2307ac4b84f0788e63502781c27d13493bf6769857d1e6a3b643ef4efb8eca1ca2779c5f90b853bbe0f581d49dcf16942c24ee589460dca771c3450b091d363a686b69dc33cd41df4edf8566071a76ec28104d53b4600a8ee49d9b0e2424e838493fb27f43bc4ecb893a19224f5c28f13d53b16012802319a5)) (q (ReplayFast.packedGroup 6 0x1b5436885710ace029c09183ff0b121772091c099013e00dc49a83fb00aa1a045a283471f360e5c4eb8a34814f07ac04c809f165e25c449a409f814e00dc49a81231f36027c1a38251049e0eb434142518c82029a091c0a7068e02847b5825101ea0cfc19d80a7068e00dc04c85710ace0cd419783ff00ae048c57c8397097a2882091c25107a2048a128c03701ea0cfc19d89230382076c1c4847b099e24d436a86d30da2178480481d9126e1dac33c85bb0b6e24ea091c1230b5e133c17c84011312171c33987050c7609445aa4705824609445ba46739246133c17c8401126a0854392876f077613ac457874b164518ee01b80f5067e0cec49181c103b60cd41978f1b1de20d6423e861b02da069455545af806e03d419f833b124607040ed838908f619cc05344cf813e029c01b86d50da616bc2d885ad0b6a0d6c4ac863b01ea133a31dc9351d7e3f6204fc09f014e0be420087db126a08543a381cb0e0a172c01b80a10daa1b4c36886cf0b2a16c42d685b500562564501818d0c76194c5bb47478b961b443678746813f029c0e587050b9624d417c8401068e085405086d10d9e16142c3809f0e8e400204fc605013d19ce33989a120011d2e0d281868e8f1a4c34a84eb05763d22341cb27072e28a20edc3890da61b443a385bb0b6e257a053c0370682029c2c58589145a093c00782f9006e0e2404c89350ae2157c19f833b085602940ed80ad0382012a053c0a703b60be20fac1b502f9076e04c85710abe3fb421540a7868200dc49a82150daa1b4419f8335065e090417c8f95015a177420080a707a207ac1bc81db068a0fec1098019001907c613a816c83bf07bc7cb41779de21cba091c0990daa1b442b885670b0e05dc2ed820307fd00de04c893501421b4c367803703e20d0407a835b03ea22bc0ef86531d7e048c57945b981ea0cfc19d89230381077e0f8803706820d6c07a893501421b5436986d10d9e15b42b381d902ee17742c4865309223afc0ef85b9158a2d2c5608b4908ee2ad22dcc6d50da6270c4a185b9138107d61a0835b0ace157c4d0850883e300dc37b8099126a085405086d30d9e15b42b381f505761e6c34181f1099e1c14329834b05f20a142c284010b12126c23584eb0fd22d643a58b1a8fd3171c7a4892d14b23f6a3cdcf3f099d10de0c6865283eb00dc0fa81f10e0907d617c803703ea1a0c3cd8099126a15c42af833f067610ac11e80a7038210dc12783451f9d1a0e49a821501421b4c36781f116461c14328865305f22d8424e828508021a0a3cdc1f50dee026405085670abe0cec19a81230a120d2c780835c8def1bdc267c1f10e0a1fa201bc6d10d9e1dcc3cd8037126a085436a86d116ee165417c8401099e2dd42c381770bb607ac1e88937167a0de62e58378926f07ac49a821501ea248c5858b23034a05ac7a88186899f0be420084cf006e2ddc30585950f3624d410a865d0fb62cf407a892316162c8c0d285c5030e231e7a187b28fb724d410a86d50da2172c38a89890dba3ffa267c0370eee2dc426786f716e9133e01b877716ee16543cd8935042a1b5436886030fb62cf42e58ed31daa074c0f585e107a2133c4c447db8c1e03d446347d585a6218a37bc34b0ded1ee61a582a28f37026401b877716d51a16142827104d5094604c85710ace40241ff804185b2218a01bc251008217242c48685069a00dc49a82150daa1b4478885dc8d0b026449a821501421b5436886cf0b2a17bc7ca8b670bba10041e881eb06f327f41de404184a21a14020412386f2048a342c56d0ae20e9c1a381cb126a3e6c342800d00aa093a382c93501421b54367833f065e090421385ee8d0b02647cf8ff084a30104128834101ea077c19d8335048e0d76141826c8247048c34287d483bf0d041a38099126a1b5436885710ada159c0ef81d90bc217741ae83b107fe12f600f89d686f31b5436986d106f21a1433b89b5137216e449e43798da21ee41bc85b912aa19e449b43798da61b444ff8679136100de302803684a316bc0208b3904a22cdc30485871f2a0f4436780a10daa17bc2008099165e171c4c442518c12026459785c7126a028436a86cf0ae2157c32e82510bde10041bc823d08560ddc04c8b2f0b8e3b4c3a88f350f560f04275867709da18742338b3486f3100419f832f0482109c2be90151259094632e893501421b54367833f065e1d442be87550eca3b643d386450b8a0a140cf85ef08020944120842706e224b2128c6cf01421b542f78099126a15c42af823d03360de421540418e0a12f43028099126a1b5436986d10d9e01042d78251168a2d9c597865d139e274433c8675135215f40ec875f20161782128c0410b5e1c1425e86050b8e09445938b4d01ea19743aa87a70b8a248c7828b1284a301042d78705097a0cfc19d8335065e1e6c59c865d04a11e6e2e384bd0c0a1b4c36886cf0f3619744e789d10cf20b4c4d4479b8daa1b442be875f06aa0f441ec85e1040629b22d7c5950b322ce44918b2080831c1425e8605008224d405086d50da2072c2e48f9b070610043cd8eef0b2a2d341278437160e16bc7fa81eb0bc21e8e1e8896a8b5f1b5436985b30b5e272221bc6d50da2162c7e9424f81321b5436885710ace0ffc21b824e8f371c1425e8099168a2d9c32e8f4f15791c1632080408cfb) (ReplayFast.packedGroup 6 0x28ac094812b02c6226c4448b13156615bc2b081650ad22afc24988b90a1e11cc09c84350fda1a842848b3708e202440498aaf115a22dc0ec83c301111a86338868f117e0ba435044719456058c0b0888916262c2c2b78569092622e428781391ebe2afc55984710006057c09482bb025613ac44d8a0b001e28640aa8507159617243068b370122030436d85390e9d2cde0af8003145600040b28a71084202ca515cb0b145600540078339067a03845668a1d0392058c0d788a8966b15bc2b085a90b561312597c0e115b928ae585800f16262cbc515810d15b92cbe073800300022c2c00a800f165e00a40af8161119e03dc50e4b2f965e0ce40b0833d1642236c0df8b35031a09ac13880e90c792cd60b0815f119e059405888e3012228540868a74965f287c0868acc81e73bc478d835701e605b2593c16502c6067c014804f141d2c8e0708a44964303c4077863c963f1bac07c80308e7715bc2b4873a963705840954b1781222902589c017161729140708a48945f0e5c1c68a2e96130b0c34a40a588820292583c2b30556066a582c3970cba0d5c54f85c495ff0054107818081730e3c2af40b7816e001c05c4afb85820d0a57cc12915e7147409a404d808e01342258480958b0bac13744c78556162c0bf44c3898e156c2614ac1855a095c0c681c6957b15340a94ab58c063fda37fc3eb0dfd29b626e84d5070926ce47b838714da135c4d9420b841a081c1a14205840a082c1a147858f0a0d5a09fc2f7027d2a7e3af87b094ef017c20d83ca94db16ac01288f7070e135c1d8497f804216944bf4a698b521612531c4210795296600a83f1041e021a0fdc1e50006001c0cc857f02f903d60fd80f48e170ac41a140f583ca079c38580f4814b096405280da8d2314fc34886c294ab0c4c18581da945b0c5c361495b803216444ad83cd1f42137429e8517087a15d2124c53b049127f61ec835481eb00540fd80f513fa28b40c04a43842a0792516c2eb145928f62d185f293a70f644e98358946b07d40f2830d145b095c1a14a298a4e04d2510c5230269280e0c082b302f9280600881bd02fd27fe1cb835493fb07ec00a80f5056606024fbc46d08d6135426248f7804a23da4f7c0bf005d27b600881b513c527a601085a5047a06724f3c9d1005d279628f857493c705f4179817e93c300941c349d789b219ba4e8c6ef0ec1273e1c78354939316ac7c849c7821a00c24d6c9090b8908c629e854308d9044602e8231004216944d681109387140423649c183d20bb40f249bf8446098c12f8199000e07924dcc23303c926d63b287ae8493135c12449ab8b5600944d549b185620a8c33742c7858e079a4d7c51907fd26ae0cc89ab03d126b60cc89ab83ca0c2c4d4c2ad12d526860f4896b03c9266618a86f58a8e054a04dc6f5013525c618781528e7f3b6449a47398e7e1ce24b5c25b05da0d0a4afc47d06ad256622483ae9277008449d4955959a28744a1c16502c600740088942929f057c0b082d30251250e0da8046927b05940af893b846202c249bca430e4924d62cd8372925b006417b85d1027e256a494c5dd0bbe0bdc29286b09247165c1c685c306e2242676c87b091ef16ac1c148d989aa231e2a18574915f168435d8650914f14041e647ff9d8e3b6c1b9863f031119ae326866a8fd7136433647e985e60bb413647c58a8a1f123edc05b01691f1618b864f0d850c861f483ca863f06a42e288c7031104de190831f026e27dc087479b914e24a407888d88eef1404235476b8466400a3a3c3fb14c51c2e02b81e5061a079a382c52308d51bf628c851f08d51bde045808504ba03721f7c05907de0f2a015c02b1e411b560158a008da700ac58446d1805629da164c02b059109260158248818700ac061411d80560472367c02b12111b2601586c88d6f00ac7c44575805615d21a1c02b06851a0e391816c8d030f4433bc401079519ce36c816e8c831d7c3e2463d8ffe0d5a31dc40106e116ee282812a8b7323fc42985b7812602441bc45b5819601222d8c2d903cd16be2ca87a70f9617144d786468b5b06a40c34571803205f22b6c4011e1d159e0078f2e8abf12ac14783668a5b167c0c344cf8b3618f2248c6090af911ee0308130886f1664769435b8b323ca21a0c0610df90cfe02b80868677003c47b43358f3e3c6c0b6432f8ebe0d5a184c59706e10be61c68a6884a3006c796424f80c6140c1e641f580ca079a0edc06503d1055e02c83eb0795048e012838481eb07ec38540a786121ada050c01b02ad027e1a58584813300440fa40378f2e1e7a015c6d50da224d404c80370712027c050877716d600ac2ee81d90b7211ec0ed876b0cf21faa015c09f01321ddc5b580370da61b44367856d0ace16242c38b4516ca029c5b1849108e603d401585b713da19dc4f7402b8daa1b44015867713d103d604f80990b122d142c38b65014e2d8c23985670ada12443bb855f0a1200dc36a86d313ca16dc4f140a781420d0404c809f0b1203d42c3835b0a59028604c809f0da21b3c0508b6b0d2a027c04c80a105ae2daa050c099013e00dc49a80a10daa1b4c3678123014e16542d885ad0b6a16645b38959086e2c6a091c099013e18243028b670dee2d92053c099013e2cbc2e48935042a1b543688ed31daa029c7e085e0814f026404f8b2f0b92)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc7a88f570b3e3d7c7bbc1a516562d527b6c59f1ddd3d7e0728cb09eaf333466885cb1e093d4665d8cc3197a3d3e2cf85cb1ddd3d2666a8ce319fe167c2e5838d02b215f43af845788ae0d5a79fc5c70b96339a793cf431e47400c790c2150e953c466688cd90b8e3c162cb8eef871a3fea3c3c4731976330c665859f09da171c3a8857d0f0e1d7c784900706ae0db41e04ee9834a0e3431e43ef87960fbc1f38574858f3edc2008f2283ff07fc1634ee5880208542fb4b7196ea09ac5b88ebf9966038464f4b7788323eda5bac0e301ca32425b9c47308ea32825b8c0590a061e44417846d083a266425986d496df03946544a9d953a1ed25b6c29504d52d760728cb88f6b09b413582cb057e0a541a141f983f2089c0f247538b963bb2121c59b16b907ce12181f282b7056c3a9415d82ba1ed20acc59702b12bee1858afa96d7008c4fb46d580aa1b52238c01708e11b9e2c786e6863f166418f4a3580ca28d23ffc59b0ffd26ae4d589c892b7256c1e546238c0e188a30fc6030c3d17062ca85c0934f180c4d346438b2a190a062c25301892d162cd8b44898f0ab4263461b87d2186a2dac00f0b691d2e2cc874a8f1f16543c742358b363b920e2c58f0469070e0e283370385296602c8a5896cf0abc08c4111822227a249ec05d127924ee02e893a88f70b4c23d4b658b960ef23d4c0610f512d8e2cf83728f230d2c3c84b3d8b162cf2314c4df0c510b8602f82e093c316ac4f04aff8b162bfa388c31d0e212af618e8abc824716ac091494f80c2253a335c4d90cd51d1e2c4874696c301842d8469186221a4203ec52300f92d7e1a4858496bb0e345adc7ff0b892d661cb835696ab0e34485872b1d8e3b643af875506e20edc1a84b4d82fa000c0f340db8882036a5a5c3471eed2d26583826a93af163424a46638a1a0f7a062c439018a198c4eb4b4589560dca5a0c51b0d611ce612a824083e7087c39c81f2967b0054107817c87c715fc1f18365087a0f2a59cc43913ad2cde0fe81e2964f01641e648df82ca058442d806b11bd2c8635d86989627057c0b0812c916f017445b4a858d8628ae2d082a2941712ec23649df88423d8a028c33d065a01424ebc2530bf51ed612984390f691d4e269875293530d24773492d80b20fc41e64915891611aa3c6c4ed1e311b8e202821b06f114e676786a2814f14e405344ad8f261e3425643258dc60c92489c29b1f5d24461158342921f1aec32989d71ec1242e2cf81888d53146435448ed858209b2471c3b10892110c2f048d983de05aa467c583026505661c689de80e305640ae8070917f0ad42708f688c530adc314866e84bb097406f48bb891a123c2ba48b987d20f3245bc23903d122c67d182491e3d22b62cd837491370e1421e8386911315ec33948718902110422685f490df0bec12a8212905f0f3421d8f6290371a9c34b47ed84fa09b23c2c397035e260c2e1873d8f4e1c6a39dc20f0b162bfc1fd85df125a178a38bc34b1e011c4e1ce90048e2315343614235850218da112c235044a0d0a1fcc01707f11c3613682ab04dd1b9e185818113523f9236dc43b0dfa11b446c846a8d6b15dc1aa83b706e11a961a286e68d430b3c14c826e8c4b003c774461b864214f41e64555804602ca2a9c16502c20054042454f87122c9a287c6bb1f4d142e1408fe489a30ce40b2833d02c60e241c6839714ae283c47b801f009e012400881c088e315a42b985610ade2a14033800f076228541cb8044886b05940b1800f0182012220dc4730f0a401a191c16502be3d5a170c16502be008c20d80b28183007c2b781650ae6058c1d380c1009d0a867a8816a83b3068c7ee414d871e01120a5c0091ec904ee594838f144d04e649785cb1ed904de09d814b0e2e1c32060c339067a072400e81c0808b05940af816102c6000c5898b0b002a003c022882f10360304078886f026e1cec095413782ca057c420816310360584417887101fe2b3450e8add035e2c82060caa1008a05940af884102c603dc40d40459616003c00a8b130002000c19c8333067a0cb45158a1914162acc553814d005204e402285530a16143c31e843105420b8412680c101ee04dc39e40c182be243c485873b121a03ec5504045800600045858015001e28ac0a68139143200a41998339067a0cb45538b1302be05840ec8045018204aa022c15f156615bc2b484d109a618f4218890b12220b84022849b0c4a10d430789130fda1a920ecca2b0646053209cca1900520ce40af8161067a233c46d81bf0272063447680fd154104e60b0815f119e059405881d911c50306585800f145628640a680290672005419e8001000605940af832311f206fc238818d016229c40608aa11416057c0aa80e501f62afc48681390a0a0a6c7af8acb0f8a2b1c3a786b5122911c60af890501f22a82191c0f7154107660488a70829b058c0b0888914562c4c001815f02560764287814c83b3058c0af889b11721cec45d8105154105360af816100062c2c09581d90a0a005419c83330ad2058c0a6860f05061ac4458861b117d0536515816302c2222409c87130dc61c443c5870d0e2e0764228815f1136000c23f854f0aaa11c40a68323018911c60af81610256141456585031576171c09482bb09d6058c44d809101263d244a78aae83b3000c0b0815f1616) (ReplayFast.packedGroup 6 0x3e265478f889df72dd42ca8efa9f1301644584f778b961dac6714f519962172c65547878bd217822d9c16d0b661882089c0a70f0e2dd467a811319fa3d3e1c683570ebe15f47a4c5cb0ed63382089c11319e92a060728cb1071a0d5c3af8a810af93c7678d8ef10f2e05b41ab85bd0c411e1e053878719ea166c77dcb551a0d1e1e3c380a69dcb1aec3294787940e166c5aa878696e708cc0cc4b718b2e326a5b7c59719ed22c620c8f6311620f2a5aac29b04d52ad61cf8382953b331c2398cc49427340447a8cb0933f0e3c1ab495784ea1d442be87150f561d7c391862106ae16f40f843df940e33d20ffca131989073e5b78cd28343145c28f83cc814f073c1ef81a1014e17ec12181ff07be029c0e785fb04861264237847d192211a424e867a84e70a3c2ce82728cf7069447a40a78342029c1ef81cf133e2a744ab867b03ff33fc65a859d051e07fc38a85c70b9634344538ce28cf7073c1ef81a1014e267c54e89570cf632c47a485c70b9632e44538caa8cf7167414781ff0ec21ecc3e3835907a2069432e81890b82187439285f90d363c6c33d495799a233542ca89570b8e172c66c88a71999255e32e87510afa1d943af870b093a255c1354a9d9a16340466b8599034a2a742e385cb1a1e229c6724a9d8e2a1c8c0f88ca29503171c2e58cab008232e2521c5cb078127c6687804119c9267e6678cf319f232bc2ce828f04e6171c2e58cfb114e337247ac59d051e062477d878e8cc312c423444998cc21264682466188e611f464f41a1814e0682139c71503ff3d0c47a41a183422ddc54380590a0607fc1e6421f8a0611aa0d0c1a116ee33d20d0c0e516ee32ba053c3df039e0684237824316e6087c2fd80a71a0a33fc7c881f38b96338c8018215034a0e3413940a788de198423e81f3014e32423f9cc9d0b96325a053cc9d0b8e172c0538743871a2d8a0f9c47d03e6324210fcb7308de087c6828a81034a0e345958366843f2dcc2fd846f0cc2087a381c6ef0f65087e2fd859f1f6e10041ba87630f2a087a1f3c059081a0f9c1e540a78ed21db43b28f43014d198624e84ab08d232ca2fdcd0b08fa328a121ccd508fa32520d0c5fb0cc206840d2838d06ae1d643d382428cc3167c089465f871a0c1e1ab8fc30469087e2cf81a5071a3c720d0c59f1eee3402089cfb70217100440640a78b3e15fc14789f10c8e19240c48215060e197c33086b30346068410f85f70e861d042008fef0fe6133c08980a70ed21c0c08548a785aa09b23eac1eb14851e1e0728cb68bf7335c66a859b071a19741ab87590f9609ac1428647095632a21efc1cf1976332466383df06a23304663865d16ee330c2fd85c70b96332c3bdc041197917ee2ce87510afa1d943af8f4f093a191c1478ca687bf069c1a8c47d1925069e664865d071a32ec2ce81a719860b1c6628357199215fc3ac875f1db61e9c2be893506e216fc2e5849d080217e465e85ef10c61a4423642c79ea201043c341a7871a0ecc16387631de21e543cb83510b8a16fc30e81a7086617ec288877b07bd1ed629d84c48db7140445381ff8db63d8a0f9c28f0b3a15fc2be8715156a3b647a186b306ea3b944f841cf96e207cc0ff8f97039e11bc3ea8b55153a3e9c0d285991f2a3e24237857f0f6a172c38a87550e461e9c0b686190b8a0e241a7899f06fd2a7602b81f910c6400c10a8a9c9f1311a46824b5588de2d520e7cf970b0215fc7c48f9f1f4e073c7ca8f490b8e172c6738ce11ec222bc4d8c9b109be11a27cac599034a12ec7ca8ce09f63145c2ba41cf99be33f40d2859909763ec43ac87610ebe3b1c391857d0e96073c0b54fb18afe0d5c5ac8389200a2e627d3ccf319ba172c7a4c1a50b323d227cfc8632006080c10a8f9f042a015c0fc8a9d834a166479482d50b8e2a727d0c71b1d8e1d2a7cfccf319fa12ec19f87bf0e953e267cb834d0afe33446678cd309761c2c3ad8f351f1233342e5846908da13ac28b83c108023e1c24d4f978fe22dbc7af80e5034a16646558f958b963d261358715050a3d0c0c44b9399e633dc66e85cb034a166438a872303e2326a19fc05703f215fc1ac835707a20e241c2837f0002007c20880dd067d1c2e2bf8b5906ae3d245c941ff9976330c66085991426331425d8f4103fe32f42e5857d0ebe3d3a0ffc4bb0b3229e402b81f9200608dc0ff8f4f19961d7c2e3857c83ff015c7b081ff0e1622ba7a7c57f16b20d5c5c88f49871240123dac7b519c12d5666787b519a51f562378cf30f6a33f224cc0e51969125e24c8563092d1ed625d846883e72dc43ea81f319aa33fc6638d050b3e06941c68273042a400c67185cb08633e5477742738b3e3ca4296872b1db21d7c35a41f396e21f547cb87b51e9207cc237847d193a09cc2e385cb19ce2a8c67042738b3e09ca181c16d0c321712139c7151e8609ac14288f483e7167c7a78eef0b9606941c68f9f1dd22d542188273060607ca7a7c59f19be06941c68f9f08620d5c0e787569e93330c6628cbd0b96056424e8f411e9d1ed63ea8f9700ae07e480182150f6a3d247cfc38d0e961efc1ab47b594f21ed27cdc59f0eb21d7c76d8ec70afa2d8c49f85c7093a0a147b08cca9f2f33446698f89199a3d5c2e58f9588de3e46234849d02b13e2653d805703f21ed27a4c47d14e21ed23eac7d51e92)) (q (ReplayFast.packedGroup 6 0xcc417b8211096e01541a843b987fa15d21a8c025093e15fc25e88e3039223dc0cc85e9082217841fe8fc0867f0154012857f160e0d3425e8283064e0bd4175826f053626cc2118b7084870e2420088f6839f0e2424e81228083042c0538271039e2ddc020846f08d2127425d835103e6090c0d2816d0e363c6c763879f067e171c2e589f11e463d4447a8ce2867f284c67f41f38b32165466b4041814e042c0e78b7704e207cc1dc8041067e003c00f8f2e867f069431e816d19b21c8438f8f1b0ebe1eac3cf85cb072e2e745ca89a704060cfc25d8b9e80830ee41388cd516ee01021dcc2710b3233542ca8cd709761c2c3b0875d0e461eac2d941f3814e073c08582710afe32ec6638a791dde2ddc6618f4f1722007c25e849f00ae244465e85cb0f3e1e5c4d38cc909761944234846d070e226c28b8f92839f029c085827116ee073c1dc8a9d03e6334c0d2816d0e363c6c37587a70f3e172c66680571f763382666c4bd1dca0e5c79f43b9814e042c0e78b7704e23d5c666805504e212f40d2863d13b205b43908f1b0ebe1e243cf8cd90b960ee41cb8b9b172a118c101849d067d33661cb8b98999b3354020ccd11e3a1e7c2e385cb19b201046664f578216073c65d8f4f1722015425e4f4f83520e5c5ac87590dd61e9c79fc02f1e2303142e141cf8b32073a777c59919753b965cd8473173912f62c084bc99a733fc2398cfc972719043104b6f859609bc18981e883e733542398cd28217029c0f9810a92230adc337424f8bc20eac04341f383e6093c2378469093a09c41a88b8d16de244402a8b9292230074488838f06e61d8c78d8ccf835e05b25c9c24f03e611bc235857f08d214ec5838283064e0bd41758b7182a604a25b7cb6f08fa2dc2127c24f0ed5281e1cb8a068ed7326c0708cae8c031d5c5ac424f8ed6093c2cb86011ddd2a0679f8d030b92337a503c1af0c7922060b081650105093e12781f2901b0a6c32b477b9972038465245ed8526065a1f7c46b08da0f9e26a849a83e712640f943df835e05b401886ed0e4107ce1ef81f307ce33f42cb8f4e87cf165c54042c78536065a0f9c3df1f6e10042cb880c834f08cc0cb410b814e09c40f9810b034e0b1c6608ccf19e63e9c0d2816d0e363c6c763879f0b963c8c66e42c787ce069c2378469093a09c416381a5071a05b443f8b62858f11bc234849d19860b1c0ac85cb0ef50b1e66182c719950f9e0d3846f08d212745518cd119b20b1e2e38158834f11bc234846b0a7609c4277850106a2069c6678cfb058e06940b6871b1e363b1c3cf874b0b9208548018cdc858f2a1c2ce83e719f1069e2378469093a0d441388fb71f4e10045c9847d192a0dd43b18f1b1e49042e05381f304e2042c6608ccf19ee069c6798fa7034a18f44ec816d072e0f4438f8f1b172e1eac3cf800f134e18842e385cb19f2196c67d8cdd140e015c101886303f20aac35b808a834f2a1c667827100b21b6c67d8fa7034a05b438f8f1b0f561e7c4d386210b9233e432d8cdd04060b1a085c0a704e2042c7888cbb198e330c2cf81a7071a3bbc2e58cbd200608547cd835682173edc7d3810a858f01642bf81e503ea099c32b86530a8a12cc2f683ee83e7029c13882c7153a3e247d3888108023edc0f9847319a633f40d2838d02da1c6c3908f1b1db61d7c35a879e83e7335467f81f3034a0cd2440cb9308e622046694b9399aa22060d2838d110205b2113c2270685281e2bf8ee4858f029c1388a07058e33046678b93034a400c0b682151f410b1e50382c704e23c467748f5700823c42163ccc7058e3312503c2711f6e10047bb8a0719a63ba467a4a079f4e20345034fa78b2e16646674f779f6e100465d8cc10b3e20322fdc313005516be5ba8ebe8227038465940a7814e044c2d78f7681ab0fdc06a80868b5f009423784991f4e159c234876b1222127425d85fb0b5e32d665087f381c232d22d7c57f08fa1fcc2ca865d072e16bc3aa4fa7804a01647e74f7788de12645c68469093a3f4c7bb846f093211a47e9849d08fa1dac7d34fd38932093e1f8824e9f7711cc6714f8999ee11cc67a4b8d99ee11f464d4911971a11f45ce435186a2331a238c30b08e1127e2bf8fba88e30c344e44113814e127c089826b04da015423846018fe603847a84471804a11c42b1856b0ab63f02238c293052e1604012800d08e207fc007834d1f22180437e8f890bc2244435587c49f130eac2ff86b7011124462bf89110be118061a68f910b0200342388f8915f608243008f91096e3f0424d83f708d61784463c68f118d3f3e7db892d0816105c2778fc18b0215fc00684710aea3eee2588a6d08d1231e17886b0905f3d8c41788c69f7315642ad849a9f3f15942b5849a8f6b15fc2f785cd0d251a462bf85ff045617ca2b3c01d0acd127e0538113069a09b4135829316aa127c34887b51f3e3e423dacb5504d60a4c1a6849f04da1a443da8f9f8ad615bc28182311f3e2bea7bbccff1eee05627d3cc9b0fe605627cfc57f0bfe17ba7cbc31902a51ed65aa87b5093d3e5620885fd147924462f082f112213e46234846d0a2e126a7c4c4b7096215d47a4ca751df7038453843e789660f9c2ba49c184662702118c2310855255e36185ee83ff084410483428227029c0ff811316ea3bec6828025193e255c7c48f4919f9) (ReplayFast.packedGroup 6 0x76457a8af7143e2bf42e5859f071e3f7a0ecc40107a20cb409d86e505763d94826413b86720ccc19e832d144e2c3409d81d881830d340f580c096030d340f58b0116ee03060608adb82ca058c56d4b77960242145bb8f71868e3dc25bbca3316ae0e3c5bb508594662c0458c839703b12c965928139168519065ac8641134d420e12d81c68c67006c319508184f209aa83fc543098141f62d48656a0f70a042c786349f8f0e347e3452987b23bd2187c30f0a5141e6166805b209141de8278118814b02940274ac585362b145aa42c78b520b1a83ac46d08d613542a184c4a0e714ec235419b8336095c0ce5071803a0094173506f836e08a47da506d804a08ac0cc8263147941ae2f884230d8541a615a826aa09f136c27084689d833b04827906789b22442832c26101bd148626a85210ae9418e186826ea0c30bdc358452588760ffc29285dc9f970d247e5440986da102282fc3150539206640b8815039a206282ec57f0bb52ab622385e0924716440be474584b217d2373c2810dcd10ce096829f85ea288213bcaad01c22b5a0a2c1a50b320e34404892306e2202c21987630eda3c6c3ca8f4302da17140c4818705be0a7c30c80ed04ee05143a2505b88b61d520a2c7bb02891ae60d483910abd17ee2ff89288b630aac2d885fb0d71080602b82008d6f09ac13682ad0d6d41660708dcaa0af03846b8422f88fa271a113c237044d07a603282cb045e07a282ac297032920be0d0882ea0a709e45b650518502163c0bd504f853616a432c504d84de1f341364f079e0e38bc71884771a713c1e8268f071a7d413623e84751c89412e26184c109ae0e0a824c1290a530c5413741fb836207ea111c5290d610786169806103c107ee0fb822303f5411e000828104d61b9e373826ca08b1ba40d180f381e600c2821c4690002163412442fb8bbe176c17d85210d6120be26a882e9eff145c26a853b0ae909261248f7ea0830f641df50338b2e0dca124c369049211aa4f2cf7f06ca13544f24fed88e63fb27ecc599206501060338040960b165458243cd80c60f3266ac5a319a920262cb88088b67165c2d9415d8d9a0572383c01d0e0d03d602b80f481ab003c06a46438c06190a3e7c5990f9d3eee2d38fba8423169410841f980ae07e22dac01b0b691f6600987d89dcb018c7ec493d80c63b92088c111004224f2025c00f0196006c0254eff868e3bfa81fc2330b4a06627cac0250b563e5281ec587169540ee3538692a0731efc5ac503788323c7a81ac397035e27ba819c1a51fcd40c62c38de29f4710647d1502f88020f22816ce0f0b9637c27f0c3491fc140ae35385e29f8b1f54340ced90ebe1a023c5c38d1f8a1e2a814c38d034a0d9a813c4d50cad40961c6832f0fab1c8439587d4a047408c74e85cb1cc9408e2e485c71cb940867a187d49f831a9c2ed42c5894e23d2100c201058a079a06ec26101b93e56213891f047a3f041c184d71f2a0ec280fc28115fd407622583b0a037172c2e38daca03311f44d350098c6e18c40d09008a02f080c1f885dea0271a9c31b44f59c1a171c70c44178816399c2e38e72881717242e58eae879b102c20b857507da13d41e6501187b207bc09c4cd984e2336431a500f841e0cea806cd450b8e34f2805c5c91b95402626f8492a00b3eac31a4ff79fee18343058e78a0033ffc3058dd693a30e2478f498d8cb62632383c9430e0d26ae11989aa938f0e5c0d48b5913a2271a4f6ceaf0c123ab2383c9ed0e0e06d404c819b02fe09541898b0706851fae31b862f056e1faa7ffcdcf0c1237427fece170c1238627fbce710c1239ca7fac65b08de18d27f8c9110cad23261c488c887ef01ac47543b987ee0ee27f7c587190d3fb623e8d4c9fcb0e5c4e34fdd8b0e3592212c425082615d27edc721128b1d7c784894506a90e561ca847906ad3f6628383cc9fab1aec3da86930846104435585748fab06943ea4e3f8b0e38fa7e9c2751e393f462cc8cd09f9f032c0424cd5884e08f44bf8fc119aa1f6a7e0c427047a25fc3ed804307053eee25a83a107093eb618982409f433d8c7d083ca8e1f04943874fa1878623dc12489e09f370e4408681a9006120e620288390f791df62c4858b1bf1155e3be85569f27162c2c38e0e8f17165c1c6835088ff1e2c23f4eef8b2e3bba31dc63b1e290ff62cb83fc9f13161c2c48dfc9eef161c2c58e149eaf11f478e4f51834a2362150c1a505421d2a777ceef0f3d3c8e23a8f229e9f11d42398c2c9e7f162461c4f2388e6353a671c59719c53bbe77886169dcb141c7b149cf871e273a33bc3d10cee0dc2671c38d0eda1d84340c3710d02185a4d9c4011365336632d85c48fab05ac3ea874a99ab098465d40838196020a669c27102d933360d2890a939f3eb44e74cbd833e011a65dc199033a0ab40e44b9f834a07c2181c1af06052e761c7837096ef06bc7ee4adb80922b6c0234b718e4607c24dbc597136d1c7e2cb83911fa21c7a54ec18d0217042c0234a13871e202a4f8c1af021a0e5c5ac89d1006126ce10a8f148e3f0e440d789c68e1712941ba46518802202a2d9c5950b3238246ee84bd853627a21fec475071a0d5c7e18351894a0dca19fc29303390846119819c8217045c08c84e50095029e2ac8563097d0106053810b008200942bf8b07067e127c1a682831f22))) (q (q (ReplayFast.packedGroup 6 0x10ac196873900ea07ac0af81610b9604dc543851507a2154c520858b07b22a0c1a2801906ca0e240a5852f93b607520a5c7311db6003453a8b4502962a6228ac2e903d6056c2758139078b0aec16ec15f02c204a209bc1eb02ca057c0b18137080a2c5410d82dd107a205c07b8ade85bb172c4dd87351e12086c202815f02c2024c46682dd077e0f44035855314ad0b76275815a826f172c0f5815f02c204dc1e2821d02c6057c3d281eb07a2154c0358a4f14ae26ec10d87311db63b1c184854f0a5908760af816111ce024446941378b9607ac0b2815f02c2058c4328845103e20cc10d821d162a14541e885130aa6293c2c583d90b2e2c4400c836507120dc43b38ed51e6a07541e080e701ee0b7429781368a2b057c0b083c485d31e442b0857308560cb439c8075165a2ca453f82e9165210140b28163103e057c42280f715b10ba628a84050ac2057c0b0832d0122234c1078a5100d6245c2ec85d5123a17d42f982e912351456202820f02ca21940b088e70ac20cb4528806b12e617642ea89790bea17cc4ba82e985d214542d08b390d861edc33885388f2301d43c2c3470e5b168c7804727868e169c780471d81c22aba2ebc0e1157515560b2815f084e15522a8cf0100e903062b0856905ae142203ac333067a084c03a8045068a16243a385850182168c2b78573075d03060b28161002e02141a285890b0a001c19c833d02c6011c2d281c0808b0f1c03a833d0666084c03381eb0ade0ce40b281610ae6058c2a88045010a001c00580530b0a03040248047074e16ac0e040c180a2164c2b78561067205942b9833d03920ec42d18a2f0856030453c8a150f0a06bc062884a82771c8438e8f091daa04ec1e04045867a0ccc109800f078e019c2b78573076201142dec3971432038450e4551878e01d419e83330426019c2b7833902ca05842b985690b0e19bc2eb8085001e07241d8849b008a0ce4199828302c2058c1cb8a1f147628642a88275131616f43cd45d7867a0ccc02a82128aa311f450c81af072e249c30c89488a6f2a5423e8a708543086c15043c7965e2aca03ac33d0666084c0f583d1015a01d41fd815f02c204ac09484eb05762c921e2cf7b02510f0e2b0815f02c215a4095812905b21422056c94f01590df6306871886f70a3c7f34193835e06a457a418f81ca297a0bac3491ec9056e0af8b1a815b0d340af81610ae615a403f83ff015a0f0c1e2812a815b02b4199833d00fe17642eb85690ae60d341ff821302b63f2c0018175069a1e44804415b867a0ccc03f82130ad215cc1a683ff02b605762d2825282b702b40b2815f02ba000c059832d0e7202b41bd807f0baa17642b48573069a0ffc2b78339076219bc0ad415d815a0dec2b48573069a01fc1ff83490baa17642eb856f0672003402f8b5f00a20ec433785a502b7056c78f8a2e82b70ce419e81c70326056a056c37b067a0ccc03f82130bb2175c2b48573069a0ffc0c780ad04a62cd40ae425386923c02056c07f0ad215cc1a683ff06f6001c0af8161015a094c1e1812a84a7094c19c8333067a0cb40d48ad1060b03845554253943a03943c88a3683270cb439c80c114f606a450a40c182ca057c060415d869a15bc2a840ad80fe175c19c837b0ad215cc1a683ff0bb217540c7856f0cde02b40c98434815b0ce419e81c7069a15bc2b983b102ca057c0b0816305c228bc4a388a911f2236c4a589491096056c2698515015a250429b815c83270cf403f85d706720dec0e385690ae60d341ff85d90baa063c2b7866f07620cb439c815b145e1e441e1837d08d9056e0b2815f02c2058c4a388a911f2236c4a589491096249436682530a2a0ba421c830502b614bc29b8727078625020c7c00106920cf41998213069a142c2b783390ad20cf40e38171032629a438b866d031d0dee2b48573069a01fc1ff8333067a084c00883490ade05942b9856902c61cb4024800d10020f1c24983a70e2e0dec236472d8bae007c21a8717029610d42b785610e5920060088349001a0f1c23584348c670d24319407f841e01fa3fcc56f0ac2057c2b986d48fef009481b45519f2210d621a8379154110d61bc80e315cd0de607280e1157d030648180c110c2025c42040c182ca057c2a8407f80ea01fc06083d107e22c02060c34d03d60f442b085730ad20ecc1ff820f0406175c2ea807f00ea03047b8843515ee2bf43718a79085610141bc82150b4a17ca371c16502be008437144359ee2019c0b2815f1dce002456d84350dc708f405844358ae60d342b783a9076615840b2815f085628bc3fc87f71006200404980c48277075427582bb162503062b48573069a0ecc1ff85d50bae080c10781eb07a2158419680c10e7204ec21581d9868e3d9a09dc34d0ade15cc2f985a3074e10d40ec813b0b96289c0ea82bb162613ac497876f1de21b8a513c7350ebe1b8e517835483b32bd457b8a790dc62bf2060c5690ae60d341d983ff00ea080c10781eb07a205940af80c1064602dc05982150046076457a8af7143e2bf456685cb03a60e3c3988edb1d8e2d8c083893e83b304ec2e581d30e6a1cbc3af8f1b06b205bc0b580ed1552068c50c40c187a215cc2b4834d07660ffc107820300fe01d42eb81eb0802109c0ec821506f22bdc060813a83b3109c20083d102ca057c05880090036) (ReplayFast.packedGroup 6 0x29d421a89051542183c2b78569093601fa04bc09114ea00a413880968277234403488fe812f016c0df4091886a183c199802906720d2c141809101de2b8c202872d15bd024604880970276183c2b4856f092a126c1a285910a9e3d9c568808f0ac205942b9833d065a253c0778ad9048210ac10d8864827700a41388acd129e06fc56c806303de2b8c0b785cb0275025e014860f06720ccc04b8282837f057c0b0894f02523e9456c82bb15e207bc2e48672812f025c4a780f180ea039e0778434812f02440b2816102c62a8404b8833103e03c443e40978122025c550816502c6087c0df80e71041087e048816502c220d40dfcaa108ee11f45738add08d20ddc35240978122023c0b28161037e025c41a8aa108ee11f45738add08d60a9c4a64097812205940b1821f102a025c42b421f8ae6023c2b0842b012205940af816100de2a84077806315ce04ac23b82a710e906fe048816502c2058c419881f10fa025e0788aa0812302fc50e808f0052183c2b785610672059419985730ad20cf419681630506250c5688091093612543ec8adf0b3e253c0778ad900ea0904571842b0b9621142028097077903be0af81611219024605f8a1d0c1e0ce4014833305062a840b2816301221f644a68adf07a2165c077847715ce11ac23484eb093a1edc10f8ae281df2b7c550808f0ac205842b98163043e2b8c215840511e6039c46240919542087c03fcadd08fa019c0b085730ad2058c57183ff07b223c407388c08053183c2b7815f02c215a419e832d0db201fc0148a7501de06fc52483f702ce162c401818103fa126c433806b017e23544aa8091048223a2433c56f0ad22a8424d8866900715bc2b480111542126c50e80bf10cd0fde56681bf149203bc03f86d90c1e15bc0b085691542126c13a83f710cd06fe36c80ef100601fc56e860f0ade05842b4816300b22a8424d81bf1165200e1e88add02ca058457183d91492022457f804584060112077c07f0db2183c2b781610ae615a40b188031542126c07783ff15fe22ce566827511d5200e307856f0ad21b6424d821f843e10d2014c07f0db2183c2b785730ad200a40338aa10936200c07783ff120a10d2077c16102c6261c47880ef1181200e36c8add00522a841ec8ae301c62414573407f8db22b7423e8aa080531b6456e816502c229240298aa1037e2b3413a802905c22b7c0a6807e815b02b4440414d94922b74007814d143906fe00a83a88053183c36c8aa10ade15a424d8add08fa219c029816502c2058c45981bf11ce01d41d48089002a003c1e88acd143a00a44ec41bf95c61b6456e860f154211f42b78569093605940b08af10b8e06fc3fc807509d6200c04441bf95fe2b34029816502be24ec1018ad11102003c0df8a1c922f057c0b08916920b140c2a946d9923629244828ae704da0aec550889f129e2bc456c85c903be2b342c88019030201d428180631171077e0ef81ef0db1246e0b281610dc31b8400b894f00ea1e62475c8eb01ce22ca48bc05b025124362818063025524160718aa090cf05940b0816310ce20d4077882092071b8403a48f981c22862473c2d5116d239614e82d504dd236e52280bf14e1234e7ce8188919b068c0b648a982ca058400780848aa7057c0b08552912b07bc372417986720cf40e3817890ef15bc2b98377075d21860f78fd890b31da43b2878e8a17142c7ac485583de222241bc83710b201bc43b46df82ca057c0b080970dbe21544b2806911c921560488095122d212e2e584eb125e0f042008096908b1dc43bc8ec710831b74415c28d138a3d620c2c3390666046c0c2894d06d216341414185871213ac2b781650ae6058c1e8892f0ee20ebc65e8ec71db620ac10d8184905740cc58a48178b12178a401c3d11de905362b7857306d605321d4c16502c201fe440807f010905361d4814c9003057c0b0806102551ede20287bd1dee0eea3cdc3e9019106fe19c8161067a058c0c181a3037e1e6a3c8c59512c119f60318128843b180c33e409782ca057c10e87910f6e01bc41d8097109d1ede0b2815f02c220ac04b88268f23057c0b0806d012601ac465421d8e7201ac10e473982ca058442a806f10651c7619c8333067a0cb45078a57071e3e02347c56102be05842b4800b0696142409541018202264407f89048203040407e890c8bcb15840af81610ad214242a9c05b02550426070833906660cf41968abb1e962ac203ac43500ea04242a8c34b0a9f169478045398b96074a084c109086914b61c885158cba0c7a182c2d70a0a2c4a084c7910ac20cb418285a1021215bc262904d024e11b2285cec905190c1603a810900163c02084c10915a20ce4199833d065a0c12084c7910212074656f814b81c22ada084c109026e052c000800902b60744174c71d15b107460af816102520aec275807503d605942e5813903aa0f4439887351d8e3c241e0858b080202dc10a852d033e07442ed85e50aa1074619985690d1e142c358414b821205940af8161016202cc2f5812b02be058409480c10696154209bc5d715c5042609b8a8b05d22c6410d81eb02be058408489db03a1042609b8a8b05d22c6410d879116ae167c19687390e623b6c763828d0a5a067c08481a9146504260b2815f02c6013c1c4837315c604040848894826f0ba43c885610ae6)) (q (ReplayFast.packedGroup 6 0x15cc2b486d507fd063e0b281610f3104ee170808900d603c60378814811305940b0816305c2221c036880e80a301440448029060a03c2044c0511dca04ec02882a700ea0c140b281610112063c01442a782be058403085bb078504ee02882e902750256153809485c305840b182e111150ba6014815f02c2016c2dd837882773d2404b894f157601d409d8aae85c305940b188ab00d22072153c16502be058415388d100d2210a153c16502be0584037806d104d0146028894f05d108c60728028826f2274408806b1105014602883c681e303945a3409582ca057c0b088ff119601ac41d4051812a03c40738231026e06fc0e5807507b20a9c5b281790ef2014436e8f5a854f05940af84011e92154c05b84eb042a3d1c081417982ca0584439896700d223ba028c1cb0d1e01d4014816502be100444a82a7122e016c05880010042006c070805104ce05e455242a78ac215cc215872d14f108c607380f10052072c03a80e1157604ee0af816107b204ea0dfc5cb0b922da20c5c0630795053602f8a6281e302540a680f1148206fc1188a5714de17240b2815f14b6016c2a986e309d6293c2cf818b042a02dc058840100360f0438e8f448317295c2cf80291e96075c200873106463b6c763871d0316041c1b9423182ca057c170802314b6016c2a980b3016213ac20082151e9503c60e5816502c203c4044414d8052023c0e580950ade0ce40b28161066615cc2b4814d0dba039407380750d1e02245378a5b14be171c0eb8f59042a293c2d285850b0e1ac4533866f0bc218142fc82a70afa1d543d383530462295c268840520290d4e01289c903320a6c0cf85c114d50a9e2ca859714d6295c25d880c829b039c0a641bf805203940778a5e829b1d843bc81cb02ca058403a868f011229bc52d85c7029a0f04200840514ae168c2c284d10b0e0d5c533847d1489053652d876102ca057c0b0816309d613b40958a5f0006001c235846f06ae0e240248b59141d025601483c500aa2c8c15d8b13012a09b41e2806101de245c27582e9029a0f1c03a81370b960f640df8a79050214dc77a41bf82be058409dc1bf027606fc014816102c603dc2db8069111506fe014816502be058c42180f71039053615d8b1309d602541e2800300aa001c03080ef122e0ba403a826f04da15bc0b28573067a058c0a68b5114a62a0c5a185c703de06fc1e0884b080210147d6818d167e23dc02383b0837f09c436b876e829b01541388b0b01de13ac01481ef02de1c8478485d702070f6449740c79e6226ea04bc0e100510256589856102be05842b4867d0a1101fe2758ee080a300a40af816300a2241c07b88b480a300a40af8163020603e444e404588de3bd2014c94f00522bac022858d01ce01441e8816502c22b6403a8089149201fc0f78097159901fe0148aeb00a20f44022858d01ce01d4571816502c20224524902b15e215842b4807f00060da42458ae70a1213b446f407f81ce00a457580450b1a2b8c0b0809514ea2b642e5834502be01fc095873509d63c241e083f70b0901160738ae300a20f440b2816115ba0f645248089041e011204ac0e715c600a4575858d012a02b40f588e715e206fc2e3816502be24ec568805d00a20f440fe8acd0b3206940b587211e363c243cf83c10c1a100457380b3091600041b440ad80ba08e40f2409580522bac2c6805107a205940af80752056179402d848b14620da41b18001002621dc059407f82be0584297405180a2039c5714073801e02b4454405180522bac1d9894f00ea01cc04a82a300e6253c56c83b300ea15bc2b083390ae6164c028807f1102014c53a83f716ca1dc476d8ec70b4a168c2d08ad115be10ac576866d06ea086c146863f12ed01fe0338017029a0ea2028c07500a217ac03f409580160014440407f82ca057c02980b300022202039c073129e2b6403f816502be025406382a7016e085429c87351e120efc27582d716250a9e04a894f018e2b6420086e50576245a063c0950766253c03a8ad900522bac0b2815f0ae615a453a82a70b4a031c1ff85b8854f29d41d9894f00ea2b640b2815f067a0cb456882410436213c2db88fc812b2924039894f15b20ecc03a802915d615cc2b481ef159a163c35385e3012e0ffa039c3b3129e01d456c802915d6057c0b080730ff2292409580030f6e057c0b0894f00e62c4c09580070aa629d415d8af115b201fc0148aeb02721b940ea84ed0802101439a8ae715be1d7c2358f1f08de122c1c4835315b901ce4a783b315b201d403f816502be05840b184eb125e1dbc3bc86f10dba1a9409489170006001c02a8a7514921b640f78539131e01cc50e85b7012a2b6c47f890115ba1f6415346d980521b6457546a580522bac347807515b205940af82bb024e07540eb82150d4a29d40588001110229243dbc1ef0db32b342c7899a8d4b00a45758f5915a219ce2d282a287ef10141d4c5a315bd06fe2758800812f00644cd407f80522bac19c832d0b96171c56c8af10b0e10d41a5809f145616944724029929e183c014807f149206fc02a8096843f15bc2b085851eca164c2d184c5144a3c620dfc3390666248204bc16502c20ea4440890315b9024615d888880ff024453a8339067a025c566894f086a241403a858b00fe0064796817d0042006c0e3407f8122) (q (ReplayFast.packedGroup 6 0x64c235453784da1c34015453580c206367d7818d0fe114be2fb83870d663b2a290c263055a0222289c6bb0be110be44f8710881310bc20444e7859e1a6418b826e8117001c000808a89a70c6c36144d18bb621bc2ef447f861603da014c0291db911c61888a8484cb09943a2445388a614ac25642b98572139c7b444418a3e110c049406d888e01b2204c53108110c36175830d011110d6306878c884b18342768f0e87ef169419f416580c205921f0c3210b1222e404b879a879b120c04943c78b36182c4ea8234831f122c0c743c5888241921e1c68b130a075a1dcc5450bdd0ea60d48d2486f306945d2436183462e821afcd951b3a128c6cc43538b3e37021a1c4dd14e50cf6208809286730fec1b440c584360312199cd1101ca34ba196cfed1caa11dc6a343059e46395a12dc25b0bb90b9623f8792856b0ad408b42e18b56278444d853d01250b260f7816e854b165c7e3424b8a82151c23641b9836e06e404441d18a860d9421d81d0849340141354231891608161028468844f09bc135847105d60222112c1a91609087e0728d80805300a4373420b8052411a102c029049107fe014822683a300a44f241bf805214820c9c029105d063e0149042831b00a42d8418580523dfa0bcc0290771059601489aa82c700a41e640f5805203d20b0c0291f41057e014842482ab00a47ea414b80521b6a0a4c0291161051e01481fe827700a445d413780520812093c02915f50476014820a821300a411240ff8052268207ec029146903de014896a81e300a44ad402b805200aa077c0290da5039e01486d0818700a416440c18052030a04dc0290239025e01486ce812b00a43644093805215d2044c029068501ee014857f070e14f444d8469093e3ec203acd8101ca37ba039c285093a1e3a037c05f13bd01b603d825c80d7081c131892280d3017c30d40518b2a1e7201ac57b13a500a60b0816500a21b84035805b00c2018c003800300a200a42b7856101c210d41828aaf157629c401a848b146211ac24e84eb024e025c137826d098a0a1414d8184806b00a40708ac3086a0c1401480e100a22b2c302806b00c22abc03181bf157600d42c483d100d101ae01a805102be0584095812900d60fa4060406b82be05847d2812905a604ac27582bb00520384585803507a201440778abb00ea2abc56585890272172c0f78aa50fde0a04561860500a2162401480e101de2aec034c345043d00d64a7802901363bec5858069013615bc2b0816502be058401a80ef097e01b403781d11232235c035884680df05940af816102c604da036c16502c601b4199882302c2058c446806b118501b607b8028806b00a42b7856102ca05540b08573067a0cb403a842b012a01b436f8149028e024c120808901fa01cc262863900de214c4148851085a144c326864f10ba00d436584d307c214d2037c63900e60254014808901fa05940aa816100de20c443482e5031a1934327884d10f221ec152824b0d963e2a037c16502c201bc14d882c80e700a404a808901fe05940b0883680d300a4591816300a205943ec802911f20dac03484eb00e601d404a80e7005202fc07b808982ca058c17080f10111039e0b1805102ca1f6404d8a41142a08c4547802902ca058c077807514e2043409d409b829a01d4014816502c60384522809501ee04ea036c16102f21ce4036806b11b901a60738029029600a407d849d03262784200818f00c6018403a805b00aa05940af816102c60ccc44188a11022224c0938069113229045288109039a026a0c9c18f00c6018403a805100b60154001816302ca1f6419c8161067a0cb412081c71246064c1af81d181f600a20c7c02901f6058c02881650fb212741a2856f0aaa253c1a9818f0b46074401281231f1e0d842c241d180ea0cf4196824102c601440b287d90672058419e81c703a21e64491819306bf221440988a3114a22440348b1683a301440af816100020e14095812906be11a4060418f80ea058c02881650fb2127419e832d13c209041bc8469031e0744000835f07010746028833902ca057c0b0833d02c6071c4918193110a204c45187a503a10de60af816102520304095435380a210641904333820a00a216ec5910ae104265288a4314b5039e0738109060a10d2084c0290212052c04bc94f02c601440b287d9005215bc2b0833902be0ccc2b9833d065a01d404b8aaf14320b7458986d5148a236c424885b104a03f40f7858910d63efc55342dd80a210d404b8abb1596058c0b287d914322abc03a833d065a063c46d82dd0006049c1a982410b8e0144137829b050a2b1c30485951e321d541e887cb15361e3c5614353805205940af8163103203dc41f883d039a20ea16ec05100ea063c5228abb1596171c16e82bb0b122d2c5388aaf06720ccc19e832d04822aac4258f0b1eb1063e0288017031d07460348a40821300a40b2815f00b6245c15d81d1004602cc0588401042a253c08443238b120fa4190800306c90ba600986328327064c50f81a5144501260038048854f2754385415b895623d2028c0e700a101ce031815a80a300a415380510a0a0de2028c0290bae253c15384eb00a20f4403983bf125e171c59d407380a20f1c03983d10ede3bc42de835480e715cc2b4805107fe0f1c02a8072854f01442b7856102be) (ReplayFast.packedGroup 6 0xb82354c2cd209119662d2906c8c5f008466a462d8692208a2edc6070dc50656010819480d7006403545ad8b462c0a2b1c2bf0fd9150e008870688ff0ab423f44a7884e18b2220c4dd0881112e28d88c68877007c7dd40dd8de22cc2021c44b008603720c2c80f0309029e32c8653014e203c2a384d9012510562e58e42877316642d643a98a860ee215bc0b308520ada1bcc0e31a650d86210893c86bf17f42ed431d86be0c7471c84a51c8d0c7625384ab1c6d0ade20a80928057200c41a802b04be161c353862f056e0bcc04482cf0d4e1cb218dc1a91a250b46689821386c234420b8c6970a7e1a52015c6a70b0e200c01585850c5e05c415b82131f5e0c5c2d2829c84ab34bc0d78bae84271a9c3b941718d4e161c401883505e618bc15b817101121af434a830d0a2505c641a82550a2504a61bc81af0751030e2b1856b07fd00ae401883505e6161c353862f056e030c2ed843b05a200ac7f9812901030bcc04a8171010100ae18d802a8253161c353862f10060adc41a82f30186176c21d82d102520d141a48ff30102051c1ff82d70d5104a6005811d167a28a4188831d02510206005832b06220c74109808102510b461a283490d4e1a5481d82d10a32051c1ff443b8d4e161c3178803056e20d417980c30ee6176c21d856b0b060adc41b802b0be520de15b86bd0cd9030e353825f01861cb404448358b0e1a9c2ee88031f5e099c34a83170bfe1b12419c5190a76024a418c74d034a2f5a39fc73f027520be3c984fd012520b65aa829b0b521242314c4690c5224e2414c06105a61ea429b81e6904f0e3c5b146c584f609fc044462b801e3bfa07ac5051546227c16b862a810b0fa42c4879b09ba0da201dc05f00460522006c055010a364c008881f001a1d1c01d8b3c810b207c07a8d91010a208c6cb4453871a165c1974085810a209c6ca4085903e18946548085159e2b4c20286c50b963bbc1c6859702b20f5c1e9880b1e1e132422946c5903e189465480850b9610142cd86c4904f207c412c01f0759208e02c8015167a3f5c52c4085802a02140148d9a810b00541a6860f0c0e18146cc80851b3d03d62c580f4904309ec5b6481f8696366440ec0e31a251bd616981da8c5b008c78f43518b3a3baa192c7610e461d6476382df92160a2e342816c850f00942d58198849b06a41c88597094a0d441b3876305160a1c3748f1b0f2a00bc4c1816d0b86093431682df064904f6353813c8633165c184880b1db6416a16cc34b1ec908c600180a98b1a08c203ec34b00c201f416c8ff3001a04c405483190de9206640a8d1f1b6a11d46e64815902a347423e8db2902b11dc2398d168093000c024481381c63a2a325c64b0d1a09ba408c4d9098a41cc261474d979a06a46ed46c7968a3b6409d437986f22e8a196c6c70e990c1619683051cdd203e2ae856b097d0eee77c83ba8f8f09d44d381a516e21f1a406c38d12bd200e2c39012900316640d286768ff3137c3148fab04d519ae1a588af14563d943358f608fdf18343cf47b784d612463db826e8277166c248406980d2017c09d840f06411f662398fc88f770e345a2466b8b0215fc33589b08f6f066c0ce8b0706191e961ab8fc312691e4e236846b0f1b12dc3b8c487012500de3018037134d1b46368826a8e8b0e347e447398916005c2c682048e5b1b0434a471d8afe18d221ec43d089602ca385c28f0df5119e1c685b70e8510961c2907f070502be2a580af1f2d0dbe1c786b506de0f0424e84eb08ce0d5a211c5c708490cf6211833c8e13171c20284248de3039456b46e786920d1c5f9450b84da09ac15d82850a151b5614d907c819b0e3411a409d80a60332042cf3b15463cbc02a850509aa3ee47cf849b0daa1bf42918085013a19ba1d5c58b1f6e0fc41078a5908420eac2ef46e5853a06c404446d786560a5c0e345e78dc63ae43048eb685db1b4c18d86d70bce08ac04482ed05e23eca371c60d0c163af2370c6e11d26183474546e18c0a181c74746df9caa1b6e0728da08db335840708dba8daf0c6c369822b0fda0222369c293210114f600084e58b4e12ec1c3c46d08d20e1c44d853d0a2e29b404944e189763e4208dc4e509c215ac2b1811b07fd1b46185818102fe0ab407b46cf89be409a0cac22903291b2e83b84e116ce41a22b0c6030ac1144e2d085128d9310141b841db84da076c13746b1a006405c2f48fb68d4b1654301865d1fc507d60f7853883b70aac0ed81f514aa00aa347c3e91b651a2e1f4814c8d071d4c659467d835e1a0a226c44d1559194623786510bdd0cd60d783348cef24cc0b6466f825625c409745eb8bd628f230dc5f30bd7134c05545e5871a16e22ebc5b90af916f6202885e8b770e5c0d7816d0e7a17122dcced90ebe0dcc2dbc49d1e820d5a2d8c5c71ced011623484eb008901f60308aa30a0a2d8416c807d025d043e2cb81af021e0cd22bac397035e28fa266c38d09990cbe3aa8eef1db619da18fc7cf063e1cac30c832e8ae7185c1aa84cd872e2fd2087c577035e0e440b6871b1db61bac3d39033006200bc2e185c5099a0aa40878b390f761c220c9c503032611b22b8cf4d0f1d15be2ca8ea88ad300dc310407b80f611b22a9c38d0aa6185a2b0c59b0af915562be83911db240ca0c9c50300c6064a2a9cfc3206515164eb84928327)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19462c386508ff318242e387148c8b10441c144a188de0b8c24e85890b0e12840d286450ff221bc6208b8720720d423fcc67b1e7e08945bd44a188de16242508c7118862e244f88c2e894311bc2c384a10b1204043fc80730fa21f243af8797134e09d46128b5916f11fe64088c4e85c704042c4858700f611a42368025003e11bc3fc82e318ae313c62c881196fa1ca60d78b0485c7040400f85890b0e0b8c322cc71191a2e24254c397063e281a171c1670202009400f81c30b0e0b8c250c86f18822e1c4f88c2c85c716640d285890cba25441718c390aae0a3c383827104da041409288fa85c7180c32e8599034a08945088a0d16f60a3c1a884a909421cac39287291d8e1d7c3b2875506b20b8c322474f9846313c4f88b7c8d9b09b4137904d05560c9c14142278b2a089a30cc1a50c23166410d8f28899308544f544338a0a10ca22ac6ad1611040608084550c321b3426486271e7e1294308829b0b1231c2308c84b04d6007413885570aeb333c43f89b689931b3408085870992321c6208f4f0f15132636685970c32040422a857514c22974644829b109609ac00e8271170a281c66785bb1e361c8c30884c90f3d15d623980e518860a6c425826b003a09c42ba46cd8c32040422a8c7b18ee161c2c4829b18f231a4425826b08e600741388a071705186608086cd0202186408084550b0e0e343a78307102230fa183c473060d2046301865d071a165407284ab168a154c3b48b850eca007443d86468e9f321c33ac0e5188104062c381010ca331040708c2c872705b40b585c304e207ac2fc826d08961782080c1010726144662180e1185d0e4e43c84551022165461d838d0b720e3432e85950c0615fc3d887d10b8a16fc0d785f916f6007442582850f1e191424e86b30ca211a2171cef10f2e18741ab85110cea0e4c3a78ecf05c520460708c2710f20404408487b850a212a408c4ab0b360e3432e87a50b7211bc3e8846908d61e3c29d881101f2131482784d7117921e679f858901c230923d7c2751849154e2cb81af072226b44db41018aa604042c48c68820311542a9882d004200745aa886f0c1e3cfc138829b0b120b9c36b8b81157a165c0d78ccf07221c6c76d86eb06e600c424e81008eff0074416461581f600c22baca0716f5154e22a8b55158a154c510829b0afe1b3c4168021000e161c36b8911157a185432b455388d212e4259849d08d6161c22a816712260a6c5aa882d158a09bc13886d7003a2d0418880ff09e6024c2fe8283066e026c2f083d10aea154c5c1445588aa14322b8c7b10f5e1d7c3b2857106ad143661180e11869119e0728c3488ab143422a84668d9b31dc0728c3a88cf1eb42c38c79034a1c9478d81f1184d11562868ccd0e563b643af845508ce143466687251e36069443781f10b12309222ac50d08aa186630c86278b1231b230cc0e51e7d115666687250f2a3c6c395875f1e8616640d28587071a40a40b683570b861714366861914ca321c26484550e291436142850d18a2161c2c48c57189e21346268faf18b618142e481591e0a1274237847308d23152286c50d0b0e2134142826b0b320694138816d0e363c6c3138c7918be198c7d78c7c8cc718142e4879e8c4f16647638187042a1e9c76d857f071a0dc43bf85c28a1b0a142c0857f10de143430186050b1231c4639862704d5143614285891e7e16640d2826b04e203940b68c6d1e3621347d781930a1a1e7a2abc5891701143641d8c5c89931d843b6838d06e240cc30b86b506ae14c421686630a1a13242ab4877864a0d5a428c1a510a20c943b6846690eb0694147867690e71b14421486f8b0e1624637486b8b0e2e1a434c5c90b8e31823ecc38f0fb1219e16988b6836f06dc0ca485d8afe022432c822b0332148483540ff84660a6c163821104d609bc1598007059603fa219c2d710ba016c219486580463cb242fc46b04da0a7c097485d85ae141434b82fd025d216e30485c90519215e20288e08d4728c448a849d09d620e2219c46b08da09bc13689990865188625d807a8a1f19ac35d850f09661ed42fe80e685c7188430e82e30d4507d610a81f48f8307bc3e0485387b23f6c46c4847801e211a428cf430e460b7a427c68512152136030882996de20a2425c57f0f6d01ce2bf8025033601cc03d430d85660c32424c2ad056609aa18fc27116560c7a25fc4d7097d01b6032806f029a108445b8239024a079403680b6837306e47da42af855e41a2146c59d1e560a32423c3491fd521161cb89ee8f23078c04a826c8ca715fc3c842278cba180c7fc419b804a066c5a482268c4f1aec7b08f650c4e194a421c9a504d60a4c044483f84de1a5c13682f70556022226ec1a109ba107e20f809287370e6c2588384907b0fac0a6441d883a024a41dc5c90b963a2241bc1a51b0520d60708dae9047162c6f446378e464082318c2bb09d62c8226fc6310c6e137c7d5480f8cba3b343c7480381c235323f6c5a70f2300945aa8491853612423b9c3910352166c396c7a716b51c1e0d186768df3305c0f78cc486bf024c24983f306bd0b8628b8a6d05c11b46368826c8de30e343f08f4d2065189e31390668dcb180c3c8407d8a0a01f218cc38d06311b8e15686e4886b171c21a46d785363b0235ec0230df10ca619486d6885f0a6c21742e1804a) (ReplayFast.packedGroup 6 0x168c1a482a2821b00ec648402d883200b408644418b1605d2016c063005902ae0708d3e805b10641e583d10292007c0b0802d03420d342d1803b1f6e0f9422083ed015612d41bf838909a636646598bc3187e06a405f89e713fd134e2d18419079600b41a68149003e0f9422083ed015612d41bf8389069228ac7db83d102c2068429f84d3180e2f6c601859906aa3bc4331884d17c5134e016841907960f440a481610342168c4ff87591d8e1e9c27184d31d8a13e61dc896d0ca1138e052817489a727fc3ac86eb108a03840d48d3e8883156c29d83b106fd0ea62cc8874815710641e583490156173c7b3418b8f7e27fa055c53f0832168c2f980ab0752134a016c1a10832062c34784190b4600ec7db81a108820fa41f28ced18da00b44f08fa306fe38bc00f83890b322fb41d880bf0352138c4698285051e195c746402d888210641f2802d106604360318f62805b00ec0d0844107d233b420c8fb718da135c25a87f71e3e3a34717801f051e2fb43e780bf03521cac376802d021a3562220c4190315068629f84190b4606841c18fa309ae12ec25b83ed079213bc30d809287db0fb438341a1834210640038f63079613e427783e50cc2024a0d0c4190b463e1c22080071ec60f2c0d084f90e0f0f9404944418832168c1c18fa3096e119422083c88c37112430d46cb8c16180c6b946758c0e35e2329c7cb0f4e165432e86430b7e1acc2fc80aa8ca306a42cc85c28a7f106449e43a988320ea429f8fa3000e3d8a0d9c21b077106c60d881b3011119161498a9c8c4f07bc39189688c4335dc2f0c0e11ba116ee0708d76892b0e34340406980be0fa404288b906d224c40348494839f1a940e786e48ae336fc2398dbc8aaf0d644cb875b04e23b5454b44db82de265c390846f1e123c5c2354491800e1242260c4a30f7912a6301860b1d15119e30185e68877281473e44258afe17c42f985490d850c7e15f879085c712ac170c38d0e7d0ace15f80888203009417040a5814a16042bf8f01020230ca0b1c28f095621643a14101814a16042bf8f0101c23082052c1010b0e02940b1886f0ca6315c15982e3190e188425d801f08d221ac2378b5882c716240b18c39063e0394313431f82c616240808587014a194c62785990afe188425d801f08d2155c3d784670e0d058e08080a50ca6058c18f8c35187e188425d801f08d22dec23784a8863f040405281630b12109418f843b003e18840708c2a863f0a2c3d982b30b3206941cb8b59063e0c0c3838b1f0e3510ee2c48163084a06942c3857f170a12ec234843b0e363b1c3d68467850a09ac3678ff0887707c45bc428b8e463d0c14544258ca6315431084bb003e11a4237874e82c7194c0b1859908cd058e239865302c6039461a8425072e2dea159c7590ec23b1c391828a82c703940b1428b834a0a2c3d641638876007c23986530afe30d4212838907060acc4268163186e172c61e42b3834a11cc303879f0e2a3c747a182b2884b0d5c3ac8ec7034a0acc31e40a5814a03940718c1e85c7161c33a40db81ca30e2052c0db0202189c7f78c890cba16540528b85072e06bc2dd830b0b8a09c43e487b104d61bb41428c3f0c2a1e3a052cc890afe007c05282e3070a127461f867b18aa15c40cd871b050a1f2c3c742e39912165432e83890b8a1ecc3918570814b007c64486030cba15fc0d28c5503360a1405287c90f1e12741c28389185611f413a8b9312bd02960cf81a518aa0a1c2bf801f1de202941c2838905c502963ca801f1912165432e857f014a130421283890b7e17e41d440a58ab6136c26b80a5209515c60f88c2a86171e5478d8595072e06bc1818b0485c7257c61542af872e0c7c2dd40db82020b8c06d851108d612dc258849d055e06bc0d285e10202161c4268193086613cc049830b0ae2320464288690dc90c2e42685950afe0a140cd826b0616316c62682710c06198c7ab8c228ae310cc2c381010afe19142b8801f156915c65c385711715191620881008bc304042c4857f10de313c0cd8285109a064c62e8c6b0b961b92157c0db08d613cc15745718b8e1b921c9c5c706ed0abe08082e30a22165425b84b10b12161c2bf80930ae20abc142826b04e20c2c32e85e1189e16ec1c98b7c8bc31974142826b04e21654080857f051e3cfc2dd8b7b0727007c1cf8644861731041478c56855f15c408082e3096e12c404980db0a221654235849d0b0e17844378c4118ae0d4443a8fe70e561c9413881eb0ebe3c6c3ca826b04da0c2c225829d089a0abc156865106aa0f441c9465190de0e241cb804f10d517862ca878f0f921f4c78d8f4303e20624611457182020b8c25b84b1012610442bf810103360b8c25b84b1012623dc224857f086628b42f744a18b2a19742b885c486ef1e7c38a8f1b05d73d0c0b682b38d0a062206dc51102021284171846f093a162432880db187219ec62780730f921e5c3d789a681b719742ca801f08de12c424e857f0bc2036c1c1838906ae1d643ae87a70f5617144d381a51d85036e24e84b10bc211bc2c3816706ee1b2c36684a70b0e059c408828504d60bac14183370566036c02748118c061e3c37287c91fa620422f0c603003e11bc2bf819b00e60a143e887c90dca1d7c78e835704ea0e24408838288ff11fc2f0481182c6213421988691861)) (q (ReplayFast.packedGroup 6 0x27fa0f2c6071c3503160d483970772031432840779e1a2d9202ec5a3068e1af421384a700ba08e401185f3016a0794224803f00ee0972492c6031c29248e43e89219b1224760708d2e8827104c4fd450f8a1e0b62050cc631caa02845f1491b80b6237248cc599122d02460f7809110d9245e769879f1daa3c6c3e0447788de11dc0158e8492233a6c5ff862b190524364a2857c90a7172c429490b81ca2ef2484cbaf01c22f0a28fc0e301ca2e8222ec7551e1e3b6c22e83748927147c249446188b6118477a4907920230aa482c8f51a99240e07188f29203038461f48ff81ca346247ec0e5183d23ee6ac88f981c236ca47ac0e11b4d23ce0728d1491e303946d848ef81ca3692475c01b021523a66e288e581c235aa470c0e311a7039468d482781ca36ea26ec4dd1db21d7c469882689bb068c26e44a989523a32365c6cb1ae9237e10a8ed691b7155c57088da91bb0d1479b44a5894612946db48db8b9641043b787791e361b743e04749834a166437d47418e821d2246ccaf9026121f67d7828510fa227a03ec07d1e751306260860b13a9235e28280f5113e3ebc16b869705561ab414148d58d760a722a9c65d0aa5234e24e8f41133d2346255867a9197180c02048c78b96075a462cd651456359a461ce850c063a1a45ec01f03b2127c03d84b709f11c6638c88bc9183086c0d285990a161d2c1388f52917b172c37f4677850a09c433b48bb83de272a45cc47508e635b21e4c50108da11ac24383e909aa0f221b0c3610a0d22d601d87148a9303946d14507927a018c28382d71166152434c48b39f5e0b5c4c98130909f0e44328482b871e1a0209ec6c50bfe04f237fc72b0e6a20aa16fc59f034a1254390872b05bd0316062802e89bb1c8439583eb909e23321f1c0310dd61c6c46641578d4e0a0a04bc3e30afe1bfc00b83eb02ae025c59343e380b215fc37f8f3302ae0f8c26e48b183463d52150c1ef05410d9e0d283910aea1a141b347199e12290a0f8c71903e1137e30a84de8dd3172c2be8ed90f3e1e5437481af072200bc43686c91e21155e2e581ef07b2155a457c38f112910964df84248fbf3b6478487de8c2b1bb476c8391035e18544db48ab87f60cea399c59b09561ccc09d48a98b120d147b340378b2a00da452c60b1147166c2be8ed901991a3614286e4863f161414b8293004a08cc5b9831f10b9137e0d787210f62137c66746598d1a21cc19e865883c702540f148a18956056244ec2850f6d226e1c786c68f870f640f7897b03aa1f0c26d4673869619ca44cc58705b12256184880b0ece11bc79a8ae891270d142c68f6491230d1415fc5891ec9063e0c78231057d223630288689117181441943f587ea0d92443ca7d0f79221600b8efe86db13b4100c57d0ebe1e243f18f0f06da401a0fcc05703f208045b78088910310040a24693880612b22e6c32508b60d5a21fc5cd087e039c349471387122202048cfd9050a02420e8c013003e1c4c1ce81d10705118e1c886a4886b0d147b5434f8b8e166c251813b0f120f1c231834f08692206440838291070f644a248818802108a380c00f0e0121fe1ec861690fb09c4400487b87b22b52250c38d09410e160d2837682bf008c0af838490f306941928616812309ac1378271012121de1c883c690eb1b4c08e905090e73de4439486f8e2a1e7c7fd87230f2a11bc66c816c90d71b1413648698b3220ca42cc4a3072226dc4848fe8908b006401448418fc62a7c7f447d989461f62419c1a30eaa1e7c7638f1b03121a144664831871a21da408c01100511fde2a9898d0ae91cf67f4873d02d91efe78180888f5f40e43e7461396b21efc1dc44df8c2617120afc15f07050bc6140858f1dba137c19486e305e209b2380c3470e011e062be875f0fcd1a36278848889f3007c049833d073e3c7a1d2c40109f10e8e1d283a285df11bc015422385de1a3411147719e36198a2b4c4051e9510262658408895f167c6b340b382a202ca0afc4b102bd1026298836d08121e0425744ef9956368c2028da4888f0e7c049441d88e615a2206c3130be90f261e4840d0839107e21f8449064503062c6848b146203041b1440f881e107a221c4ef148d0f36236846909fa0f3203cc261088e01e401e80de8703007c1c043a782ea3a8215fc01312c5076e22183a681fb13543b840f783b6212415f82cb01ee03f21fcc48707f10e8e1d180928f2306fc34b474f89d640ba3a6cb6720d20462064c3f30746004c064473f87121d1a383c48b00551a3e2378204808b12ec0228a0a814f2af405341018b5611a4080846c82c316a450584bb020211a20a4c59300773d0c420402d8dea018c0a4801f0d1e00ec0168161072e10660728bba82c3106403183cb07a2052400f81610d1e00ec01685a306aa1d640728ec70f4e364427c8bba8d1f00b4072868e8cc31984418468f8832018c1e583e900761bd46d04661835e1d3230dc60d1af9173e228860d200112d60718d22807712d401d453f8c1a0d6e0728db8821b039468b403b8832018c0a48161079600b41f4803b003e043429f84510dc203946568d93043636e46c985cf0b920d6a2e7cd9303522ef22adc0e509c7038c68b410d805a114420c834d00c605240b083cb003e0f4407180e5021a12d46898ba110320d643ac8ec70365134e0d4835a896b) (ReplayFast.packedGroup 6 0x126c10d86130b922302309ceb509761394234801f08de184c600449b9cd612ec2728469003e11bc5f0849b0c231a14503453d9b2e390425d84e508d2007c2378bd913e234f21bbc8d71c5a2134729883b11810d460708d4a8517012402288d70a7a21342d18045068e165430886090cb206941bb85c91b4a0a8c145828f06a239a43d987d3101e1c94185801f17c119666cb80e11a79184602285a7a0ae372a29ec8d71b6238b47448595051e069430486fb10762134729404991ae012224fc1d9004a127c32c45178c063aca27cc59511be067224dce530f5e2f8223fccd110fa330a206c26f209a1f14206439984de2664096439389f2343c3028d0a870705fc841818086bb038406c40458f0a0112157c47f1b6d096674886051d29036630180d883e7164400c875280a3086c309404591ae07cc022853d097609640288cbf01520e62028c04503e612ec234825909ca007c5c88ca708de01444e38c9284b307cc2d3834705460ecc0f980450976169c4268a810706100450584eb04b20142022c1f30b4e0d1c15181f3109a0abc36784e5003e01440c186f7008a37f470086611bd21814308404583e61bdc25d84690b4e282c42686cf00890abe0f985a7068e0a8c0f9884d00a21bdc157901b06ba23046d0435d83e61bdc2d38a0b097611a4022c51708de13ac272801f000e14f4022852907a217ac1ae849a855f07cc37b8051055e0e4a37bc4bb07310e4e42684e5003e146c46083928a37172c2e38e5a8727395c5ee888d1cb50abe25d84690b4e213423784e5003e01441c18401055e172c2e38be7138e354a157ca0b09d609661e0828b0ef107ce1a385a30546168c12c8051030607cc1578cc9198e332c65385c70ff20a3c7a186e50f9e127428d8b90855f0964028818303e60abc68583931a1d13e630184f8855f0964028818303e60ecc4268a810dee0abc68646f785161fe2161c2c31b55096612382588acb038469a42738aca374a12cc5a3086a014412c859904e6386c70f85c70c0a1c5401d828d909a37ca139c05104b2166442682730c061b3c38a828d00763602367c5cb0b8e37d2146c28f0c060a3449d4273876638746f8902d00761fe212cc259109a09cc2e586918b8e39e2139c05104b209cc426869105161c5430288c11cf11a462cc80508acb16646eb8393834a18141c942739d7a171c460884d1ce90966028825904e615942e585c7109a36b22b2c59d055f180c1c242738c0616742d182730b96171c4268e5b0cba19ec157849d17ce146e00f838684b316740d2851b04b20e4c6ea451b834a16741a88f430ff203846bd44f18c0a35f223fc0e11ab901ee03d82598c06096223dc4111cee180c73c44118c12181473a433d81c22eca161c0e11aa105860708d5e82470b4c030847b0ac62be203dcdd70c0a374a028c051207a014401285ab0f6e0a4c14b810109620d1c0b0858500f60bd419e833105861fa4356883f09e222f4091433d804a16ac3db8293052e0404258808905061a442ff822b04da104419e81990a361bf423f42f5932a1efa0b0c04900a1048e4718122809316ac0b08101004a1edc25882970526076442e87e9086a266447682c10e9a0bdc17a804911c604b4279812289f3182468641b9811208ac0dc42598c12375206cc6091af5012608084b70962159c27c82590aca156406c804880a301441a385a309c33c0446b405180a2138425d8f7314620e62270c05109760d342d38469141621342d6846f09d6139400f80070a7a0d1c022852907ce0f445158f0109c20d767cf86cf0dee0a54090814106b90f9e05282d880a301442d184351ee50e662d1846d08d20e0c28b848306790e0e236846906fe145c27e8f8701260e647c8405180a224d4304893280a3168c42685ad07ce13ac235846d08de12c4499859500a21e7c1ec88c9067a091c1c148c9877217ae05281d887cf21342d6834712661654787879f08020a8c1c1cef1119212dc258838308d613cc2f5438391920d34237835707120e0c003855907cd232623488c906fd24ce4998d9c8bd7024c2fe85ea929b38a43048e2a9297252c72586091c99252e30286031c9d25266f386091bc9251e0d78fe49287406413886d09253165443d48f7898e0a72091c12311ee12c419e42438f3e3bc44c4824306a924361ec890c833b00942d5819d03320a140cf81ce8f1b162c16c45c19252067c2fc85c08b5b172c2e38e2a80f7027c2d6807b0f1a03ba1e1c40107852506185879e8ca3172c5f3434f8c160d3a2acc5590ca113062cd84c08dd3165c374441d8c0e107241fc4e7107d210e13a8f568a37156428d40698b1201a240bc59b1ee91e36241878c8c5b3de442145cf8b9e3ffa04bc017012d12461f4881688cf16a424844658c72119a0c2c46503090eae31683aa861b095c18643c38b920f0a297c5a30a5d24d649a8d9e927b360449dc0e11a4d0c7e2d5831e927336440708d36926b03846a2493381c2350a493c0e11aa5146e28d81bf08d520be4b781ef01491e4e656870581c2326235ec6031c3919be6c680e11a6519160708d288a4720bc279879284b316ac01287b7052e0a4c0808999096e12c41cf809309e611ac291812d0cde0b04093800303720964322448989e61222328c4f30e0a19ba313c6270e290ee602a8559028613cc337425d87b2))) (q (q (ReplayFast.packedGroup 6 0x218a03ac19300ea0d8426d8e1880eb064c03a43f18cbe34ca03ac84d0b9201d213dc27b0cce121431a42e985d2380c0c98a091c090ba617483f0881f103c70643f180a2361a1d2c8d71c250de61c883a485d30ba44ee843285d310cc174859709ca15f44f9838d00c61a0218fcfb707e2400c496820308961e1a174c59709e21394174889106f10ba618f80e319260ba45d144f18b2e139438a86f50076087a272c3610c1a136e0718d3489770a140c544338866064c6f0432181820c82219c597086512de2be8ed90ebe1bc2197c391065d0e961d28308888f165c45a443380c6064c2198dfb071a0cbc1b081931c320d2430286091c2a28ac70b443386c2064c70c84330dea37bc2238bd105d222d4662444783261bd46f783611c3210cc4e6821b0d163312219c6050c1238544498e16881f038c696440d871a0cba1e5c0e11a550e6e0708d88867b017c20783ed07950c7e3b9875485eb0a8c72b42c3945635d2143c03f1b6509ce01f834705463412123c03f207a3732117c3d9137901761ec85ab0b9601720fac0e51b2d077e0f781d48343162c818415f8b2a3222077ce690b923aca02ec853128a067c39a81f5050d012602985190a3a3f3a022c5950b32391a01fc045004613942d1803f008a008c1cd82f50a4500fe022805d048e03bc0228023068e00fc768804903be0abc0d082c302be10cc28883d9045e03845e385991ba60c7c6eb422f976635e46be8599063d057e5ff8dc91d6208bc6b74049808a00fc0088864807f091c077840d007e077c0af844704e606845ff8dc91d6201246b7427390fa09cc2e5833d10fa166441984b181c211262788d78888f36346998bd3045e386a18fc9ff1de2198a0efc0ef063e24ca0afcd5117ca36ac73a8df3009311f44f8403f832603bc1238045063e009c1b586cd0576235c01f8eb51cd624447088eb11ade17240ef403f848e0c7c077840d0d9a0aec16185cb008a008c796805b084e129c2d18389007e057c05a84f3042a11ac0eb846f0091103612380ef1cb237fc748840d17de111c2cc887d1d2a12c4445444781de01147ca8e32881b03bc1238e911bfe3964022862b063e31c4719887d1ea216643b88e9481df1e14022805d01dd0ec62b28d8e849303846c040ef8492060c0778045084e129c2d1891f06860ec422484b711ae10342248446893f1824419449b8c123a4a23fcbbd01c22ea2046c08d1745111e1668956887b182435e416182c236e21a8cd4701c23682124c02d049203bc022802311ae0d4418f8415048e252c02d8427094e247c1c483430762112421e840d024a11ac23785951ff510562e4841486f7049c4354351863e3dca124c04504923e546ec4249805a01141248f951b21092646b82490c12249a124c0ef0492235c1bd804506a2111c7ca8d370b2a251c3778714888f3e542d6437b808a3e545ea4249808a3e5471040ef84920114315849b03420dec24f80ef0c12180c22382471b15111e46b856481df068402284470b92172c7098427094e247c0ec838901de127423f8f92888f011431585eb0342111c4948d86893f311c24f860911ae37d224fcded1252235c367437b83420114315887d093e145c25d86090a5e07bc1bd855707b211bc26d846b04e213ac13682bb202114be62280e11861145e43e85c90b9632140f7837a8977167438a87231ea217aa223c4470089127e43e849f0c12249c6d6449f90fa0684022862b093e12ec264d01b1b4912ee14781a110fa0d1c3d68725124e171c6a585a310860a8c1c3449f8b3a1c547a1849f10f6292c6d2449f949630da24dc249008a18ac46b849b0962127c7008d830c12111e0118446893f12c402284bb0c12127a25dcdb918e60a3c43044b1805a20ea24fc59d00461c547a1849f10da20dc223c427088d127e5258c388937167472d8da11bd20694304828f0df6146c0168e5286f716746e581a506f509260d0849f008a18ac1248e2518a6377c71681ef0b2a126c72186090b921f5a24dc045084e129c48f81d9071203bc24e847f1c7d092624f84bb0992126c2e588d70a2e172c1ec80450046155c0f787c308de136c4a5846904e2161c25882488937235c2d6849a8a2f252449444c99c42376c2e58595122e180c1238e308977011431585ea893f18bc022449b929a24a20c5c18b0f9d0f161e280b088ff194c3ac44478b3a0a3c3a887150eca3d0c264852e8827172c2e48eb4873f1b3c6f643878b6239a21bbc1bb1e79057e022802302bd0c7e7ca804482bf057c1c342f58046104a0afc4b709620114223815e81df0e241cf835708de03ba145c6090a2d01163c2804482ef1b4c17a407381c2365a028c0e11a590116454802d008901260bb8356808b01140248cc311ae01cc6ef8df90516384425d84e508d2007c426846f179e01446f6428b91ae01cc6ef8e131b0e0a3c42d8101909a37b2039ce130b460d1c012882d02021edc708849d050a0c7c6f685c9207a1b947074049808a01246758073008a0a2c6688d0319623f441bb8d0109761394234801f08de2e6430887ae86ef0694147860907521bec13887f115010a2e2d18045068e009441681010f6e340424e8285063e2a0481e86e519fd01ce022804908fe00944168d01093e33fc30181d919d601cc3e488431939012602280490516235c1bb884d0a7a) (ReplayFast.packedGroup 6 0x1d3c21287c909560d8431c85a506920a8c2ab87d30b751af62e486c68d632f0c1c7859b06920a8c6e686bd0d62016461f47c9805a1d3c6de802d0e9e179a212c4e30e9e1f2421287d1032e39c414d882d0efe09ac0038be30fd309c433ec67d19c5065e07f81968fa3244c0c68e70884b138c3a787c90c720d840cb8da709c61d3c3e4863906c2065c2d28349054612ac1a6838d060a1e920cbc5a500ca08cc4dc81eb03d2065c0cf816b0e46338a0f4c23300ca27040f485a50526022421289a88f9300b43ab8e5e8f8718146e6474f8f860d8427187c50e9e1f4423986070f92172478247c98fa211cc0728dd705361dfc13587c917911f4607287d10c1a172403184528e9f03942cd84a30c161fa423980e31a4617242b0879d1db21e241e888170e9e401a3f4c60b094603943e887d38b9205623e8c5a506920a8c6ea47c984e2281a3e2c75712051f0e07280e3005a34623dfc02d0b4a0d241518dbe8f772efc2788c3a8f5f038c6ae47ad90ee2ef2366c60d0d991e2e303860b1d211b566448603190d0ae660386051805041614d8a1b093a041c07d81050daa0ae444b471f97c6399c202871f1a991e1e30285970f0b18542be46918956154a28bc5c90b96372a209c4130d210cd64898b5504e20cd430685168ef3039426446918d2239aa19ac0e51776165c19a46518ef2171c3284779980217245f0477199da0394656475784661ea23a6c2a31d4d1c662ca8e6289c7138c32488fa89c7039432484e283c7038c618418d831a001c7bc823305aa40fc0f188a68e07152472f46fd8b2e0e3444a44e58ec21db427246f58d9e0e7c2e48e1288af1d843b6838d08ae40ca372cd711a960d3c61446b38766172c1c343e180c60f82358c1af206a1c0c7f446498b4a10d2021c0431f190c7e3588587063d0ce600b8589067118f61f48ee489bf1284729442f9d6a3a743dd8dca87ef169404f43b58b2e165474d42018eae27fa079c62f022203cc100823d0b4a27a44bf8913086a0a5c37b819f04b61acc1da8e5f1ce239546d38e6f071a12ac32189b51fd10ed607989e9052e08f42d2897f0dee1acc489807904b60a1410083f71d2e3a841da8e9e87ef03cc2d28435122627a4142897f04b601e414b823d0dee1acc372819f00420fdc2178e8d1b9e3ab475b838d099e30140dc89a51aea09c423e863c899f165c26f86e8885f03cc2d2891313d20a144bf825b00f20a5c11e86f70d661b9401083f7033e166c37884ab099e06e44d2827102da1c6c3e5842f0c91133e07985a513d20a144bf825b00f20a5c11e86f70d661bc448986e5004232ec2ff85f30802133c38c87628de337141da8dcc8dcb383470b83b51c291af61c6882b035e1ec47f4442f81c21b2a100c20101e615247bc823d0b4a27a44bf86f70d66096c010882d085e18b60728dc0885f27a4142807901ca36ec6df83b58b96089a100c20101e600847bc882d047a16944f4897f076a1bdc35e860b0d6625fc0cf89e9050a166c25186490f923c6c66986b313d20a1411e897f0c5a10bc13080b708021bc21dac021105a03cc2d2897f033e27a403c823d1ef2080437a84350dee1acc3a683b50dca172c37e46e59b923a1c3728eb08dfb165c3cf8f1b0df91d364f482850c16166c25186490f921c6678d897f033e1bf60b68271113d1bde2f884550a411bd612d897e8de3166c25186490fa23b6445646e588e61e2a22cc57517c10c1e1c68306876b181c0728dd28403282410f85a501e601e4489897f086a096c0728d871b1a360c6c585cb0c16080212dc8730b0e1a9c2ff825a83cb182c0f242018b361584100875f08ba0ed422c447788de00ac45c84771aad1b363058e948d7b03946d5462781ca37222d8cbe1113639aa1bdc5c9122d0d3e2e4862681e7044431780f30bd603cc297433f81ca370a093c0e51a4103ce0798903120903ce010882d0b4a03cc837823d00b623744f48021067e01e4093829710d60d3c20b837b0b6216ec0708d7505c635622d8cdb310323c1225acdc51d062284756434f91c2039425a84ed01c634841a78d1681e70084416897f033e0ba403c86bd082e16c407980e10b7635d46ac889b175d03ce2e78dd11b9e34745e18db30b3604ec1c7879f0dda03ca2d8c41712fe067c7e688e90b6216ec0708d75175e182437445b18b9e373c2cd85b08d7b0ba403c88e101ca173c07186e91741199e0708dc48c37038c309c0e51a45011e065800f008d184630880e50bcd184668c80e31b7917ae6de85e781c2358a2dbc0e11ae916c66d3886d187d15960718d1e86f720b43db829705260dec2abc4650bce181475d45478c16186a29ec0e10b9d01e67f085a500f102d62c680b480f3017c210823d00f20532297c0e50a47038c68c451d906a355228bc0e51b5902d6246836280f3008405a8079033114462c5811d0bbd13ce01f80e11b09055e17b815689e3007442344e5871a16dc81944db80761c643b6888686df1db43bc876106dd12161c785d688970f64777444389da0d3a207c62518910e96306860b1c3d06160c284c50a8e04aa190c0e306410e6e0108f988667181c3068e1c84d30b3413442e985d20cca190c0e51a210ba6071839a82030fa41188443064101d603a82e902020e942074433835221621d2c5c9074909ee2c3827a80eb01d4174431f863e)) (q (ReplayFast.packedGroup 6 0x1d5c02e819311ae022c0cd815f080a1ef441c8ed909d611ac2378a1b020a00d445780a701f204ec3398e7682bf06343ab805d0326235c2d2808b1cda394c73585b10c1200742b3815e833716940cd87bd0d463b6c3aa8411124d066e7368e6b0d8e0e445f0801d031e1edc3468e68831b1d5c02e819311ae169404585770af6104c2558673070e154c32e8651003a159c3db82850f4210140afc0e10dc9043e3b2801d113a1e3a082ce590276396a07cc6030b7903de30485bc814f319c2b38be48117017401f808b014e2d543bf8271177e19cc3248dbf1b5e281c23e8d18814f022c02e803f014e368c6e086491b5e03dc6dd85cb11b630ec3398dbf0c0616543cf830b0ace2efa07bc03f1b82043c6e186090b921efc2ca879f06f60c2c3dd40a78b4a00fc0c680ff0466370c6e080f702ca18246dd81f90b8e30ec32489291b5d022e02e803f0116057c1a680a716aa2b14416829b0efe09c4070867320e20a0c5d58397035e21241ef80f91255029e01f80e11acd022e02e808b02be04142e588db014e18240ccc34b007e16940cb856701c216140cc8fdd0b2a25020ccc03f1755065e0528584814f041446d85cb11ae18e42d2803f06961d34301856f0f3e0c2c053410591ae18e401f81970b8e18243ab86731cc21c643cf887b061604120cbc03f0eae39920afc05d007e03843248d54814f00fc053408b80ba235c31c803f02be064c74e86090eae408c72e86731d320ed43cf837b0616022a0b2c8490bd9057e02e803f0326192473d40f78b4a03dc0f481a6821f0fdc01f850113ee41d435f87b4820b00fc62f856717bd029e5fc856718f9022e63a856717e50176087808b1966043c0cb808b19fa138c02e8d09014e041468380ff19c220b43bf800917360e3c51584cf1a0904162e382e2814f022c0878cf5004a20b4045810f19ea16ac1a3805d032e33f40af8d0680bb043c0cb808b19fa138c02e8cf50b4a244c0c68d0719c212ac2e581590c063414439825b054608ac004819880bb043c0cb808b19fa138c2d58025031a338402e8c17207a09cc3f68b4b1196341a045c10f032e05940cd808b014e373c07f8dc51ba2369c416877f00122f0c5158dcd0c0a1ba2053c08b0336043c4898dce8117066c0b2836b021e065c271819d0b4a06ac0d681b90536029c5aa882d0efe09bc13884670012073c1518f650dae165c15d8001080a04144448855057207ac05289cf07a2093c111808a839f03fc38f41b9821e066c2db41ad882e171c07f8eba835716947578ead01fe105c416877f00122fec15187871d5506760cd810f122616da0cdc165021e065c271819b033a37142028757082e18e42e782f8833b066c0b2859b021e065c271818d1b4e37142e58405033a373430182f8833b10142d28f7910e60cc419b81b917860e3c177880a833705942cd810f032e12ac0cd819d0f7a038476c8757082e04ec6bb419d8336059431c810f032e138c1a689ed0eae105c25a419b82ca12ac2d2859b021e06340d587bd01c21d8c78d889f05ae09c40b6819f033620e4275883f0d3208ac35f8199000e22ca0cdc5cb1a99059608785eb021e05940cd87ed1b9d066e012882d0b6d059608781651b7a0d1c2d582a3032e043c0cd81651b8a06742718197021e105c2328dcd0b2a1e7c4218d1c833b0094087903f042237446e6819f050a171c0e74165821e179c0d5819b068e16ac0afc2a3035a043c0cb8165082e00941a384e301c2057c1d689091ae609541cb86a482bf119401284e300ba043c0cb8417014a321c012863902be067432e879f04861e541e884d10bf217a44e885be835b043c0b288028357043c0cb88e48337043c0cb83191b7a371433885ab031a369c57285cb207a091c0cd86030b2a08740ce84f90cba0a1476a82150fea1bc40e785390a660c040d581ad03da0cb218cc197021e239418c85e70b4a138c012805d1696066c0528293113e0cd481e8282866b015444f814105ee3e9455e8b0886330634401410f96ea138c260810f080a0cd42e58318866b130408780e5069e1dfc48980ff20360cd21a7c0e5069e114a087c4c1032e141c14d877f04d609c448980e51b962f0430680e3021d141e1a781970c4d130627180e509820a6c3bf882d04d600240128271177e28ac2b88a0689830d3c07280e31a41114e3ab8daa869f1d5c1a78453098213c62e58902869f039429185a5068e0a8c271834f01ca1f14229856508e6172c01285a50c36182c2ca87131ff5114e0cb88e0884b0a8c077434f81ca148c07285a50eae138c0cb834d068e00940ec889f04e2240c1a7805d0b9602941d6842501c60a8c40c87291a3d10961a38ba1054611d401b8bc4869f038c68d419789c61d3c2d2802d069e33d40cb8d0705361dfc3db826b1736001c3f44197805a33d40cb8ce1071a32cc28386bd1a11065e0c68196869f1d3c27184250f920d3c22984f10efe373a278c3610b4a0d241518dcf053637445e18dcd0f6e17242cb8605000e0cba229c74f069e114c3bf85b688a7138c3a784250f920d3c2d2834905460d842d284f105361edc135800704e216ec2e484530cfa0ae22ddc67d180d13c675d8c050b2e155c2e48784869f1f2421285a50e9e18e42cd83610b761ac400e84f10b9e37441a78c3e8d6316ec271874f0f92169435845bb89c6) (ReplayFast.packedGroup 6 0x1ae475b439f81ca0e7a1fbc601171d0cfe2e4833e878700b472f43b590561caa1cfc02d1b450e5e27685c90fde108c3a9857d083a3bc43c480e50fc6401c37d863f081101fe1cb87e1093a1d6c03f846c872f19543a141a7834e1f3a1c3c3d91592040a097c12f025a016c55e436f82c639c211bc237166d0db62c98f0086bf399c7768cfc86bb0f64052434f8b42243a19ac59f042a08fc1168f290112067c4f1406b8b220fec1078b3d1406177c03581c6865b16442cf875286332f8473586b91b490c0663e860518f109ce180827286171f0c6e843018c1a181c75942f18b3e0e12171c72302db06940b641e78e2a3d0c79087a8830f01843d482d3042a079c0c381eb126d0b860728bc882db05b43428748851716340ba42739d5e1814755425b9a0a1814684425599ea1664776424f9eca385a123cea31ba2157c75d40bd8306167405e8e08848718143068e14845716742cf8e62835f171c0d74223836a0bc20cdc28b0335036606c8448843b165c38c4211807e27da0fcc0531f9d03be35980ee83db00fc83a41e98b6601420ebc5db0aad011e00d80468093003c02441d181e637820e7c62f004903ce0798024839715141af40f78b3a1fe2028c0f700a106e627685c90c1a1c543a884230dba1cdc1e141af8c1a0db20d6c65d0c3e03b430e40f7864203dc49041998436134a0acc58d03a1043e2cf870881ef03dc01f80ff89e634aa07bc0f7076600fc012807481ef213407b8025112203fc05e810511ae1bd405f810f0b79041601f807481ff02f46ec8ddf0b961a8c07f40f7820a00fc07b884d1bd5041646b8025033200941a581590b2e3d9401f81051c023e2430285bd00e906ae1d98074820b009401f810500e9069e7a184e4834327f46254159804a05640ccc84d007e1b3c03a4159804a02f407b803f00ea16f4426810f9bea18246f940f7804a03dc2d0803f069628ac0878ddd1c0e16640ac8e0b02cb0d2c27041598b92181445a410f81ee0d2c7b285a1007e165c087866b0d76143c24e84b3080210fc1ba85f10ece085476a80750b9620e431888c6821f0d2c07b8f650b2e00fc03a85cb017e16f46f38605034103de01f80f71c12043c46b8e0a821f00fc6ee859d0b9200ec3fc807481ff02f42e580bf0b7a37943018de281ef02f401f8075080a172c05f86fd1bb502fe2e5840509b502f62cf859b1bc9022e0728e0c804b192401240418ac212ac1c88a16806b10f470f86051c35009601a808b0082331401f8cc1004a332465384ab0eae32fc46b819319961bd4170408b808200d405e805d011602f401a803f079502f60128041006a02f46fd8d83017e37fc2cd88d7032638046fc883b01ed02f601a8025008202f46c48d8d0b36235c3ab81931b1e361c37a80f6817b00d4012808b017a02fe46b875703261bd46fa8df30e6637b205ec8d7017a10140e5819311ae1bd437e40bd8326072c37a8e1105c6384a045c03500822472012c025006a014665380e119250096020803500a2009402ecd89007e3612012c051006a20b401283ca80a30a6c0208035122603fc0288d891b06363c6c0882d0efe09bc0c985c9000e00045db82bb1b0e0e3c202836f0dde1b7446381d5042a07ac163819f005e02f405f8c330f46021a028c0350c8a00d407f8913008201446f78193073e04146f64051806a010402885cb080a1bf448e405180a2064c48e4041864200d602e804116aa0a6c314804100ba12cc5aa84670ab212e4049849d011600d414d826f0332043c3bf891301fe064c54082bb04e216a4562834b02b228ac2fe9061031a13ac1418165042a075c39a872f1e123c6c1df8fbd02dd06763028cf6821f03fc5aa82710efe0a6c01f8629093a043a0ccc0410b5210d20acc5751731043e66e8575172903e666e87f71729010601a805d007e192446b81930eae2a040878041196232b46578cb71972236c2cd86091822121407c404180ba00d432488d70eae043c2d2819306961c140ac8d0111b6306c1518393008105660cc8757150212ac0ac8673072506663ab8a81007e33e4679819d11b60662087c193150200fc66d8cdd19ca043c66f859b090a21ec5ca85671825067667c860919f501060208584821f33943048ce681f3159c5c740a78c120dea01ac05d0116169401a80a716aa2b1414d877f032609c4233826f057619243398629093a0634275828302ca08542b480f90aea2f0207cc91301f2075c07087350c2a2eb207cc5c920ad029e01a805d0116235c0c9864901f219cc03d85970a2e029a07cc64900ba235c01a808b0b2e19cc08785cb080a16f407c86fd04b103e62de840501f2182437e8e92821f19cc0c981cb021e104c743819b0861043e1a585a50b0a19cc0c984ab0516043c769857d0f3e3b5476c8f1b168a1f040528567071a3a142a98bea821f072c2d2803f0696172441d8425085e154c3b4810f1801066e75886051d69057e1ae84b0820b101437e40a78b7a15f42f28db0806b017401a829b16aa029c324805d006a0a6c0458b5512261dfc07f8193020a119c138815f0ce606342758597107106362ac83ee82bf03fc3bf8458820b09c43288575014f1274314403580ba022c46b81930eae00d46d68dab099236942cd80f6806b1d5c02e81930116063401a84ab1cd6101432486fd1cb100d60458597031a)))) (q (q (q (ReplayFast.packedGroup 6 0x74e091804f03a600641a281d71ac607cc0518c9e83af074c02780e11b7a00642c88345009e028c34141d3809e06b609981639aee18146b94153809e2412091c73b024504ce070830a824700640148123026623cc0718133809e2414091c019068a058c099804f02c6054c0d6827303a6114c09141d3809e058c0a980e3035b09cc2cf80190b22102c48d835e82a7058c00c804f068a16440d68153065a172c2cf891b01c632942768f651e32328c3ee83c6835b00642c88345009e054c19681ad0266327a0d6c019068a04cc00c804f068a16440a9832d0b96167c6848c1715222a346828f65086e341c3a8879f1daa1eac3b28795035a1a7434f81d703d607540e9867f0cf2085c78c8f0f0c86089c1ea84030511075e2c8899d0b823cf20b1c1d702c6234c07181d782c6061602788e882c7058c0718185038b039468f41858b22058c071834501ca3d945d084331a41058e2c88345009e058c5d78f651aea1ae468e416381c2013c1a2859102a6172c2cf8755068a24247b287731b9d054e7b281d6827300642c881088247167c00c85911dda3d7a084c59f0fbe1bfa03fca2114520da2027c04f040e04b403f82d302461c34187824b011207dc0f0810902a504b616b8aa30a0a3cec42f8a2102c501fe0c9812d00fe00fc811812106da0a0413682cd0576081c0278489026a00a400188111dba00fc0c1878d053a1b8c158827b20a241ec0f5846f030a11b4275851d038a04e41ec831886db0d2c1b6838682e7162c0b94387807e069c01f804f090a1e3425886d90afa3c243af803f070e0c6661380e11875069e0d38d64845735a40708dc2838b39ec6b08bf3138e36ea0d3c0e11b7d01fe03f812d8032081c0278591040a28842c88019040a1b4409f82790906121c0148207007e0d2c0ed8f0101120c3c166812d09fa024c06483f30389058e02d839880ff064c103804f0b3e01fc0b1822b0772122409a802900061aa4140826d1dba0a14408803f06960fbc158827b063241ec0c2846f08da13ac1ff81a70ca2069c2948b7e87ff39646d086b917b90ee60778e571cd2319423d83d9096d08ae03f8163113236a40708d4e82c708ac0b183b90b92114c2e590588773122410382810696013c13682cd07de212482881eb050209b415d81d50dba1392115c163087a163c408878d04560ee21f7c58f011204742ff90510a22095c1ff85250aba11c42fa422b855e13ec304826482c701fc077878d099e12d40c640d981c2371a03fc1930b16183c2cf834b1eca3c0403f847b01b210c4224841308fa2034112875d0ca21eac008894281b3167c21e8e591ca61d542de877319b60fd45ee407f8b160d2c7b2804f07de01fc0c685c90826172c0b18dca80ff183c2bd80d9033608ac23e83d900fd0fbe1a5858b1eca183c21e837707dd0fd600888ce87df0d2c780858b1eca167c28383b90022233c3c943b98b3e1d541a58f65055e13ec3b980e117790dde30784da84cb03846dc422b8c0a180c647420784fa23b20edc2070bf502de04480df047e02da0e2c36512b241720dec47d0c0a1e720ddc46f038906362cf843082e7022408e837681cf100405cc22d04ca02da027c183002a0154426804f0b2208141fc86d1090609f413c806b09660c3c166813109fa0e8c1fa8092809f0054014817301ce00fc05c804f0456138423d85030b162cf457f819f037a09f409b84b3059a09bc14286fb084a408c0778163082505ce16b815b9546141479d8f9f1f721e4205cc01501ce00a401f83ab167a067c3c6822b08f602e48118da30e16398a05cc015005200fc3c680e708f608ac59e819f0756056c2128651087a02e4209415b81ce1d5437584311a8e2f747cd8da0826f394472c8da102b6395a090cd4901c2368a073c3ab0b320054014803f0696039c0c6862500aa0eb41dc83ef09d614140278b3d15fe083c0cf81bb037a00cc13e8089010e0b341e8826f050a06243958f431db23c24497819b024210bc2e48714824320ec37d404f802a00a41a5862507720fbc02a803f20a641dc14c8137024209b413e84b3011205cc069808703b6013a090c2c102420224069879885330a64249450f99de187c67844d18b163d920edc34303b50636073801500520d2c268816500aa3cbc55185050afe3d947dc8b6b0319141e05f88c3116913ee5d48d170d723572271c4e301c236d43028db889f32ed43028bb089e72f243028bc489c7357c3028d5a89c311ac7dc821089b7180c12c44d18b16005401486d104fa09e426881370bf60222268c0150da209e40c1832b038e2cf2267caef1b690e4e1c98b8d19d10e4e67483930c022e5a073c0150b220814368848304fa09e439d84cf0966139c1fc84fb01ce0e8c1fa44cf830601ae00a806a8983302c3048c08896b12d406c44b98c06181460644b581c201ea259c089026e0dda258c6030c0a3aa2249c2cd04dd121601f851c88cf3bb464f44639eca35ba20fc1a908c50ebe6b68ca1065a3592042c3e9010a1e6c1b483af083e0bea078c3e901e102a600c80a88297000c0a540c38186124a229c5c90b9635c2224cd530b8e352a0cec19d19f510fe72d86051cad0de63aa87951e863b6c1bc443d8a3620ec7294425a0360eac20ed00b1b49104601f82d91b810ace16582b286df397c737836f1b4d102674f8c031b9a) (ReplayFast.packedGroup 6 0x6ce07181b3174d06ee30586748367353c6a484331aa106be683841f1a09062e6b9841f1ae900be017818583fa0d020bac58b03fa0044113818104fa05cc165823682a7038c08641198ad6046208dc8bf1ed2046c1b44123855a09aa01dc71506f21e7a017c03b01c600ec01788f28077054c017c03b075600ba086c6070c1a35ea042c59d0b3e39fa017c03b005a00ba01cc60d0c3500be01780390c2600e408680850502163c105802f007618342e48029000600441368175016e142c0918c9b081a3262091c06f029a10841e7812507ca3df2086c845010b00ec0168039021a0214008802f007618cc309860d0b9216643f788b51de2326464d87e71941044e3038d0c821b013c042801100760f840088068810b00ec016802f0072021401d844111fe006408680e51a42347c3ec8ba0810b021430d802e810b162c04286d081e30d947c18368810b162c04240b78b3a12ba042c039007605d4017804f010a02dc2cc85c90c1a3bb41c98ca31146326205bc2e7092e05d413c866904fa01bc0a68421022e130c28c84e903b60f9419e8541016d0216042803a8073038c017c03b005a00bc4088039009e00bc01d8c07009e3a8c2cc80291dba000c00c828501e23a3a01cc039005a00ea01cc02f1022013c01d802f0b1e0a042cc80390b9200a40018edd0a160a142e48175022610345fa8cf5029a0f4410041138c12301475080f1876a1f3a01cc02f009e00e44228d58807300bc0278029003223e2017c03b005a013c01d802f0c42013c2cc80110b9200e40b18633116a327a01cc5c90b320a240088633009e22d4089402f809e00ec01c8063005e35dc0b18baf1ac617242cf832e805f013c01c803b0bc2013c1d981670b9203c401786051eed03c60278133024617ac031804f0b9203c2091c59d0b3e0e9a078c32f121100be2cc81f70e2a300c74f86ef1f3600ba01cc03b009e018c01c80f11ab1028e03180f08073013c01d806301e223e2017c59f0eaa1e9c38a8f430afa1bb476c83910352134c3b989b703661f3c42783710b8a00c40178219087214c41548407052200e43c1403b8076240c0a9803b809e00ec05188d31ad5028e01d80e303a500ee01d81230146062c0d78edd050a00a40088015037630c40c28bb48377172c140826d057600a430684ed01ca06f41ec90410ede1dd477887370d121a6c0dd8358837b005460f41af8316407c0278c2b07b200a40088edd09762eba0c5c04f021a3562051c0e30076407c051418587b2062a051c0a3007600a4070804f00223b74142818503d641440cf859903121cac3af8bc304ba30fa0c2c04f00223b74140826d05760a142e581d50e623b1c3e78bc28147038c09181d68077028c47081af030a028c0de80e3038a005477f80e30b32181c2e58715029200ec65241498c0e172c2be87890e2a11cc2768423200e0394200849d1ff60e241bf838102920fda0dec1af030a028c09180e3009e1b8400a8347037a20945d441bd8b96134c10d8eff193106be05182170146172c0d780e3038a11cc0728c1f0a5213b430d41af8146048c2ad41858146048c0278185035e09cc0e381bd1ac235b4229859f0f01071e09180a3030a23c40d7c0150ab6038c0d78d651ad2181c2c58b3d15fe067c1388599072d06be0c1859f035e35ec2c58b3d15fe09f413c81db038e022438481f3194106be2cf81af0c2507ce02980cb003608fc0f941858146048c0c2821791a606f607180a2830b172c2ad80e3030a35946168d7b0b3e183411741858c0e06146b48c310b3e08ba0c2c47309da14a4613859f035d028e0de8185002a013c20580a302c6166438a8f431dfe015464f870103662eba051c123037a061402780a30ccd074e02786668147074c027840b068e209402781830572085c23e80a30b321802051c015068e013c2cc858b0ea6028c5cd42b9857211f417c4185830a013c6b982f981c237320c2c1850246013c0de840b05f10c2e1ec890085f3013c1a381d305f230ac0b183d90b3208045d780110146162c23342f9809e11f417c8011026616640278ffb0f3a0e241ae83d91dda129c60b42f988fa0ae42cc879d07b218045c242b98572271c18541d3809e23ea0dec04f0816048c0e981bd1d063a5c1398eab1ad611f47b641bd809e102c0de8d631ab2058c2cf87550f4e15f476c87151e861bbc00a8067009e0e3417c80c50d9210045d78c9f00a6006c78a8f6f066a089e13c8a00837b013c20581bd1d3e013c1138e8a8513013c09942278b3e013c1c6822702663bbc17c8ffb07a210148078498844f060c10bc1671eee2cf457f81db1dbd06f62cc804f0816075c02782170bc2005430281bd0cc60f44778880d0b16083c19d8254842f11f40fb86050572271c6e841f788fa13347fd41f3829e02c20e9c04f03a623a20ebc04f11f1074e02781230816075c2cc81d31d463a3c75c847d071a03841858ffa83af358c6158d5902c6112a0e9c04f03a63a2c74f8c8707b204cc77741d38b32013c3318ef111f206f440683d918ed048e0e981231205074e0a98123803200a4027812303e609cc0e9861b0b32172407181d683e7048c0e9859901c6186c30685cb03af00642c8834501ca028c7768c908247048c29781d3803200a402788e9009e16441a281d30b3a075c07081e19eca35d20ebcf651b9d)) (q (ReplayFast.packedGroup 6 0x21f401c40b5868a189441e8611016a2ebc6ba8d1d03461cfc2af40b5816a242407086e91b8902d643e853c814f246c30880a7016a23f443e85470b3e000c0c180e505a221b205ac0e3014f246c308859f120e07bc4848919034621f42e78fe701c20a3c6ba4085806e014a035c0030641014e00182e8809f090c1998e18806f014c01b804f00d621f4042834b014e189405a8e811cfe127c5f440b58696029c31280b500d5029e035887d010a3ce415780a702c102d643e808509f602d4132860901a902d60708db68127006c04980d1056d013e027810110fa02f439c8a31122a14ec275849d0462163424581830b321fac34d82fd0d5e1314354834309b209ec361904d011202d431a82bb024a0f4413880b90802039c48c8c3b075231ea073c37507761d9c76a8f5d03be1a2464240bd90fa28c448a853b09d61274118858d09161ce40c187eb05fa1abc262827b0d520d0c26c904d0d86022405a8635057604941e882710172215420080bd01af31f43048c7a817b15e41ba83bb1db2321409d8c82809f000c3838451009e000c05e8a31122a14ec275849d046216342458739030601d43f582fd098a1aa41a184d9209a1b0c05a8635024a0f4436280e7077502ce70486091c15014e01b80530696035c31280b310fa02dc04287150e4624646378b9f1849035e059808510fa02dc00181830cc220cc37d8bef051e2ef206ac83308fd02de12c8377093502ce04280031bfe37dc6fe86030eaa19743e580b3163a191a059c003051e360a029c03700a502362588ea70c123a9203dc5930869014e029808d0006235c03d408d923602cc00188d7011a014a059c59d0b3e2fda046c0b30e2a1c8c0468ba1173e2f12046c0e1011a2eaa059c4b9098101ee059807b106616741a940b382be20cc07080b6811b2ecc4688bb080a7000c46b891b08a2000c05e808d009e000c01a80530166107c6c640b38006060c07081290006038437d828f1a650236001808c8107000c1d9818300e900de00188d7006d01761a582be808b30b43028c30806f0d2c515803711220174022800f010501161a58f65014a133c022816080bb2244035404f87960172021c04f076100de021834b0b4228ac21a8625006e020e271886908fd01ae0018b0e80a7000c55c404f8c0a2ae2021c5a1086a0d2c7b280a51456094402140458c0a2462021c0030306198401b81ef105e0aec01dc26f050a3f6201bc0031bee37f47008bcd0b32181401d403380aa032c00d8429016500be23c84ac802b00bc00a8b3d041e0fec0218746805f083c455806a800f038c67a400580a6020a001c02f0b16254c00182d50ac607f459b826f169a0ab40ff400380060d840174003805e162c0018007000a00dc59e819f009e07640ea8032800f162c0018227005e07540ec8005006e013c0c182071f5e0b5c08d817306260c5c18a88d9000e035c0cf8033826e240c1b74005805e162c0018227040e05cc27384ff05ae3ebc18b8695062600440ec8033005e000c0ea858b0b32011416b8227040e05cc7d783170d2a1a6c44f827106260a1400880370306046c0e2800701ae067c0c487250f2e00142cc878b0a1e038c3a98d56808b000c01b802f0b16089c103817309ce13fc16b8faf062e1a54189801103b20114019cb3d041e01540f980d5085617d42fb85d10b063e3401983ac808b00bc2c5804f044e081c0b9818303aa011416b8faf062e1a5434d84e709d6227c1388313050a046c0e2800711f6035c0cf81890e4a1e5c0758ead0c3e3aaa075c1890e563c242e581030daa1bea06bc0111e7a21c408540058c4603942b24003805e00142c581d9000600dc02781c68007000c0178b3d03062bfc76f85ff04ae144c195827903060a747d74003805e001406b80030306071206bc0eb005e001401b80d708ee038c0de8d5681af00bc00280f10b9600bc002818b0cd23ebc0c1811b05ae162c0ec803705ce166402784970986045c47b84e906561b04273832901ae1a5427584f709fe05f404985d90ba615b422740f181c606ea075c04f005e00142c581d91f5e0a1407581d71d2d03ae017889f04e2060c002811b009e162c0ec80370b9603ac12a8909033206ba075c04f0d9603842548909103210243208dce800b162c7b285a10d760014350818b023a0d3c0be8ac10ded00de017858b009e006401b83e901e2062c49886ab09ce0474248403781d600dc0e9802f0b16013c0ec81b31ce239bc72f8be30722260428a4037806e03ae03f802e806f162c0ec803701d6172c41380eb0b9615ec0c1802f03a601ac08d83450b16076401b801901ca038c5d083af0866118a08dc05b038903ae01781d3086a164c01b8faf050a039407181bb1742060c18d86fa806f00bc01b807f8b16089c0ec80191e0605cc16786c109ce09bc34a83131262032448d84ff08560e8c2fa85d106c900de027818300d600bc2c581d903a60064781807f031619a41c18271023604e474b8e9f1ac63a842e580370cba03a4075888e831709e4263826a827300bc02781d31f5e0a140eb85cb027203840c5890883af3ab4755852d17f504e60c1806b005e013c2e58139038a016c65941d58b16089c78186a102e5074e1a284d0838f0c140d98e711cde2f8c1128e54838b3c0c7d7889f05ae236413c905e837b2eb46b682251add) (ReplayFast.packedGroup 6 0xa8c022402380d6012c0298023007220cc1a386250a3d008e025805300d601c43158023094e0e242be875f007e20cc5d7895f0179008e43e803f0c42129c48f84d70712109c011834d203a3c4c10a86090c0a21f401f83470e961c9405e9045058602fa029c04b00d601c4053838510fa014a053c071009600b4025802300d600fc48380f10b46220c474405381ca116c3068c4501e2014c3af83591b960f4453b407180d6012c03880c70ab6029c442803901ca038c06a80030425035638a872301c621f4794816b043607340168ca5193a168c0dc40c7809601ac03888a9018e07bc07387d6818f22a406d409185463062038c04b00d6024403880a7803e0d1c1d640918b4621f401f83470306029c4548bed1472068c0488f28814f01c4442803f1ab20384143407180e2029c2d1887d007e241c150891919da056402240bd8b4600fc1a382a31805029e01f85a310fa0d1c2538071073a31b448c809185461b82038c071007e068c048890680e300fc484406b8b32013e035804b007e000c02883470b46129c1c4804f00e237ec2be875f1a5e257c1518e1480e3012c0018051094e0e242d1803f068e0e745e881a9054638543528589049d013e2d183470546000c01f8923009d012e2cc804b070a00bc00183cb1b09012e0178611005e012c038887d014e182411540a7814e03842c38410814f183c1a588c480e321f4053404b805e000c07f4043973622ec5c2402f808600bc178404584b61834089402f800e010c022802f10a201c402583610b3e02f437f80c70c1a32941fe8cb8818f0d841a48d090c1228ac68340bd80b2167c24a4071800e0114021802f10a20d2431280710e421cac05e81a307d502f61b089090c1a0b82038c8510692189402c83610b3e035441589090c1a2ed2025c361017e0d84025402f800e010c02280c710a2036405e86090c1a07bc07886f300e21d7c76c859f071a21e446087431fb20dc41ab83db07ba327c5488531020e00ba06cc85106c203aa063c0c701d21c843d880f1034a0c9405280d881e31cd439087c081d3167c07440eb81d630ac3068c3081d703840718c3e81ab0354071890881d3017c24a40c786c2064c0634045808a23840228043000e2144474405387b21182022c0430b3e0e14003804300a60e340d285cd034a0e34022887d10a2161c1a68003030635dc3048d7503c221e4460882107a20f6464f8c2b01d2012419d81eb041207043fe868712dd03a6001818303860b9c3fd4053800e010c428805310fa167c4608879071a06941e983d7064a0e541ab80e301c203b46848a91151a3c94304871b1db61d0c349837081b3167c1c681a51e4a17141ab82711fe9014e071885100a503560d1838f064a0d5c07480ed07c5014e2cf838d034a0c941ab805301c203a40768f2507be1c6c76d8ec706e21d2c20082151e2a2f0a029c30b10f10116022805305e1031e02580be80a721f402940bf821a058a025c0e3026501162cf843110fa12d42cf80bf10fa0114025877a808b236c1a5887d018e011431284dd09f1031e46d834b10fa03841f3862509ba13ca029c15310fa06b2021c0070086000c06388d700a5031e029818d00a6161c00182d90cde18241d84043800e010c02940b983ca249470b40438b3e10c400188d7008502161d28ffc8077086c4e581691e51001e01b80c7000e00ec00188c100a100ee0c98770800f031c001803700a223040428c9b000e021405c818302023e9c01d8cf68173000c028887d010a04040ce4085832602e404240d19e3605b205cc00300a221f405c800300a221f4306860904b60a2c68340c7806e005c001805111821e4a042c59f00060e140284017806e005c308876b010a01ec45a40858006014443e85790a1609c40428739014f08ac30281a6810b086c2bc88b110fa031c0f78b83031e0c0201dc00300a2326c38a8723173d005e01b803b002e111c2d740178006014443e8085017a005c05c80a701c63abc2c48108814f35dc08680a71ae102f62cf800300a221f405c850b04e2031c0f781e3191502e65ae8d08814f1634084408580060144460860d1d7d00ee01d8085002e162410287390e8e0e242cf857d1db22d8c24e858907f20fec2c4800300a221f4047c2fb0bfa0f32042c03b0b3e021445a800300a221f448c8c1c810b00ec2cf88b50076000c028859f06f6303c0708c108077167c001805110fa00ec39c804b0ef602fc2d3404b8b3e1814042804b017e036201dc08f00060144460800300a221f401d8c1c811f16241a28609000601447b288c10006014401d8c1a810b1fcc025c59f1ada02fc6504037806e029c042843b009623ec1a4859f011e03540338625017a21f43068b53169e36e41268bf0809723ec47888fb0096130c252887d0d9a034407586250092201c2768e95017236e2024c04900661422075c87d0d9a039448c8c3881a303943d68db6809723ec47888fb01aa039c075826f050a012c06840eb81a2167c15d85a110fa03ac0dc8db881d70aec2cf8ed713660a9a073c87d0a7d035643e853f0b3e039461c837b1b7103462cf80bd9066242a05cc28f0097167c3aa86fb1db63b1c0cf893f009608541c4863a816b0a14666403b83de00ec15d81df0e5e3c6c7a840a7806e224404280a7016a0d14312852f0a3e038c43b81268073))) (q (q (ReplayFast.packedGroup 6 0x168400d80450b2615fc00c80e51dfa046c654404f81c6350a022c0190c16181c0148e4a802f169400b804380da34fa01bc01300d1005e01b80bf002d00de00b8361006e35dc068884d1a9900de00b801b012e0d8401b8c8b109a0d8473982a10d16342201bc0d1109a23d200bc0030b42005c70b887d1d7603444268e70802f000c2c9801700be13d4027884d1bdd005e2d1801b069a168443e884d082e005c7fb8e731cce0b8c07b401b8086000c00d80371bf621f474780d1109a395201bc01b0086014c01b887d06b500de2d18043003621340018051008a37a42e5803680a7010c00d884d01a21b6a022c01b0086000c0628df8803701142d08043003621f42bd85a3009621347fb40458036010c0d2887d0b42168c03080450b2615fc029805700b2105c4378919071a397a02cc05310fa164c0f380ad00b20212056cea30b8e3a5a042c7b30ec206942c9838d10fe0d5c2e28ead08de1ffc38d80c680b3069439182ea80af21342d085a3008a010c030801b00a6069443e8057071a0164068824680b30e340d285931ce20164792872d0e35016659980dd0c1e09c402c872b016901661c68ed90ebe1d0c1c583090c2e0d5c298842d07ba03b4172405790fa02f4751405390fa014c7508ea318ee034472f80570c6e03dc18f8e9680a7069443e85930afe0e344378059191603442e38c6300a631fa02cc38d034a164c04280590d021c847db888102d502161c681a510fa164c20b8057204a18dc237876d0ec21ecc35a85c5018e3ab43ff871a8037018402180030b42160c02880ad00be021400d840e80bf000c491401b8086000c03080510b4638142c98e19019a006c02f840d0b9237ba066ce0d09ea112a056c5a100c2010c0018e1700a2168c702859317a21dcc3ac857307a20534491808509ea1d52030c0ad0086000c2d185a10b4a01841468003003e172c03a4061815a010c2d0806101c6354443e80d11af9018602180cd00c218dc22b40cd815a168c2d0862c815b168c02180ad109a033406a806f0b2600e443e839f20450356066887d067e012a066c0031bd6012c00185cb0b92380c1b08e0a815b010c00180450b46169425188a5071a03347e4876308de3c6c3ca80c7015a01d401586ce818f164c79281a504e2171432d871c815b03343b18ef1071a010c00185a30b4a014405680c7040601d422181a0818f000c4738050818b010c05fc0030b4616940d540bd81a20f0a037c0031bd621f4732404380de168c2d085a501c6010c05e884d1a6d02f60718d3b01c6039405f80bd1b2502fe2e58d3c817b0e3407280a7878e3672021c06f01ca16946c9806f01ca168c2d28d95014e01bc07285a5008602e61b08d9e814f01bc07280718b4a21346c8406f8b4a34fc2d2806d81c2366200dc239116e01b4210806f00361c3a035c0e51b25014e1c6859300ca3f12022c5a30b421694022805300d601c405380030172358c6978d75071a069405f8fe88173000c23980bd034a02e46b382c51a3102e60d284731061029e0018d651af235cc698838d0946033443e83c70e8a1db46bd85c91e4e3c8a038c0030b46168403880e31d3e3adc70a887d1d72034473780570c6e03dc6718eaa80e311f400185a30b42160c038805101c6385c112862517a101c607180c680d716942d085a3008a014c001806b1cfa37ec7468d591d16234440a87c680d7168c50285a10b4a168c02280530f5e000c25180e31a52356c33d8d1680a73c1c029806b1c6e391c69f8e45071a20343ac875d0f4e1eac7f489a7033e09d459e81d080d727d407180a6808b168c2d085a5008a000c783806b00e234fc69d80a78cbe350a038c5a5008a000c03885a50b42168c022806b0006038c71b8e47071a20343ac8edb168a3662035c00300a501162d1804500d610ea022c045014e038c062847d0b4616842d2859301aa02e4702838d00ea3fec1d9892309e903562d185a1018d03462e4801e818f09d423e87c71dd23a82062c5a10b26038c70a8eb7190e21f42328eb906f6213473740a78b4616840538d651af235cc698838d0946033443e83c70e8a3b646bd85c90b8e3c8c45c80650fa9029e2d185a10b26029c6978d751ac6069432e838d0b8a02fe39e87b304e23d0c05ac0b504d5029e2d185a108e6029c05ec3f11a55029e2d081bb08e6168c2d081a5014e20c46b340a7834a21f42d1859310820e346138d6906f602464268d4880d701142d0806b1a5235746ad88d11a2d01ae40980450b42164c0718c6d095237ec746887d04ea1f1c747880106f60a1413782d3060901162d2804500a734e40718e2e808b16942d085a300a601142d285a300a63c1c035807181c63912035c5a10b4a038c72381d10c06197413a8b931019014e4fa8e36808b350469f83071a85010e30685c90b2e0e347fd84751a2500ee0718ba48073183406887ee804718146f8401f8b3201ac038804b0046007c0168039116a0d1c01d8825007203944198b8e807700e401d80e5045e32c201dc5a310fa0d1c60e8c150292024201cc8c10c1a21f45ae401f809600b401c802300d601c40258619003e019c3cf87950e2a3d0c2be86ed007e015438080c51735007e01f803b0086007c2d18619007e305c4868cfc80771c543918003119a27e401d86f88073008c035804b007e21f41a385a31182) (ReplayFast.packedGroup 6 0x396417a88230d223682031c03b00c2013e01d801b07661d5c324843c807700ec016804f00d500ee01d801b0b8e00b46cf83b301c2403201dc029005a00ec03e8e2e80770d142c4807d000d00a600d85cb005a24e200dc01b06c2006c0148065109a00b403181930075018e072801b00520194426802d00c500a60c2802880e70a5c1344029805201cc00d802d04a616946a285c91a6d00a600d858b0052006c2c58349000d01ce00d836100e500a61e4850102961ddc4e184e70052062c7cf8fb909aa06fc08e83ed0bc501ce2c5801b005a03844d480639b3e17246c8401b80fe018c04181850035018e00d807f005a34f422986d30892018c0fd82b2803701fc01680731a7a114c00d844880e700b4042801b00e5021603f808381c2107203fc08500fe020a042c061010700b432c405f80c203ca02bc58b02fe060410681b0806f28ac714402d80ae017c016887d08a600dc224405780ae00dc016405780be015c68a802d10fa017c2e48d2280af00b443e80570326017c0728d4c805b02140168083010b000c02f80850b96349c0018090810b000c0c18d87020a022a02fc0850006017c048c86700a1021602f800303060c840708d891b02172c082405f90fa021402b805f01c200dc0718da6810b038c04285c700be21f42f0408580be038c333405f90fa004c01f8193006e408c02f885106ce168421e849d082611a4518846f0f8e03ba037c46f00563c1a036c06f1c45018e1198b3680bf10d4031843c800f001c2c240599c92171c71e403b9c92172471340378026068c2bb8186802721340094017892e130c783831d1009004e00b803b0026000c1b0887d00a200dc7018bcf007e38340ec8427094e247c7c9877d07120e8424e841b0fc613ac3ac81550ca6384201bc0170076004c001887d0b9637ac01f821f00bd005e01d8013000621f41b0818306d601d42e58249005d004e01d800300b2004c00b803f006e1bd4811806d08261684031406d871a000c37a81a50abe1322031c1a50aee0e3427285b90e463d0c3d8816b0e96170c4be8144806f064c00bc01300b200ec00b841700c6105c1e1800305be37ba00bc0590076000c10f80170026016401d806d073d005e02c8778802701640428017010a0164009841917c5004e36f8013006e0f82042c0590076000c0c986510dea112421e858900260b64209818f01de1a3c3e3406d80c60b7a02cc5cb0b92015c6e5805701c2114a02bc5c90c36015c0c98d7680af186c07081931ba100ee02b803b00b2019603c802480b3015c0ae803a809b042c02681190901015e01d805900ca007402b81b500e20a5c831905480af015c2e385cb01e6009425e807f1cca39e433989e912fe19243598285033e128472d40658ca201fc030cf7902ee00242a7405980760164030806d00ae0194811407f91ae03ca02bc03f0b56015c079406d803a01b473585a500ae03cc01286730f6e25fc7348649050a067c26f40718b161b4c08e809880db172400e85a500ae03cc01287b90f6e25fc3248285033e019441d841309423aca032c5a500ae05940794061807601643288bff0b4a01840798025039e1ee404f89e912fe2fcc5fe8589050a067c2508bea80c316945ff858b00c21b9c2c240618b4a1c5c5fd858b00c23b8c5f5406189460e3418387a505de2ff202cc5a900b2015c489865080b312f401240578b16150a01dc9390b9600ec5ec805703ea38f202bc5cb082a015c7168f3b093a2a8c237803f054a38d202bcf3b1546141406480fd0d7e0b5c34c403b9272172401d83610326392201dc03b1271013e2288045800e10d201dc5c9009d006e0888024802f1de420b4007802e038c00d803b0b46001c1b08097010601140688c3105420fa40a68ca4808b1684022884d1aa1011601d80070036168c0418017008a164c4818065094618dc3b6823506ea0e242008322800f006c01d80170b46164c4268006805f000c6968d270b9600ba003c003069a0c8443e80571aa635c42e5800680af21f406884490071011602285a30076000c695887d1ad20344048404f81ca02e2022c0e3002d00ee01d80450b4a277400b4045802e0114027801b01c6169431e8d3c808b011402786710076005c00d85a10b4a164c2bf80e500c201c42e580570e8e0e24053405780da038c286805900ae004c094406d8c16181c7254061809e006c015848f0d4e12340e582d702e101662e5850d1dfa1c540f780570e461b744d1816f0a72091416d82ff04421d0415e40578b9621b2027c0170b4616944fa803b002e006c2d085a50b26015c04b83e9029a014402780e30c163514611884d06f634da02bc0170b42169402b8059009e0184034c0e31a8901862e380e510ee2ee202cc057002e006c2d085a50b26016472787091236335a02cc057002e006c2d280e51b3e039442b891b1951015e00b85a503e900ee00b85a5007607d4051801a80a7039440e40458b4616944fa8016807716942d1801713ea014c2d285a10036005c02288450b4a16842d18057007616842d28faf050a013c1c884a3046a1da43b2878f12b9015e4fa859301c6350c6a28ba50946171c2aa4053802e168c2d289f50b4a014c02b83b300fe006a02bc1750b59014e2d285a1002e014c0718d431a8a215c1fa8c9480a7169400b805301ca0032029c0170b4a)) (q (ReplayFast.packedGroup 6 0x244c0448659008a019c03784eb0bfe047400185111f660f4434d800f0036012c717400780c2254c00180330012001a025c76f0f2e038c3118d38808b00cc44f8faf05560b5c40d86990d2e139c24b86ab0d5a0a0c0b98045026a015459e81310a42153428881790096192c3278727056a0b9c274404b913e1f347d7404585ae04ba019c2d701ea056a00ac04511ae3c0c00a812c80172134339806904e2122c234849d0152063c01f800b020200cc03580748067002c03d8033005a01a4245846b0e7209fc57982310d521b1424484eb08d214ec24e804b0ce216341a285ff1eca08b436185f5080203041e883ba80d7196400f84588017040401f806b068a28ac245846b0e7201a413f8af304621aa4826848b08d216343f5869b00d209c423584eb0a7602a439c804b007e0aec262834306c60f44036800b0fca3c24007406d8ce2182405980d710aa398a035c659003e3972034c48b08d2163431a826b09b20ac4326866c809719cc02587071269012e3838183046200fc025801f105201b2025c893031e000c245803f009611a4235853b098a122c234849d0b1a136431a8271109a2f9c2ba8df480cf366c0708d4080cb13f40a88fa88027004c0b6401f8026007a025c0130095018e00985bc8093004c36340478026175a01cc0130fe900ce00986a2804f004c436401b80263bd200bc0130f3d003e00983be801b004c1e0400b80261a22002c6250696018c0028003001a0394055400986960d141a38016800b0d2c03180050012207c1a58063015500261a5806300d100160028051109a00240078013003e21341a583450dbe004c426801f06960d1c0058e5f0026007c2a4400b909a09ac0058285080a05147ec400b8026007c1a5834911de399a004c013003e001400d8051109a0d2c1a383490012003c0138e671cba002c73640278026007c1a384051cca1664009834b003e0d1c01c8e5e801f004c00f801b06960d1c66e8ce119ce002e2cf80388013004c426801f000a006c1a583470692002466f8cdd19c2339c2cf860d08b900260098005109a007c00d834b068e0d240048e671cba39b42cf860d054e3692004c005003600cc009801f109a0d2c1a3870300260014028884d003e09dc13881450026007c00d8051109a0d2c0058009006605bc3908f09077a003c2cf80268067004c00f884d06960d141a38e511caa043c72d4027802610140b783d307ae1c6c3908f1b1db63c243cf87bd06e20f047fb84cb08be14ac31c8d4d16660384256400f86960d1c38140098026006c1a5834719ba33840048ce68017004c1a583470692399c72e8e6d001305bc2cf837c800b00cc004800b001e032c058814f000a0cdc013811f008d009e0098005066e0024019800b019602c40a78f15080221341a58063068a0d1c0078067004e09b44758095010e0f44024806500d6007c482406b9c5e0e3471b4049909a0d2c1a2834706920124032c06500d3039440f40658026007c48140498026012400f80a11012397a024ce2f1c7a01dc7134047828e0272002c0090066002c06580b1029e003c023826d0e1a02240a082f30009011e00480330016032c058814f1e2a152c1a583470b06003c16b82c1023e02240fc800502f217542f881150e2216d414a8665097e195a019c84d0696018c00583490b06003c0328069066e1c3412082d70066012403e806b03f204ac0bc85d5015e04542f780470102048a035c0650696018c4268337048200cc386800b028601aa03ec0650696018c4268337048200cc065870d0016003c04387990a4e01ae08f8093022a011c18686b680d30194426834b00c6003c034824101120b040a08537000901a6004800f04ae034c08540658626124a031c5810b06150c079404f84fa0a0436b804f04dd010600985970081017e009857c8077004c3aa402d80762a4c0018051034a00ec549803f1f4e018c009803b1526000c028801f007e3e9c016805f19ce325c65a81a50c0a07c2031c00300a2077433b87f080bf004c01f80631526000c00f805119ba017c0c7848b1462163424e80f880c70164012405f8026000c028801f10a2336a02ccedd05360a5c1118874809b1b4c0da801d009a0262027c2ed062206c4163402d805a00ee2a880248063165c014402d80362a4a014c0130861006e001887d00a1004e00985350051004e009801b0b8e0ecc016803100d20162009c0290026006c2e3802d007e00ec3ab8e3a807701f401440318eae00a601880290036171c2e5803b00be39ca01dc03b01c2004c00d85cb007e352201dc0310026006c2e58da3007e369a018c4f10035004e00d85cb005a004c2bb803b071e213402783b706aa1d6476d8373093a018c07280310b5a3cec7134031802600ec1c7801b009e0edc1aa87590dd615dc76d837300c603ec018819f01ca101442685cb0b4a25fc012871719c1018e01d8013071e006c02783b706aa1d643d38401109a0dac2e583b3005a15dc6c884ef0b4a25fc11e819f1de617ca027c84d002600ec1c7801b0b9600b42bb8a13173a11bc3b18f1b0f2a013c80d8d91005616946d484731b4e1c5c1818d80809f006c01d80130aee284c237884d0b8e172c07280e11aa6013c551805e809f006c2e5802d0b5a2a8c713403b8076006c2e58013009e16943ab806301e6244c1a5809f086a) (q (ReplayFast.packedGroup 5 0x342cd80630012196200ec54f0049005e018800c802700fc004802e801f005c00740118b160042007c00d004621340098e21009e39642cd8007001e00a400e85a50ce61edc72b8da10cba0a1425580388053008c009800d109a005c7108bdd009e19cc72c80331cad005e009800d000e21341a5803d126a165c01480170c1200da01ec00d071a19cc2cb8017008d00ce0208da080471924011401180e200440da801d04764152011c013109a24e200bc013000e213423d804f00c224d2009c00d0b3e008c00b8f1b002600342cf8023109a000c019803b0b12060c02882d9123601a2019c023001a167c0148023001a167c0018183109a00cc022402380060034003884d001600f421f8851004637d201ec007109a002c02e847a801f396c3048e58801b003400f803f109a0482006c04d001a00260278007069616942a786730c9216140128009109600144bf823d052613840e484fd04c628b42f8400d809a01ac1d9800f004a0034424897e801b01ac1d9800f004a00241a5839b00b6013c025833111da09fc16082f305ee217c275800d047a1f6c22680df007a25fa006c03f000e0234138884d06961004006876f1e123c6c02f821d03d2164c16481968097003c012800900b6005402780890096016413680650162033c02a897f00490196125812504210166007802512fe001c007802500120164027826700ca28b400a81910a4217c202cc05b009e09bc0db819504c201543ed812503d9003e0078015859a2932007c00700b2081c2c586d3009e04740d8817b05ba005400784e080db04740d8817c809f20b414d8b55009e0022035c03f03261b62034cdd91be61dcc5e5402b80563492030c60500cd00be2cc802e80ab0f1405d404b845208ec044400b8696012c00f8007001619cc49a805500d228ac0308d9c80d3001c00f8935069603845158d4300c318240184055803e013601f8a888017012c00f800b0ce63dca025c6730096002c4268939127a0d44426803f009a21446d1404d909a00fc07088511a91012e426800300b224e2022cddb003e37a2019c0171e36004a017c5950b2e38e2008c011009900ae1b5802e8043162c0ed401b81e635fa00ac13f168211aa004c0210049001e00384350b4a0052003c033000e162c079889f1f5e0aac2c3828302ae2c2419388d4800f00cc44f8faf055614d41b082d7000e03cc02281570d2a0c5c004800f05e6026c12f82831f82030c015400f8bc6177422289ae80133ebc16b889f0556001c0ab8695062e00cc079829d113e3ebc1558147000e1aec09e84550505001e7818953000600cc44f8faf055609c41b080070532) (ReplayFast.packedGroup 4 0x4800700020014079400182ce002c001800d000201cc00680010da6162c08e817b040e06c2000c6d3000209f400a899501110036006807300ad0036369827d002a162c036400380160034002800300850036005800300a5002e004800503a2039400d4009803e213448180051209001e0298043000b002c003800f003e0014027893500ce181400682d90b1200c47b94005800e003c00f800512960d2c0048649003a16942a78585016e01e4052819b11b600d2002c00f001a001c00b800500260064010801100463a546388dff0b2e0dea011c00d0b36004c0028019004200440128017001e0d2c2d2897f0b0a067c0528027161d008600b800f0026007c69c800f003e3e1200cc013000a064c00b800f003e0034003834b003200742a789e912fe0a4c0e483310095006649a8e3317ae364c1c8804880271924002858900f6004c00c86d1040a0a7c007801f04fa062c0c98659000e0084044800d00c641e401640138326003c00f80050a1a003c00f800d000e24d4426837b005603846bf4005801a00142c483f906720fec3a38389002600ec76d8373093a1624003808e800b064c00b800f003e0034011802d000a00a4004806717ae01046c94029801e007c0144023801e007c0118029801238ca011c00f003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31630 : (runProg 6 (evenMask 217) (s31630,get4 s31630 0) p31630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h52 h74 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s31630 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 Z1130 118),Z5867,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1977,Z6862,Z1977,Z1977⟩,⟨(R u118 Z2882 118),Z7530,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z293,Z4903,Z293,Z293⟩,⟨(R u89 Z1342 89),Z6124,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2162,Z7013,Z2162,Z2162⟩,⟨Z3117,Z7740,Z3117,Z3117⟩⟩,⟨⟨Z522,Z5214,Z522,Z522⟩,⟨(R u32 Z1576 32),Z6370,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,Z7150,Z2338,Z2338⟩,Z3399⟩,⟨⟨(R Z934 u81 81),Z5583,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1813,Z6721,Z1813,Z1813⟩,⟨(R u113 Z2509 113),(R Z7308 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4744,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1173 u55 55),Z5976,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2019 119),(R Z6903 u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2970 u50 50),Z7568,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z333,Z4932,Z333,Z333⟩,⟨(R u32 Z1425 32),(R (R Z6170 u74 74) u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2199,(R Z7050 u74 74),Z2199,Z2199⟩,⟨Z3181,Z7780,Z3181,Z3181⟩⟩,⟨⟨(R u77 Z654 77),Z5311,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1628 32),Z6444,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),(R (R Z7186 u74 74) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3495⟩,⟨⟨Z990,Z5704,Z990,Z990⟩,⟨Z1853,(R (R Z6748 u74 74) u75 75),Z1853,Z1853⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7333 u75 75),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3767⟩⟩,⟨⟨⟨Z183,Z4774,Z183,Z183⟩,⟨Z1195,Z6030,Z1195,Z1195⟩,⟨(R u112 Z2065 112),(R Z6929 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,Z7610,Z3018,Z3018⟩⟩,⟨⟨Z360,Z5022,Z360,Z360⟩,⟨(R u89 (R u77 Z1498 77) 89),(R Z6208 u74 74),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R Z2238 u75 75),Z7086,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u119 Z3252 119)⟩,⟨⟨(R u77 Z705 77),Z5374,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1657 96),Z6536,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R Z7224 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3540⟩,⟨⟨(R Z1037 u116 116),Z5770,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6771 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u52 (R Z2650 u50 50) 52),(R Z7368 u75 75),(R u52 (R Z2650 u50 50) 52),(R u52 (R Z2650 u50 50) 52)⟩,Z3842⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4816,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u96 Z1244 96),Z6075,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2102 9),Z6974,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3056,Z7657,Z3056,Z3056⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5101,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1531 32),(R Z6260 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z7111,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5416,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1754,Z6600,Z1754,Z1754⟩,⟨(R u112 Z2476 112),(R Z7257 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3641⟩,⟨⟨(R Z1089 u81 81),Z5840,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1950 u54 54),Z6821,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7494,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 Z1137 118),Z5872,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2002 u55 55),Z6881,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2904 49),Z7537,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z297,Z4911,Z297,Z297⟩,⟨Z1369,Z6136,Z1369,Z1369⟩,⟨Z2168,Z7020,Z2168,Z2168⟩,⟨Z3130,Z7747,Z3130,Z3130⟩⟩,⟨⟨Z531,Z5269,Z531,Z531⟩,⟨(R u32 Z1582 32),Z6398,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,Z7157,Z2342,Z2342⟩,Z3436⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5624,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1818,Z6729,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7313 u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3704⟩⟩,⟨⟨⟨Z158,Z4753,Z158,Z158⟩,⟨Z1180,Z5984,Z1180,Z1180⟩,⟨(R u119 Z2023 119),(R Z6909 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2988,Z7576,Z2988,Z2988⟩⟩,⟨⟨Z343,Z4942,Z343,Z343⟩,⟨(R u32 Z1432 32),(R Z6182 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,(R Z7055 u75 75),Z2208,Z2208⟩,⟨Z3190,Z7796,Z3190,Z3190⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5345,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1644 96),Z6458,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),(R Z7205 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3503⟩,⟨⟨(R u52 Z999 52),Z5714,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1866,(R Z6754 u74 74),Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z7340 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩⟩,⟨⟨⟨Z189,Z4779,Z189,Z189⟩,⟨(R u32 Z1210 32),(R Z6038 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),Z6952,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3025,Z7617,Z3025,Z3025⟩⟩,⟨⟨Z379,Z5056,Z379,Z379⟩,⟨(R u77 Z1502 77),(R Z6228 u74 74),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2243 48),Z7093,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z742,Z5379,Z742,Z742⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6544,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7229 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3594⟩,⟨⟨(R Z1041 u116 116),Z5783,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1918 u117 117),(R Z6778 u75 75),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u49 Z2699 49),(R Z7375 u75 75),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3850⟩⟩,⟨⟨⟨Z261,Z4840,Z261,Z261⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6092,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6992,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3100 u116 116),Z7664,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u9 Z463 9),Z5108,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1535 32),(R Z6268 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,Z7128,Z2292,Z2292⟩,Z3351⟩,⟨⟨Z894,Z5505,Z894,Z894⟩,⟨Z1763,Z6626,Z1763,Z1763⟩,⟨(R u112 Z2480 112),(R Z7264 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3647⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5848,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u118 Z1956 118),Z6839,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 Z2823 119),Z7502,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4734,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 Z1141 118),Z5955,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u119 Z2009 119),(R Z6885 u75 75),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2949,Z7544,Z2949,Z2949⟩⟩,⟨⟨Z308,Z4921,Z308,Z308⟩,⟨(R Z1383 u25 25),Z6143,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2183,(R (R Z7037 u74 74) u75 75),Z2183,Z2183⟩,⟨Z3147,Z7766,Z3147,Z3147⟩⟩,⟨⟨Z590,Z5274,Z590,Z590⟩,⟨(R u96 Z1602 96),Z6410,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R (R Z7174 u74 74) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3454⟩,⟨⟨Z971,Z5666,Z971,Z971⟩,⟨(R u52 Z1828 52),Z6734,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2558 113),(R Z7320 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4759,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1186,Z5996,Z1186,Z1186⟩,⟨(R u48 Z2039 48),(R Z6916 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2994 u121 121),Z7594,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z347,Z4981,Z347,Z347⟩,⟨(R u96 Z1446 96),(R Z6188 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R Z7060 u75 75),Z2217,Z2217⟩,⟨Z3207,Z7815,Z3207,Z3207⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5360,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1649 96),Z6465,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),(R Z7212 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3519⟩,⟨⟨Z1016,Z5744,Z1016,Z1016⟩,⟨(R Z1870 u116 116),(R Z6761 u74 74),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2636 52),(R Z7354 u75 75),(R u52 Z2636 52),(R u52 Z2636 52)⟩,Z3799⟩⟩,⟨⟨⟨Z193,Z4801,Z193,Z193⟩,⟨(R u32 Z1219 32),Z6054,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z6962,Z2083,Z2083⟩,⟨(R Z3046 u121 121),Z7643,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z386,Z5064,Z386,Z386⟩,⟨(R u77 Z1508 77),(R Z6242 u75 75),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2255 48),Z7099,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u77 Z765 77),Z5405,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6566,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z7236 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3618⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5787,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1924,Z6799,Z1924,Z1924⟩,⟨(R u118 Z2774 118),(R Z7382 u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3856⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4862,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1307,(R Z6102 u74 74),Z1307,Z1307⟩,⟨Z2138,Z6999,Z2138,Z2138⟩,⟨Z3105,Z7671,Z3105,Z3105⟩⟩,⟨⟨Z472,Z5158,Z472,Z472⟩,⟨(R u96 Z1549 96),(R Z6290 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,Z7135,Z2327,Z2327⟩,Z3372⟩,⟨⟨Z920,Z5543,Z920,Z920⟩,⟨(R (R Z1788 u3 3) u33 33),Z6652,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2484 112),(R Z7271 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3663⟩,⟨⟨Z1116,Z5852,Z1116,Z1116⟩,⟨(R u118 Z1960 118),Z6847,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7509,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4740,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1159,(R Z5962 u74 74),Z1159,Z1159⟩,⟨(R u119 Z2015 119),Z6898,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2962,Z7551,Z2962,Z2962⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4926,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1399 89),Z6162,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2187 u74 74),(R Z7043 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7773,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5279,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1606 96),Z6418,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R Z7179 u74 74) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3488⟩,⟨⟨(R Z985 u81 81),Z5690,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1845,Z6740,Z1845,Z1845⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z7325 u75 75),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,Z3762⟩⟩,⟨⟨⟨Z176,Z4767,Z176,Z176⟩,⟨(R u119 Z1190 119),Z6004,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2050 48),(R Z6922 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,Z7603,Z2999,Z2999⟩⟩,⟨⟨Z351,Z5014,Z351,Z351⟩,⟨(R u96 Z1458 96),(R Z6200 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,(R Z7067 u75 75),Z2227,Z2227⟩,⟨(R Z3236 u55 55),Z7831,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z693 u13 13),Z5369,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1653 96),Z6488,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R Z7217 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3527⟩,⟨⟨Z1023,Z5750,Z1023,Z1023⟩,⟨Z1879,(R Z6766 u75 75),Z1879,Z1879⟩,⟨(R u52 Z2646 52),(R Z7361 u75 75),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4807,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),Z6068,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2090 9),Z6969,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3051 u121 121),Z7650,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z401,Z5075,Z401,Z401⟩,⟨(R u77 Z1512 77),(R Z6246 u75 75),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2274 112),Z7106,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5412,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6572,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7250 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3633⟩,⟨⟨Z1070,Z5815,Z1070,Z1070⟩,⟨Z1931,Z6810,Z1931,Z1931⟩,⟨(R u118 Z2780 118),Z7489,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3861⟩⟩,⟨⟨⟨Z286,Z4873,Z286,Z286⟩,⟨(R u89 Z1335 89),Z6114,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2151,Z7006,Z2151,Z2151⟩,⟨Z3109,Z7687,Z3109,Z3109⟩⟩,⟨⟨(R u9 Z515 9),Z5198,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1559 96),Z6362,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z7143,Z2332,Z2332⟩,Z3393⟩,⟨⟨(R Z930 u81 81),Z5564,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1798,(R Z6714 u74 74),Z1798,Z1798⟩,⟨(R u49 Z2496 49),(R Z7290 u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3670⟩,⟨⟨Z1124,Z5862,Z1124,Z1124⟩,⟨Z1968,Z6855,Z1968,Z1968⟩,⟨Z2840,Z7523,Z2840,Z2840⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4576,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1131 118),Z5869,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1988,Z6866,Z1988,Z1988⟩,⟨(R u49 Z2895 49),Z7531,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z294,Z4904,Z294,Z294⟩,⟨(R Z1359 u74 74),Z6130,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2164,Z7014,Z2164,Z2164⟩,⟨Z3118,Z7741,Z3118,Z3118⟩⟩,⟨⟨(R u9 Z524 9),Z5225,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1577 32),Z6372,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u77 Z2339 77),Z7151,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3427⟩,⟨⟨Z936,Z5585,Z936,Z936⟩,⟨Z1814,Z6722,Z1814,Z1814⟩,⟨(R u113 Z2513 113),(R Z7310 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1175,Z5978,Z1175,Z1175⟩,⟨(R u119 Z2020 119),(R Z6904 u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2971 u50 50),Z7569,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z335,Z4937,Z335,Z335⟩,⟨(R u32 Z1426 32),(R (R Z6172 u74 74) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,(R Z7051 u74 74),Z2203,Z2203⟩,⟨(R Z3182 u54 54),Z7781,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u77 Z659 77),Z5312,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1629 32),Z6448,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),(R (R Z7187 u74 74) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3496⟩,⟨⟨Z992,Z5706,Z992,Z992⟩,⟨Z1857,(R Z6750 u74 74),Z1857,Z1857⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7334 u75 75),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3769⟩⟩,⟨⟨⟨Z186,Z4775,Z186,Z186⟩,⟨(R u32 Z1203 32),Z6032,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R Z6930 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3020,Z7611,Z3020,Z3020⟩⟩,⟨⟨Z366,Z5023,Z366,Z366⟩,⟨(R u89 Z1499 89),(R Z6222 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2239 u75 75),Z7087,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3260⟩,⟨⟨(R u77 Z706 77),Z5375,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1658 96),Z6538,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R Z7225 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3542⟩,⟨⟨(R Z1038 u116 116),Z5771,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1899,(R Z6772 u75 75),Z1899,Z1899⟩,⟨(R u52 (R Z2651 u50 50) 52),(R Z7369 u75 75),(R u52 (R Z2651 u50 50) 52),(R u52 (R Z2651 u50 50) 52)⟩,Z3847⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4817,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1245 96),Z6076,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2104 u33 33),Z6975,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3075,Z7658,Z3075,Z3075⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5105,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1532 32),(R Z6262 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z7115,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5417,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1759,Z6604,Z1759,Z1759⟩,⟨(R u112 Z2477 112),(R Z7258 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3642⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5843,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1951,Z6822,Z1951,Z1951⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7498,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4720,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,(R Z5887 u74 74),Z1138,Z1138⟩,⟨Z2004,Z6882,Z2004,Z2004⟩,⟨(R u49 Z2907 49),Z7538,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z298,Z4912,Z298,Z298⟩,⟨Z1377,Z6138,Z1377,Z1377⟩,⟨Z2170,Z7021,Z2170,Z2170⟩,⟨Z3131,Z7751,Z3131,Z3131⟩⟩,⟨⟨(R Z537 u3 3),Z5270,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1599 96),Z6400,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z7170,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5635,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1820,Z6730,Z1820,Z1820⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7317 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3710⟩⟩,⟨⟨⟨Z159,Z4754,Z159,Z159⟩,⟨(R u119 Z1181 119),Z5990,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2025,(R Z6910 u74 74),Z2025,Z2025⟩,⟨Z2991,Z7577,Z2991,Z2991⟩⟩,⟨⟨Z344,Z4957,Z344,Z344⟩,⟨(R u96 Z1440 96),(R Z6184 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z7056 u75 75),Z2209,Z2209⟩,⟨(R u118 Z3192 118),Z7800,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5353,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1645 96),Z6460,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R Z7206 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3505⟩,⟨⟨(R u52 Z1002 52),Z5715,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1867 u116 116),(R Z6755 u74 74),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2617 113),(R Z7341 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩⟩,⟨⟨⟨Z190,Z4789,Z190,Z190⟩,⟨(R u32 Z1212 32),Z6046,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),Z6958,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3032,Z7630,Z3032,Z3032⟩⟩,⟨⟨Z380,Z5058,Z380,Z380⟩,⟨(R u89 Z1503 89),(R Z6230 u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2247 48),Z7094,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z747 u13 13),Z5380,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6560,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2436 112),(R Z7230 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3613⟩,⟨⟨Z1042,Z5784,Z1042,Z1042⟩,⟨(R Z1920 u117 117),Z6794,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u49 Z2700 49),(R Z7376 u75 75),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3852⟩⟩,⟨⟨⟨Z262,Z4844,Z262,Z262⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6094,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6993,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3101,Z7665,Z3101,Z3101⟩⟩,⟨⟨(R u9 Z466 9),Z5120,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1546 96),(R Z6282 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z7129,Z2295,Z2295⟩,Z3352⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5508,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z6628,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z7265 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩,⟨⟨Z1095,Z5849,Z1095,Z1095⟩,⟨Z1957,Z6840,Z1957,Z1957⟩,⟨(R u119 Z2832 119),Z7503,(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,Z5956,Z1142,Z1142⟩,⟨Z2010,Z6889,Z2010,Z2010⟩,⟨Z2950,Z7545,Z2950,Z2950⟩⟩,⟨⟨Z309,Z4922,Z309,Z309⟩,⟨(R u89 Z1388 89),Z6144,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2184 u74 74),(R Z7039 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7767,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z591,Z5275,Z591,Z591⟩,⟨(R u96 Z1603 96),Z6412,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R (R Z7175 u74 74) u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3455⟩,⟨⟨Z972,Z5668,Z972,Z972⟩,⟨(R u52 Z1830 52),Z6735,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2575,(R Z7322 u75 75),Z2575,Z2575⟩,Z3759⟩⟩,⟨⟨⟨Z173,Z4760,Z173,Z173⟩,⟨(R u119 Z1187 119),Z5998,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2044 48),(R Z6918 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2995 u121 121),Z7595,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z348,Z4984,Z348,Z348⟩,⟨(R u96 Z1450 96),(R Z6194 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,(R Z7061 u75 75),Z2218,Z2218⟩,⟨Z3211,Z7816,Z3211,Z3211⟩⟩,⟨⟨Z671,Z5362,Z671,Z671⟩,⟨(R u96 Z1650 96),Z6467,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),(R Z7213 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3521⟩,⟨⟨Z1017,Z5747,Z1017,Z1017⟩,⟨Z1871,(R Z6762 u74 74),Z1871,Z1871⟩,⟨(R u52 Z2637 52),(R Z7355 u75 75),(R u52 Z2637 52),(R u52 Z2637 52)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4804,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1221 32),Z6062,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z6963,Z2084,Z2084⟩,⟨(R Z3047 u121 121),Z7644,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z391,Z5065,Z391,Z391⟩,⟨(R u89 (R u77 Z1509 77) 89),(R Z6243 u75 75),(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u48 Z2261 48),Z7100,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z775 u75 75),Z5409,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6567,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2461 48),(R Z7237 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3619⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5788,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1925,Z6804,Z1925,Z1925⟩,⟨(R u118 Z2775 118),(R Z7395 u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4868,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1325,(R Z6104 u74 74),Z1325,Z1325⟩,⟨Z2144,Z7000,Z2144,Z2144⟩,⟨Z3106,Z7672,Z3106,Z3106⟩⟩,⟨⟨Z475,Z5165,Z475,Z475⟩,⟨(R u96 Z1556 96),(R Z6292 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2328 77),Z7137,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3378⟩,⟨⟨Z924,Z5551,Z924,Z924⟩,⟨(R (R Z1789 u3 3) u33 33),Z6704,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2485 112),(R Z7275 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3665⟩,⟨⟨(R Z1119 u54 54),Z5857,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1962 118),Z6848,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7510,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,(R Z5964 u74 74),Z1160,Z1160⟩,⟨Z2016,Z6899,Z2016,Z2016⟩,⟨Z2965,Z7564,Z2965,Z2965⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4927,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1401 89),Z6164,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2188 u74 74),(R Z7044 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3158,Z7774,Z3158,Z3158⟩⟩,⟨⟨(R Z616 u75 75),Z5288,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1607 96),Z6420,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R (R Z7180 u74 74) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3489⟩,⟨⟨(R Z986 u81 81),Z5694,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1846,Z6741,Z1846,Z1846⟩,⟨(R u49 Z2589 49),(R Z7329 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3763⟩⟩,⟨⟨⟨Z177,Z4769,Z177,Z177⟩,⟨Z1191,Z6018,Z1191,Z1191⟩,⟨(R u112 Z2058 112),(R Z6923 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,Z7604,Z3005,Z3005⟩⟩,⟨⟨Z352,Z5015,Z352,Z352⟩,⟨Z1466,(R Z6202 u74 74),Z1466,Z1466⟩,⟨Z2229,Z7082,Z2229,Z2229⟩,⟨(R u119 Z3248 119),Z7832,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z694 u13 13),Z5370,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1654 96),Z6490,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),(R Z7218 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3528⟩,⟨⟨Z1027,Z5751,Z1027,Z1027⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6767 u75 75),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u52 Z2647 52),(R Z7362 u75 75),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4808,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1238 96),Z6070,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u9 Z2093 9),Z6970,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3052,Z7651,Z3052,Z3052⟩⟩,⟨⟨Z403,Z5078,Z403,Z403⟩,⟨(R u32 Z1520 32),(R Z6248 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),Z7108,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3326⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5413,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z6576,Z1749,Z1749⟩,⟨(R u112 Z2473 112),(R Z7254 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3635⟩,⟨⟨Z1071,Z5816,Z1071,Z1071⟩,⟨Z1937,Z6811,Z1937,Z1937⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7491,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3863⟩⟩,⟨⟨⟨Z289,Z4875,Z289,Z289⟩,⟨(R u89 Z1337 89),Z6118,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2154,Z7007,Z2154,Z2154⟩,⟨Z3111,Z7733,Z3111,Z3111⟩⟩,⟨⟨(R u9 Z516 9),Z5205,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1560 96),Z6364,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z7144,Z2333,Z2333⟩,Z3394⟩,⟨⟨(R Z931 u81 81),Z5573,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1799,(R Z6715 u75 75),Z1799,Z1799⟩,⟨(R u49 Z2499 49),(R Z7291 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3672⟩,⟨⟨Z1127,Z5864,Z1127,Z1127⟩,⟨(R u118 Z1969 118),Z6856,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7524,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z5870,Z1133,Z1133⟩,⟨Z1990,Z6867,Z1990,Z1990⟩,⟨(R u49 Z2898 49),Z7532,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z295,Z4905,Z295,Z295⟩,⟨Z1360,Z6132,Z1360,Z1360⟩,⟨Z2165,Z7015,Z2165,Z2165⟩,⟨Z3121,Z7745,Z3121,Z3121⟩⟩,⟨⟨(R u9 Z525 9),Z5248,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1580 32),Z6392,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2340 77),Z7155,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3433⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5586,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1815,Z6724,Z1815,Z1815⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z7311 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4746,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1177,Z5980,Z1177,Z1177⟩,⟨Z2021,(R Z6907 u74 74),Z2021,Z2021⟩,⟨Z2984,Z7570,Z2984,Z2984⟩⟩,⟨⟨Z336,Z4938,Z336,Z336⟩,⟨(R u32 Z1430 32),(R Z6178 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,(R Z7052 u74 74),Z2204,Z2204⟩,⟨(R Z3184 u54 54),Z7794,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u77 Z660 77),Z5330,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1642 32),Z6454,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),(R Z7202 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3498⟩,⟨⟨(R u52 Z993 52),Z5707,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1859,(R Z6751 u74 74),Z1859,Z1859⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7335 u75 75),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3771⟩⟩,⟨⟨⟨Z187,Z4776,Z187,Z187⟩,⟨(R u32 Z1206 32),(R Z6034 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),(R Z6931 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3021,Z7615,Z3021,Z3021⟩⟩,⟨⟨Z377,Z5029,Z377,Z377⟩,⟨(R u77 Z1500 77),(R Z6224 u74 74),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2240 u75 75),Z7088,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3264⟩,⟨⟨(R Z723 u74 74),Z5377,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),(R Z7226 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3568⟩,⟨⟨(R Z1039 u116 116),Z5775,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1901,(R Z6776 u75 75),Z1901,Z1901⟩,⟨(R u52 (R Z2652 u50 50) 52),(R Z7370 u75 75),(R u52 (R Z2652 u50 50) 52),(R u52 (R Z2652 u50 50) 52)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4818,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1247 96),Z6089,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z6979,Z2110,Z2110⟩,⟨Z3088,Z7659,Z3088,Z3088⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5106,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1533 32),(R Z6265 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z7116,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3337⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5422,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1761,Z6620,Z1761,Z1761⟩,⟨(R u112 Z2478 112),(R Z7262 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3644⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5844,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u118 Z1953 118),Z6827,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 Z2820 119),Z7499,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4732,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u118 Z1139 118),Z5953,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u119 Z2006 119),Z6883,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2910 49),Z7539,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z299,Z4915,Z299,Z299⟩,⟨Z1378,Z6141,Z1378,Z1378⟩,⟨Z2176,Z7034,Z2176,Z2176⟩,⟨Z3135,Z7752,Z3135,Z3135⟩⟩,⟨⟨Z567,Z5271,Z567,Z567⟩,⟨(R u96 Z1600 96),Z6402,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),Z7171,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3451⟩,⟨⟨Z967,Z5649,Z967,Z967⟩,⟨(R u52 Z1821 52),(R Z6731 u74 74),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2556 113),(R Z7318 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4756,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u119 Z1184 119),Z5992,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2032 48),(R Z6914 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2992,Z7589,Z2992,Z2992⟩⟩,⟨⟨Z345,Z4969,Z345,Z345⟩,⟨(R u96 Z1444 96),(R Z6185 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2212,(R Z7058 u75 75),Z2212,Z2212⟩,⟨(R u118 Z3193 118),Z7801,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5357,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1646 96),Z6462,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R Z7207 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3506⟩,⟨⟨(R u52 Z1004 52),Z5716,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R Z1868 u116 116),(R Z6756 u74 74),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2634 52),(R Z7342 u75 75),(R u52 Z2634 52),(R u52 Z2634 52)⟩,Z3794⟩⟩,⟨⟨⟨Z191,Z4790,Z191,Z191⟩,⟨(R u32 Z1215 32),Z6048,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z6959,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,Z7631,Z3035,Z3035⟩⟩,⟨⟨Z382,Z5059,Z382,Z382⟩,⟨(R u89 (R u77 Z1504 77) 89),(R Z6238 u75 75),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u48 Z2248 48),Z7095,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z748 u13 13),Z5381,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1712,Z6564,Z1712,Z1712⟩,⟨(R u112 Z2437 112),(R Z7231 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩,⟨⟨Z1044,Z5785,Z1044,Z1044⟩,⟨(R Z1922 u117 117),Z6796,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u118 Z2771 118),(R Z7380 u75 75),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3854⟩⟩,⟨⟨⟨Z263,Z4860,Z263,Z263⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6096,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6994,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3103 u116 116),Z7666,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u9 Z469 9),Z5128,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1547 96),(R Z6286 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,Z7130,Z2312,Z2312⟩,Z3357⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5526,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z6644,Z1770,Z1770⟩,⟨(R u112 Z2482 112),(R Z7269 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3651⟩,⟨⟨Z1100,Z5850,Z1100,Z1100⟩,⟨(R u118 Z1958 118),Z6841,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 Z2833 119),Z7504,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4736,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5958,Z1148,Z1148⟩,⟨(R u119 Z2013 119),Z6893,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2958,Z7549,Z2958,Z2958⟩⟩,⟨⟨Z310,Z4923,Z310,Z310⟩,⟨(R u89 Z1390 89),Z6158,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2185 u74 74),(R Z7040 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7768,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z611,Z5276,Z611,Z611⟩,⟨(R u96 Z1604 96),Z6414,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R (R Z7176 u74 74) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456⟩,⟨⟨(R Z983 u81 81),Z5669,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u52 Z1832 52),Z6736,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R u49 Z2577 49) 52),(R Z7323 u75 75),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,Z3760⟩⟩,⟨⟨⟨Z174,Z4761,Z174,Z174⟩,⟨Z1188,Z6000,Z1188,Z1188⟩,⟨(R u48 Z2045 48),(R Z6919 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2996 u121 121),Z7597,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z349,Z4993,Z349,Z349⟩,⟨(R u96 Z1451 96),(R Z6196 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R Z7065 u75 75),Z2223,Z2223⟩,⟨Z3223,Z7817,Z3223,Z3223⟩⟩,⟨⟨Z690,Z5363,Z690,Z690⟩,⟨(R u96 Z1651 96),Z6468,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R Z7214 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3524⟩,⟨⟨Z1018,Z5748,Z1018,Z1018⟩,⟨Z1873,(R Z6763 u74 74),Z1873,Z1873⟩,⟨(R u52 Z2638 52),(R Z7359 u75 75),(R u52 Z2638 52),(R u52 Z2638 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4805,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u96 Z1229 96),Z6064,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2086,Z6964,Z2086,Z2086⟩,⟨(R Z3048 u121 121),Z7645,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z392,Z5066,Z392,Z392⟩,⟨(R u89 Z1510 89),(R Z6244 u75 75),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2269 112),Z7104,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z777,Z5410,Z777,Z777⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6568,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z7248 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3620⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5801,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1928,Z6806,Z1928,Z1928⟩,⟨(R u118 Z2776 118),(R Z7396 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3859⟩⟩,⟨⟨⟨Z283,Z4869,Z283,Z283⟩,⟨Z1327,(R Z6106 u75 75),Z1327,Z1327⟩,⟨Z2145,Z7001,Z2145,Z2145⟩,⟨Z3107,Z7685,Z3107,Z3107⟩⟩,⟨⟨Z478,Z5189,Z478,Z478⟩,⟨(R u96 Z1557 96),Z6350,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2330 77),Z7138,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3384⟩,⟨⟨Z926,Z5562,Z926,Z926⟩,⟨(R (R Z1791 u3 3) u33 33),Z6708,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),(R Z7276 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3666⟩,⟨⟨(R Z1121 u54 54),Z5859,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1963,Z6849,Z1963,Z1963⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7511,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1162,(R Z5966 u75 75),Z1162,Z1162⟩,⟨(R u119 Z2017 119),Z6900,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2967 u50 50),Z7565,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z331,Z4928,Z331,Z331⟩,⟨(R Z1411 u75 75),Z6166,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2189,(R Z7045 u74 74),Z2189,Z2189⟩,⟨Z3164,Z7775,Z3164,Z3164⟩⟩,⟨⟨(R Z617 u74 74),Z5290,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),Z6424,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R (R Z7181 u74 74) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3491⟩,⟨⟨(R Z988 u81 81),Z5695,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,Z6745,Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R Z7330 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3764⟩⟩,⟨⟨⟨Z179,Z4770,Z179,Z179⟩,⟨(R u119 Z1193 119),Z6020,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2061 112),(R Z6924 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,Z7605,Z3006,Z3006⟩⟩,⟨⟨Z353,Z5018,Z353,Z353⟩,⟨(R (R Z1489 u13 13) u25 25),(R Z6204 u74 74),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2236,Z7083,Z2236,Z2236⟩,⟨Z3250,Z7852,Z3250,Z3250⟩⟩,⟨⟨(R Z695 u13 13),Z5371,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1655 96),Z6492,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),(R Z7219 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3533⟩,⟨⟨Z1029,Z5760,Z1029,Z1029⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6769 u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u52 Z2648 52),(R Z7363 u75 75),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1241 96),Z6073,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u9 Z2096 9),Z6972,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u52 Z3054 52),Z7652,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z404,Z5094,Z404,Z404⟩,⟨(R u32 Z1522 32),(R Z6254 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z7109,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3328⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5414,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1750,Z6592,Z1750,Z1750⟩,⟨(R u112 Z2474 112),(R Z7255 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3637⟩,⟨⟨Z1076,Z5834,Z1076,Z1076⟩,⟨Z1942,Z6819,Z1942,Z1942⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7492,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3866⟩⟩,⟨⟨⟨Z290,Z4876,Z290,Z290⟩,⟨(R u89 Z1338 89),Z6120,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2156,Z7008,Z2156,Z2156⟩,⟨Z3112,Z7734,Z3112,Z3112⟩⟩,⟨⟨Z518,Z5208,Z518,Z518⟩,⟨(R u96 Z1561 96),Z6366,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2334 77),Z7145,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3395⟩,⟨⟨(R Z932 u81 81),Z5574,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1809,Z6718,Z1809,Z1809⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z7292 u74 74),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3675⟩,⟨⟨(R u118 Z1128 118),Z5865,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1970 118),Z6860,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7528,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4676,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1134 118),Z5871,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2001 u55 55),Z6868,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2901 49),Z7536,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z296,Z4906,Z296,Z296⟩,⟨Z1368,Z6134,Z1368,Z1368⟩,⟨Z2167,Z7019,Z2167,Z2167⟩,⟨Z3124,Z7746,Z3124,Z3124⟩⟩,⟨⟨(R u9 Z528 9),Z5249,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1581 32),Z6396,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2341 77),Z7156,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3434⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z5618,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1817,Z6728,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7312 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3703⟩⟩,⟨⟨⟨Z141,Z4751,Z141,Z141⟩,⟨(R u119 Z1178 119),Z5982,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2022 119),(R Z6908 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2987,Z7571,Z2987,Z2987⟩⟩,⟨⟨Z342,Z4939,Z342,Z342⟩,⟨(R u32 Z1431 32),(R Z6180 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,(R Z7054 u75 75),Z2205,Z2205⟩,⟨(R u118 Z3189 118),Z7795,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u77 Z664 77),Z5342,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1643 96),Z6456,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),(R Z7203 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3500⟩,⟨⟨(R u52 Z996 52),Z5713,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R Z1865 u116 116),(R Z6752 u74 74),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2615 113),(R Z7336 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3773⟩⟩,⟨⟨⟨Z188,Z4778,Z188,Z188⟩,⟨(R u32 Z1209 32),(R Z6036 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z6947,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3023,Z7616,Z3023,Z3023⟩⟩,⟨⟨Z378,Z5053,Z378,Z378⟩,⟨Z1501,(R Z6226 u74 74),Z1501,Z1501⟩,⟨(R Z2241 u75 75),Z7092,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z741,Z5378,Z741,Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),(R Z7228 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3579⟩,⟨⟨(R Z1040 u116 116),Z5776,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1906,(R Z6777 u75 75),Z1906,Z1906⟩,⟨(R u49 Z2698 49),(R Z7374 u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3849⟩⟩,⟨⟨⟨Z247,Z4831,Z247,Z247⟩,⟨(R u89 Z1281 89),Z6090,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2130 u121 121),Z6980,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3094,Z7660,Z3094,Z3094⟩⟩,⟨⟨(R u9 Z460 9),Z5107,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1534 32),(R Z6266 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z7117,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3339⟩,⟨⟨Z883,Z5473,Z883,Z883⟩,⟨Z1762,Z6624,Z1762,Z1762⟩,⟨(R u112 Z2479 112),(R Z7263 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3645⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5847,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1954,Z6828,Z1954,Z1954⟩,⟨(R u119 Z2822 119),Z7500,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1140 118),Z5954,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2007,(R Z6884 u74 74),Z2007,Z2007⟩,⟨Z2946,Z7543,Z2946,Z2946⟩⟩,⟨⟨Z300,Z4918,Z300,Z300⟩,⟨Z1380,Z6142,Z1380,Z1380⟩,⟨Z2179,Z7036,Z2179,Z2179⟩,⟨Z3141,Z7753,Z3141,Z3141⟩⟩,⟨⟨Z588,Z5272,Z588,Z588⟩,⟨(R u96 Z1601 96),Z6404,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z7172,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩,⟨⟨Z968,Z5652,Z968,Z968⟩,⟨Z1822,(R Z6732 u75 75),Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z7319 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3721⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4758,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1185,Z5994,Z1185,Z1185⟩,⟨(R u48 Z2035 48),(R Z6915 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2993 u121 121),Z7590,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z346,Z4971,Z346,Z346⟩,⟨(R u96 Z1445 96),(R Z6186 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2214,(R Z7059 u75 75),Z2214,Z2214⟩,⟨(R u118 Z3202 118),Z7802,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5359,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1647 96),Z6464,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R Z7208 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3517⟩,⟨⟨(R u52 Z1005 52),Z5743,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1869 u116 116),(R Z6757 u74 74),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2635 52),(R Z7353 u75 75),(R u52 Z2635 52),(R u52 Z2635 52)⟩,Z3797⟩⟩,⟨⟨⟨Z192,Z4799,Z192,Z192⟩,⟨(R u32 Z1218 32),Z6050,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2079,Z6961,Z2079,Z2079⟩,⟨Z3044,Z7632,Z3044,Z3044⟩⟩,⟨⟨Z385,Z5063,Z385,Z385⟩,⟨(R u89 Z1505 89),(R Z6241 u75 75),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2254 48),Z7098,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 Z764 77),Z5400,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1723,Z6565,Z1723,Z1723⟩,⟨(R u48 Z2457 48),(R Z7235 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3617⟩,⟨⟨Z1046,Z5786,Z1046,Z1046⟩,⟨(R Z1923 u117 117),Z6798,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u118 Z2772 118),(R Z7381 u75 75),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3855⟩⟩,⟨⟨⟨Z267,Z4861,Z267,Z267⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6098,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2136,Z6998,Z2136,Z2136⟩,⟨(R Z3104 u116 116),Z7670,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z471,Z5157,Z471,Z471⟩,⟨(R u96 Z1548 96),(R Z6288 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,Z7134,Z2326,Z2326⟩,Z3359⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5529,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6648,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),(R Z7270 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3661⟩,⟨⟨Z1101,Z5851,Z1101,Z1101⟩,⟨Z1959,Z6846,Z1959,Z1959⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7505,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1149,Z5960,Z1149,Z1149⟩,⟨Z2014,Z6894,Z2014,Z2014⟩,⟨Z2959,Z7550,Z2959,Z2959⟩⟩,⟨⟨Z320,Z4925,Z320,Z320⟩,⟨(R u89 Z1397 89),Z6160,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2186 u74 74),(R Z7041 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7769,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5277,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1605 96),Z6416,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R (R Z7178 u74 74) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3460⟩,⟨⟨(R Z984 u81 81),Z5671,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u52 Z1834 52),Z6739,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z7324 u75 75),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,Z3761⟩⟩,⟨⟨⟨Z175,Z4762,Z175,Z175⟩,⟨(R u119 Z1189 119),Z6002,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2048 48),(R Z6920 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2997 u121 121),Z7598,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z350,Z5013,Z350,Z350⟩,⟨(R u96 Z1452 96),(R Z6198 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,(R Z7066 u75 75),Z2226,Z2226⟩,⟨(R Z3235 u55 55),Z7830,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z692 u13 13),Z5368,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1652 96),Z6484,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),(R Z7215 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3525⟩,⟨⟨Z1021,Z5749,Z1021,Z1021⟩,⟨Z1874,(R Z6765 u75 75),Z1874,Z1874⟩,⟨(R u52 Z2645 52),(R Z7360 u75 75),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4806,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1232 96),Z6066,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u9 Z2087 9),Z6968,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3049 u121 121),Z7649,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z400,Z5067,Z400,Z400⟩,⟨(R u89 (R u77 Z1511 77) 89),(R Z6245 u75 75),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u112 Z2273 112),Z7105,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3318⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5411,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6570,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z7249 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3632⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5813,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1929,Z6808,Z1929,Z1929⟩,⟨(R u118 Z2779 118),(R Z7397 u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3860⟩⟩,⟨⟨⟨Z285,Z4870,Z285,Z285⟩,⟨(R Z1330 u25 25),(R Z6108 u75 75),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2146,Z7002,Z2146,Z2146⟩,⟨Z3108,Z7686,Z3108,Z3108⟩⟩,⟨⟨(R u9 Z513 9),Z5192,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1558 96),Z6354,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u77 Z2331 77),Z7142,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3385⟩,⟨⟨Z927,Z5563,Z927,Z927⟩,⟨Z1796,Z6712,Z1796,Z1796⟩,⟨(R u49 Z2495 49),(R Z7277 u74 74),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3668⟩,⟨⟨Z1122,Z5861,Z1122,Z1122⟩,⟨(R u118 Z1966 118),Z6854,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7522,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1172 u55 55),Z5974,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2018,(R (R Z6901 u74 74) u75 75),Z2018,Z2018⟩,⟨(R Z2968 u50 50),Z7566,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z332,Z4929,Z332,Z332⟩,⟨(R u32 Z1420 32),Z6168,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2197,(R Z7046 u74 74),Z2197,Z2197⟩,⟨Z3165,Z7779,Z3165,Z3165⟩⟩,⟨⟨(R u77 Z647 77),Z5309,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1627 32),Z6440,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2385 112),(R (R Z7185 u74 74) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3493⟩,⟨⟨Z989,Z5702,Z989,Z989⟩,⟨Z1851,Z6746,Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R Z7331 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3765⟩⟩,⟨⟨⟨Z180,Z4773,Z180,Z180⟩,⟨(R u119 Z1194 119),Z6024,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2064 112),(R Z6925 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,Z7609,Z3009,Z3009⟩⟩,⟨⟨Z354,Z5019,Z354,Z354⟩,⟨(R u89 Z1497 89),(R Z6206 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2237 u75 75),Z7085,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u119 Z3251 119)⟩,⟨⟨Z697,Z5372,Z697,Z697⟩,⟨(R u96 Z1656 96),Z6534,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R Z7220 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3536⟩,⟨⟨Z1036,Z5768,Z1036,Z1036⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6770 u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u52 (R Z2649 u50 50) 52),(R Z7367 u75 75),(R u52 (R Z2649 u50 50) 52),(R u52 (R Z2649 u50 50) 52)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4812,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1242 96),Z6074,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2099 9),Z6973,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3055,Z7653,Z3055,Z3055⟩⟩,⟨⟨Z405,Z5097,Z405,Z405⟩,⟨(R u32 Z1530 32),(R Z6258 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z7110,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5415,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1753,Z6596,Z1753,Z1753⟩,⟨(R u112 Z2475 112),(R Z7256 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3639⟩,⟨⟨Z1082,Z5837,Z1082,Z1082⟩,⟨(R Z1948 u54 54),Z6820,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7493,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3868⟩⟩,⟨⟨⟨Z292,Z4900,Z292,Z292⟩,⟨(R u89 Z1340 89),Z6122,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2159,Z7009,Z2159,Z2159⟩,⟨Z3115,Z7739,Z3115,Z3115⟩⟩,⟨⟨Z519,Z5213,Z519,Z519⟩,⟨(R u32 Z1574 32),Z6368,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2337 77),Z7149,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3397⟩,⟨⟨(R Z933 u81 81),Z5576,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1812,Z6719,Z1812,Z1812⟩,⟨(R u113 Z2506 113),(R Z7307 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩,⟨⟨Z1129,Z5866,Z1129,Z1129⟩,⟨Z1972,Z6861,Z1972,Z1972⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7529,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩,Z4512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31630 ok31630)
